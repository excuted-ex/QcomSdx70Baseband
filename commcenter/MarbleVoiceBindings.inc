/* SPDX-License-Identifier: BSD-2-Clause-Patent */
enum class VoiceBindingState : uint8_t { Unbound, Pending, Confirmed };

struct VoiceBinding {
    uint32_t node;
    uint32_t port;
    uint32_t deadline_ms;
    uint16_t transaction;
    uint8_t sub;
    VoiceBindingState state;
    uint32_t generation, route;
    uint64_t epoch, cookie;
    bool suspended;
};

static VoiceBinding bb_voice_bindings[CBQ_MAX_CLIENTS];
static uint32_t bb_voice_sub_calls[2][16 * 3];
static unsigned bb_voice_sub_count[2];
static int bb_voice_host_primary[2] = {-1, -1};

static XiguaVoiceCallTable mvHostTable;
static uint32_t mvSource[2]; // source QRTR slot + 1, zero when withdrawn
static void mvCount(unsigned sub,unsigned i) {
    auto *p=native_xigua_voice_host[sub]+i;
    *p=*p+1;
}
static void mvMerge() {
    if (bb_voice_sub_count[0]+bb_voice_sub_count[1]>16) {
        xigua_voice_calls_reset(mvHostTable);
        mvCount(0,11);mvCount(1,11);
        return;
    }
    uint32_t merged[16 * 3] = {};
    unsigned total = 0;
    for (unsigned s = 0; s < 2 && total < 16; ++s) {
        for (unsigned i = 0; i < bb_voice_sub_count[s] && total < 16; ++i) {
            merged[total * 3] = bb_voice_sub_calls[s][i * 3];
            merged[total * 3 + 1] = bb_voice_sub_calls[s][i * 3 + 1];
            merged[total * 3 + 2] = bb_voice_sub_calls[s][i * 3 + 2];
            ++total;
        }
    }
    if (!xigua_voice_calls_snapshot(mvHostTable,merged,total))
        xigua_voice_calls_reset(mvHostTable);
}
static void mvWithdrawLine(unsigned);
static void mvSent(unsigned slot, const cbq_result &r, const uint8_t *p);
static void mvResponse(unsigned slot, const uint8_t *p, unsigned n);
extern "C" { extern volatile uint64_t native_xigua_socket_cookie[2]; }
extern "C" { volatile uint32_t native_xigua_voice_routes[2][4]; }
static void mvClearSource(unsigned slot) {
    const unsigned sub=bb_voice_bindings[slot].sub;
    if (mvSource[sub]!=slot+1) return;
    mvSource[sub]=0;
    bb_voice_sub_count[sub]=0;
    memset(bb_voice_sub_calls[sub],0,sizeof bb_voice_sub_calls[sub]);
    auto *v=native_xigua_voice_host[sub];
    v[8]=v[9]=v[10]=0;
    mvMerge();
}
static void mvDrop(unsigned slot) {
    auto &b=bb_voice_bindings[slot];
    if (b.state==VoiceBindingState::Unbound) return;
    if (b.state==VoiceBindingState::Confirmed) mvWithdrawLine(b.sub);
    const unsigned sub=b.sub;
    if (b.state==VoiceBindingState::Confirmed) {
        auto *v=native_xigua_voice_host[sub];
        if (v[5]) v[5]=v[5]-1;
        mvCount(sub,4);
        mvClearSource(slot);
    }
    b={};
}
static bool mvCurrent(unsigned slot) {
    auto &b=bb_voice_bindings[slot];
    const auto &c=bb_qmux.client[slot];
    const auto *peer=cbq_server_find(&bb_qmux,9);
    if (!c.used || c.service!=9 || c.channel>=CBQ_CHANNELS || b.generation!=bb_qmux.generation[slot] ||
        !peer || peer->node!=b.node || peer->port!=b.port || b.epoch!=bb_native_control.epoch ||
        !xigua_baseband_control_context_ready(bb_native_control,bb_now_ms())) return false;
    // xigua binds VOICE to the QMUX client, independently of NAS polling.
    // Retain that transaction across a same-card refresh, never its calls.
    const auto cookie=__atomic_load_n(native_xigua_socket_cookie+b.sub,__ATOMIC_ACQUIRE);
    auto *stats=native_xigua_voice_routes[b.sub];
    if (b.cookie && b.cookie!=cookie) {
        ++stats[2];
        if (b.state!=VoiceBindingState::Confirmed) return false;
        // An explicit 0x44 binds the QMUX client to the subscription.
        // Withdraw the old call first. A replacement may only use the
        // same live client, confirmed peer and original physical socket.
        mvWithdrawLine(b.sub);mvClearSource(slot);
        b.route=0;b.suspended=true;b.cookie=cookie;
    }
    if (uint32_t(cookie)) b.cookie=cookie;
    const unsigned route=mtRoute(b.sub);
    if (route && (route!=uint32_t(cookie) || route!=0x101u*(b.sub+1))) {++stats[2];return false;}
    if (b.suspended && route && !(native_xigua_carrier[3]&(1u<<b.sub))) return true;
    if (!route && b.route && !b.suspended) {
        b.suspended=true;
        ++stats[0];
        mvWithdrawLine(b.sub);
        mvClearSource(slot);
    }
    if (route) {
        if (b.suspended) ++stats[1];
        b.route=route;
        b.suspended=false;
    }
    return true;
}

/* The modem QMI Voice service accepts one bound host client per subscription
 * (two host clients in total alongside its two internal MTCalls). CommCenter
 * opens several host Voice clients per subscription and uses different ones
 * for indications/answer and for MO Dial Call. Bind the first host client per
 * subscription on the modem as the primary, then alias later host clients of
 * the same subscription to that primary port: their Bind Subscription is
 * answered locally with success, their QMI requests are relabelled to a free
 * transaction id on the primary port, and modem responses are mapped back to
 * the calling host client with its original transaction id. Without this an
 * unbound MO client sends Dial Call directly and the modem rejects it with
 * QMI_ERR_NO_SUBSCRIPTION (0x5f). */
#define BB_VOICE_ALIAS_TXNS 64u
struct VoiceAliasTxn {
    uint8_t used, primary_slot, alias_slot, pad0;
    uint32_t alias_gen;
    uint16_t alias_txn, host_txn, msg, pad1;
    uint32_t node, port, deadline_ms;
};
static VoiceAliasTxn bb_voice_alias_txns[BB_VOICE_ALIAS_TXNS];
static uint32_t bb_voice_alias_seq[CBQ_MAX_CLIENTS];
static uint8_t bb_voice_alias_sub[CBQ_MAX_CLIENTS];     /* subscription + 1, 0 = none */
static uint32_t bb_voice_alias_gen[CBQ_MAX_CLIENTS];
static uint32_t bb_voice_alias_stats[8];                 /* 0 bind, 1 route, 2 reply, 3 drop, 4 stale */

static void bb_voice_alias_reset_slot(unsigned slot)
{
    if (slot >= CBQ_MAX_CLIENTS) return;
    bb_voice_alias_sub[slot] = 0;
    bb_voice_alias_gen[slot] = 0;
}
static bool bb_voice_alias_slot_current(unsigned slot)
{
    if (slot >= CBQ_MAX_CLIENTS || !bb_voice_alias_sub[slot]) return false;
    const auto &c = bb_qmux.client[slot];
    if (!c.used || c.channel >= CBQ_CHANNELS || c.service != 9u ||
        bb_voice_alias_gen[slot] != bb_qmux.generation[slot]) {
        bb_voice_alias_reset_slot(slot);
        return false;
    }
    return true;
}
static unsigned bb_voice_alias_find_primary(unsigned slot, unsigned sub)
{
    unsigned pending = CBQ_MAX_CLIENTS;
    for (unsigned i = 0; i < CBQ_MAX_CLIENTS; ++i) {
        if (i == slot) continue;
        const auto &c = bb_qmux.client[i];
        if (!c.used || c.channel >= CBQ_CHANNELS || c.service != 9u) continue;
        const auto &b = bb_voice_bindings[i];
        if (b.state == VoiceBindingState::Unbound || b.sub != sub ||
            b.generation != bb_qmux.generation[i]) continue;
        if (!mvCurrent(i)) continue;
        if (b.state == VoiceBindingState::Confirmed) return i;
        if (pending == CBQ_MAX_CLIENTS) pending = i;
    }
    return pending;
}
static bool bb_voice_alias_bind(unsigned slot, unsigned sub)
{
    if (slot >= CBQ_MAX_CLIENTS || sub > 1u) return false;
    const auto &c = bb_qmux.client[slot];
    if (!c.used || c.channel >= CBQ_CHANNELS || c.service != 9u) return false;
    if (bb_voice_bindings[slot].state != VoiceBindingState::Unbound) mvDrop(slot);
    bb_voice_alias_sub[slot] = uint8_t(sub + 1u);
    bb_voice_alias_gen[slot] = bb_qmux.generation[slot];
    ++bb_voice_alias_stats[0];
    return true;
}
static bool bb_voice_alias_unbind(unsigned slot)
{
    if (slot >= CBQ_MAX_CLIENTS) return false;
    const bool had = bb_voice_alias_sub[slot] != 0;
    bb_voice_alias_reset_slot(slot);
    return had;
}
static void bb_voice_alias_reset_all(void)
{
    memset(bb_voice_alias_sub, 0, sizeof bb_voice_alias_sub);
    memset(bb_voice_alias_gen, 0, sizeof bb_voice_alias_gen);
    memset(bb_voice_alias_txns, 0, sizeof bb_voice_alias_txns);
}
static bool bb_voice_alias_route(const struct cbq_result &r, const uint8_t *sdu, uint32_t len)
{
    if (!native_xigua_voice2[0] || r.service != 9u || r.channel >= CBQ_CHANNELS ||
        !sdu || len < CBQ_SDU_HDR || sdu[0] != CBQ_QMI_REQUEST) return false;
    const uint32_t slot = r.local_port - CBQ_PORT_BASE;
    if (!bb_voice_alias_slot_current(slot)) return false;
    const unsigned sub = bb_voice_alias_sub[slot] - 1u;
    const unsigned primary = bb_voice_alias_find_primary(slot, sub);
    if (primary == CBQ_MAX_CLIENTS) { ++bb_voice_alias_stats[3]; return false; }
    const uint32_t now = bb_now_ms();
    for (unsigned i = 0; i < BB_VOICE_ALIAS_TXNS; ++i) {
        auto &e = bb_voice_alias_txns[i];
        if (e.used && int32_t(now - e.deadline_ms) >= 0) e.used = 0;
    }
    VoiceAliasTxn *slot_entry = nullptr;
    for (unsigned i = 0; i < BB_VOICE_ALIAS_TXNS; ++i)
        if (!bb_voice_alias_txns[i].used) { slot_entry = &bb_voice_alias_txns[i]; break; }
    if (!slot_entry) { ++bb_voice_alias_stats[3]; return true; }
    uint16_t alias_txn = 0;
    bool found = false;
    for (unsigned tries = 0; tries < 0x4000u; ++tries) {
        const uint16_t cand = uint16_t(0xc000u + ((bb_voice_alias_seq[primary] + tries) & 0x3fffu));
        bool busy = false;
        for (unsigned i = 0; i < BB_VOICE_ALIAS_TXNS; ++i) {
            const auto &e = bb_voice_alias_txns[i];
            if (e.used && e.primary_slot == primary && e.alias_txn == cand) { busy = true; break; }
        }
        if (!busy) {
            alias_txn = cand;
            bb_voice_alias_seq[primary] = ((uint32_t)(cand - 0xc000u) + 1u) & 0x3fffu;
            found = true;
            break;
        }
    }
    if (!found) { ++bb_voice_alias_stats[3]; return true; }
    uint8_t *copy = static_cast<uint8_t *>(IOMallocData(len));
    if (!copy) { ++bb_voice_alias_stats[3]; return true; }
    memcpy(copy, sdu, len);
    cbq_wr16(copy + 1, alias_txn);
    const uint16_t host_txn = cbq_rd16(sdu + 1);
    const uint16_t msg = cbq_rd16(sdu + 3);
    if (!bb_queue_tx(CBQ_PORT_BASE + primary, r.node, r.port, copy, len)) {
        IOFreeData(copy, len);
        ++bb_voice_alias_stats[3];
        return true;
    }
    /* The modem sees this request on the primary client, so drive the native
       call lease (local ringback, early media, duplex call grant, call end)
       as that client too. Both MO Dial Call and MT Answer Call take this
       path when CommCenter uses an aliased host client for the operation. */
    mvSent(primary, r, copy);
    IOFreeData(copy, len);
    slot_entry->used = 1;
    slot_entry->primary_slot = uint8_t(primary);
    slot_entry->alias_slot = uint8_t(slot);
    slot_entry->pad0 = 0;
    slot_entry->alias_gen = bb_voice_alias_gen[slot];
    slot_entry->alias_txn = alias_txn;
    slot_entry->host_txn = host_txn;
    slot_entry->msg = msg;
    slot_entry->pad1 = 0;
    slot_entry->node = r.node;
    slot_entry->port = r.port;
    slot_entry->deadline_ms = now + 10000u;
    ++bb_voice_alias_stats[1];
    static uint32_t route_logs;
    if (route_logs++ < 48u)
        printf("COACHZ voice: alias route cid %u sub %u -> primary slot %u cid %u msg 0x%x txn %u->%u\n",
               unsigned(r.cid), sub, primary, unsigned(bb_qmux.client[primary].cid),
               unsigned(msg), unsigned(host_txn), unsigned(alias_txn));
    return true;
}
static bool bb_voice_alias_reply(uint32_t dst_port, uint32_t src_node, uint32_t src_port,
                                 const uint8_t *sdu, uint32_t size,
                                 struct cbq_result *result, uint8_t *out, uint32_t room)
{
    (void)src_port;
    if (!native_xigua_voice2[0] || dst_port < CBQ_PORT_BASE ||
        dst_port >= CBQ_PORT_BASE + CBQ_MAX_CLIENTS) return false;
    const uint32_t primary = dst_port - CBQ_PORT_BASE;
    if (!sdu || size < CBQ_SDU_HDR || sdu[0] != CBQ_QMI_RESPONSE) return false;
    const uint16_t txn = cbq_rd16(sdu + 1);
    const uint16_t msg = cbq_rd16(sdu + 3);
    const uint32_t now = bb_now_ms();
    for (unsigned i = 0; i < BB_VOICE_ALIAS_TXNS; ++i) {
        auto &e = bb_voice_alias_txns[i];
        if (!e.used) continue;
        if (int32_t(now - e.deadline_ms) >= 0) { e.used = 0; continue; }
        if (e.primary_slot != primary || e.alias_txn != txn || e.msg != msg) continue;
        e.used = 0;
        /* The modem answered the request as sent on the primary client. Feed
           the same response to the native call lease before translating the
           transaction/port back to the aliased host client. */
        if (sdu[0] == CBQ_QMI_RESPONSE)
            mvResponse(primary, sdu, size);
        const unsigned alias = e.alias_slot;
        if (alias >= CBQ_MAX_CLIENTS || !bb_voice_alias_slot_current(alias) ||
            bb_voice_alias_gen[alias] != e.alias_gen) {
            ++bb_voice_alias_stats[4];
            return true;
        }
        const struct cbq_result ar = cbq_from_modem(&bb_qmux, CBQ_PORT_BASE + alias, src_node, sdu, size, out, room);
        if (ar.kind != CBQ_TO_HOST) {
            ++bb_voice_alias_stats[4];
            *result = ar;
            return true;
        }
        out[CBQ_HDR + 1] = uint8_t(e.host_txn & 0xffu);
        out[CBQ_HDR + 2] = uint8_t((e.host_txn >> 8) & 0xffu);
        *result = ar;
        ++bb_voice_alias_stats[2];
        static uint32_t reply_logs;
        if (reply_logs++ < 48u)
            printf("COACHZ voice: alias reply slot %u cid %u msg 0x%x txn %u->%u\n",
                   alias, unsigned(ar.cid), unsigned(msg), unsigned(txn), unsigned(e.host_txn));
        return true;
    }
    return false;
}
#include "../ims/QcomSystemCall.inc"
#include "MarbleVoiceFormatter.inc"
static void mvPoll() {
    const auto now=bb_now_ms();
    for (unsigned i=0;i<CBQ_MAX_CLIENTS;++i) {
        auto &b=bb_voice_bindings[i];
        if (b.state==VoiceBindingState::Unbound) continue;
        if (!mvCurrent(i)) mvDrop(i);
        else if (b.state==VoiceBindingState::Pending && int32_t(now-b.deadline_ms)>=0) {
            mvCount(b.sub,3);mvDrop(i);
        }
    }
    mvSystemPoll();
}
static VoiceBinding *bb_voice_binding(const cbq_result &r)
{
    const unsigned slot = r.local_port - CBQ_PORT_BASE;
    return r.service == 9 && r.channel != CBQ_INTERNAL && slot < CBQ_MAX_CLIENTS
        ? &bb_voice_bindings[slot] : nullptr;
}

static void bb_voice_bind_sent(const cbq_result &r, const uint8_t *original, const uint8_t *wire)
{
    auto *binding = bb_voice_binding(r);
    if (!binding || !original || !wire || r.len < CBQ_SDU_HDR) return;
    const unsigned slot=r.local_port-CBQ_PORT_BASE;
    if (cbd_rd16(original + 3)==0x44) {
      static uint32_t bind_req_logs;
      if (bind_req_logs++ < 40u) {
        unsigned host = 0u, internal = 0u, pending = 0u;
        for (unsigned i = 0; i < CBQ_MAX_CLIENTS; ++i) {
          const auto &c = bb_qmux.client[i];
          if (c.service != 9u) continue;
          if (c.used) { if (c.channel < CBQ_CHANNELS) ++host; else ++internal; }
          if (c.release_pending) ++pending;
        }
        printf("COACHZ voice: bind req cid %u txn %u len %u sub %u tlvtype %u -> slot %u host %u internal %u pending_del %u\n",
               unsigned(r.cid), unsigned(cbd_rd16(original + 1)), unsigned(r.len),
               r.len >= 11 ? unsigned(original[10]) : 0xffu, r.len >= 8 ? unsigned(original[7]) : 0xffu,
               slot, host, internal, pending);
      }
    }
    if (cbd_rd16(original + 3)!=0x44) {mvSent(slot,r,wire);return;}
    if (r.len >= 11 && original[10] <= 1) bb_voice_host_primary[original[10]] = (int)slot;
    bb_voice_alias_unbind(slot);
    mvDrop(slot);
    if (native_xigua_voice2[0] && r.len == 11 && wire[0]==CBQ_QMI_REQUEST &&
        cbd_rd16(wire+5)==4 && cbd_rd16(wire+3)==0x44 && wire[7] == 1 && cbd_rd16(wire + 8) == 1 && wire[10] <= 1) {
        *binding = {r.node, r.port, bb_now_ms() + 2000, cbd_rd16(wire + 1), wire[10], VoiceBindingState::Pending,
                    bb_qmux.generation[slot],0,bb_native_control.epoch,0,false};
        if (!mvCurrent(slot)) {mvDrop(slot);return;}
        mvCount(wire[10],0);
    }
}

static void bb_voice_peer_removed(uint32_t node, uint32_t port)
{
    bb_voice_alias_reset_all();
    for (unsigned slot=0;slot<CBQ_MAX_CLIENTS;++slot) {
        const auto &b=bb_voice_bindings[slot];
        if (b.node==node && b.port==port) mvDrop(slot);
    }
}

// Like xigua, adapt only the private QMUX copy after recording the real call list.
static void bb_voice_status_reply(const cbq_result &r, uint32_t node, uint32_t port,
                                  uint8_t *sdu, uint32_t size)
{
    auto *binding = bb_voice_binding(r);
    if (!binding || binding->state == VoiceBindingState::Unbound ||
        binding->node != node || binding->port != port ||
        size < CBQ_SDU_HDR || cbd_rd16(sdu + 5) != size - CBQ_SDU_HDR || !cbd_sdu_ok(sdu, size))
        return;
    const unsigned slot=r.local_port-CBQ_PORT_BASE;
    if (!mvCurrent(slot)) {mvDrop(slot);return;}
    const unsigned message = cbd_rd16(sdu + 3);
    if (sdu[0] == CBQ_QMI_RESPONSE && message == 0x44) {
        static uint32_t bind_resp_logs;
        const unsigned verr = cbd_sdu_ok(sdu, size) ? unsigned(cbd_error(sdu, size)) : 0xfffeu;
        if (bind_resp_logs++ < 40u)
            printf("COACHZ voice: bind resp cid %u txn %u err %u state %u\n",
                   unsigned(r.cid), unsigned(cbd_rd16(sdu + 1)), verr, unsigned(binding->state));
        if (binding->state == VoiceBindingState::Pending && cbd_rd16(sdu + 1) == binding->transaction) {
            const auto *result=mwds_unique(sdu,size)?mwds_field(sdu,size,2,4):nullptr;
            const bool confirmed = int32_t(bb_now_ms() - binding->deadline_ms) < 0 && result && !cbd_rd32(result);
            mvCount(binding->sub,confirmed?1:2);
            if (confirmed) mvCount(binding->sub,5);
            binding->state = confirmed ? VoiceBindingState::Confirmed : VoiceBindingState::Unbound;
        }
        return;
    }
    if (binding->suspended || !binding->route) {
        ++native_xigua_voice_routes[binding->sub][3];
        return;
    }
    if (binding->state==VoiceBindingState::Confirmed && sdu[0]==CBQ_QMI_RESPONSE)
        mvResponse(slot,sdu,size);
    if (binding->state != VoiceBindingState::Confirmed || sdu[0] != CBQ_QMI_INDICATION || message != 0x2e)
        return;
    unsigned bytes = 0;
    const auto *calls = cbd_find(sdu, size, 1, &bytes);
    const unsigned line=binding->sub;
    if (!calls || !bytes || calls[0]>16 || bytes!=1u+7u*calls[0] || !mwds_unique(sdu,size)) {
        mvCount(line,7);mvWithdraw();return;
    }
    for (unsigned i=0;i<calls[0];++i) {
        const auto *c=calls+1+7*i;
        if (!c[0] || !c[1] || c[1]>9 || !c[3] || c[3]>2) {mvCount(line,7);mvWithdraw();return;}
        for (unsigned j=0;j<i;++j) if (calls[1+7*j]==c[0]) {mvCount(line,7);mvWithdraw();return;}
    }
    // Preserve the other subscription when this client reports an empty list.
    {
        const unsigned sub = binding->sub < 2 ? binding->sub : 0;
        unsigned count = 0;
        for (unsigned i = 0; i < calls[0]; ++i) {
            const auto *call = calls + 1 + 7 * i;
            if (call[2] != 2 || (call[4] != 4 && call[4] != 8)) continue;
            bb_voice_sub_calls[sub][count * 3] = call[0] | (sub << 8);
            bb_voice_sub_calls[sub][count * 3 + 1] = call[1];
            bb_voice_sub_calls[sub][count * 3 + 2] = call[3];
            ++count;
        }
        bb_voice_sub_count[sub] = count;
        mvSource[sub]=slot+1;
        mvCount(sub,6);
        auto *v=native_xigua_voice_host[sub];
        v[8]=count;v[9]=v[10]=0;
        for (unsigned i=0;i<count;++i) {
            const unsigned state=bb_voice_sub_calls[sub][i*3+1];
            if (state==2 || state==6) mvCount(sub,9);
            if (state==3) mvCount(sub,10);
        }
        mvMerge();
        mvNoteHost(sub,sdu,size,calls[0]);
        mvFormatCalls(sdu+(calls-sdu),sub);
    }
}

/* Host-visible All Call Status (0x2e) delivery. The SDX70 Voice service can
 * send a call-status indication to the bridge's own MTCalls client only (or
 * duplicate it to a host client). Mirror the internal copy to the primary
 * host Voice client of the subscription, and deduplicate by raw SDU hash so
 * every modem indication reaches CommCenter exactly once regardless of which
 * modem client received it. */
struct Voice2eSeen {
    uint64_t hash;
    uint32_t ms;
    uint16_t size;
    uint8_t valid;
};
static Voice2eSeen bb_voice_direct_2e[2], bb_voice_internal_2e[2];

static uint64_t bb_voice_2e_hash(const uint8_t *p, unsigned n)
{
    uint64_t h = 1469598103934665603ull;
    for (unsigned i = 0; i < n; ++i) {
        h ^= p[i];
        h *= 1099511628211ull;
    }
    return h;
}

static bool bb_voice_2e_recent(const Voice2eSeen &seen, uint32_t now,
                               unsigned n, uint64_t hash)
{
    if (!seen.valid || seen.size != n || seen.hash != hash) return false;
    const int32_t age = int32_t(now - seen.ms);
    return age >= 0 && age < 1000;
}

static int bb_voice_host_slot(unsigned sub)
{
    if (sub > 1u) return -1;
    for (unsigned i = 0; i < CBQ_MAX_CLIENTS; ++i) {
        const auto &c = bb_qmux.client[i];
        if (!c.used || c.channel >= CBQ_CHANNELS || c.service != 9u) continue;
        const auto &b = bb_voice_bindings[i];
        if (b.state != VoiceBindingState::Unbound && b.sub == sub &&
            b.generation == bb_qmux.generation[i])
            return (int)i;
    }
    const int fallback = bb_voice_host_primary[sub];
    if (fallback >= 0 && fallback < (int)CBQ_MAX_CLIENTS) {
        const auto &c = bb_qmux.client[fallback];
        if (c.used && c.channel < CBQ_CHANNELS && c.service == 9u) return fallback;
    }
    return -1;
}

static void bb_voice_mirror_internal_2e(uint32_t node, uint32_t port, unsigned sub,
                                        const uint8_t *p, unsigned n)
{
    if (sub > 1u || !p || n < CBQ_SDU_HDR || n > BB_FRAME_MAX - CBQ_HDR) return;
    if (p[0] != CBQ_QMI_INDICATION || cbd_rd16(p + 3) != 0x2eu) return;
    const uint32_t now = bb_now_ms();
    const uint64_t hash = bb_voice_2e_hash(p, n);
    if (bb_voice_2e_recent(bb_voice_direct_2e[sub], now, n, hash)) {
        bb_voice_direct_2e[sub].valid = 0;
        return;
    }
    const int slot = bb_voice_host_slot(sub);
    if (slot < 0) {
        static uint32_t nohost_logs;
        if (nohost_logs++ < 8u)
            printf("COACHZ voice: mirror 0x2e sub %u no host slot\n", sub);
        return;
    }
    const auto &c = bb_qmux.client[slot];
    if (!c.used || c.channel >= CBQ_CHANNELS || c.service != 9u) return;
    cbq_frame_header(bb_out, n, 9u, c.cid);
    memcpy(bb_out + CBQ_HDR, p, n);
    const struct cbq_result hr = { CBQ_TO_HOST, CBQ_HDR + n, node, port,
                                   CBQ_PORT_BASE + (uint32_t)slot, c.channel, 9u, c.cid };
    bb_voice_status_reply(hr, node, port, bb_out + CBQ_HDR, n);
    bb_push(c.channel ? CBH_QMUX2 : CBH_QMUX1, bb_out, CBQ_HDR + n);
    bb_voice_internal_2e[sub] = { hash, now, (uint16_t)n, 1 };
    static uint32_t mirror_logs;
    if (mirror_logs++ < 32u)
        printf("COACHZ voice: mirror 0x2e sub %u -> host slot %d cid %u len %u\n",
               sub, slot, unsigned(c.cid), n);
}

static bool bb_voice_direct_2e_duplicate(const struct cbq_result &r,
                                         const uint8_t *p, unsigned n)
{
    if (r.service != 9u || r.channel >= CBQ_CHANNELS || !p || n < CBQ_SDU_HDR ||
        p[0] != CBQ_QMI_INDICATION || cbd_rd16(p + 3) != 0x2eu) return false;
    const uint32_t slot = r.local_port - CBQ_PORT_BASE;
    if (slot >= CBQ_MAX_CLIENTS) return false;
    int sub = -1;
    const auto &b = bb_voice_bindings[slot];
    if (b.state != VoiceBindingState::Unbound && b.sub <= 1u) sub = b.sub;
    else for (unsigned s = 0; s < 2; ++s)
        if (bb_voice_host_primary[s] == (int)slot) { sub = (int)s; break; }
    if (sub < 0) return false;
    const uint32_t now = bb_now_ms();
    const uint64_t hash = bb_voice_2e_hash(p, n);
    if (bb_voice_2e_recent(bb_voice_internal_2e[sub], now, n, hash)) {
        bb_voice_internal_2e[sub].valid = 0;
        static uint32_t dedup_logs;
        if (dedup_logs++ < 16u)
            printf("COACHZ voice: direct 0x2e duplicate sub %u cid %u\n", unsigned(sub), unsigned(r.cid));
        return true;
    }
    bb_voice_direct_2e[sub] = { hash, now, (uint16_t)n, 1 };
    return false;
}
