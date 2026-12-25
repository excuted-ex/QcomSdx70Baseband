/* SPDX-License-Identifier: BSD-2-Clause-Patent */
/*
 * Comprehensive host unit tests for QcomSdx70Baseband under C11 and C++17
 * with AddressSanitizer and UndefinedBehaviorSanitizer.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../include/QcomSdx70Baseband.h"
#include "../ipa/ArmSmmu4KContext.h"
#include "../ipa/ArmSmmu4KProgram.h"
#include "../ipa/QcomIpaConfig.h"
#include "../ipa/QcomIpaFilter.h"
#include "../ipa/QcomIpaRule.h"
#include "../ipa/QcomIpaTables.h"
#include "../ipa/QcomIpaPublish.h"
#include "../ipa/QcomIpaNotify.h"
#include "../ipa/QcomIpaStats.h"
#include "../ipa/QcomIpaWan.h"
#include "../transport/QcomSdx70Pas.h"
#include "../transport/QcomSdx70Assign.h"
#include "../transport/QcomSdx70LowMeta.h"
#include "../transport/QcomSdx70Power.h"
#include "../transport/QcomSdx70TxQueue.h"
#include "../transport/QcomRpmh.h"
#include "../transport/QcomSmem.h"
#include "../transport/QcomGlink.h"
#include "../transport/QcomQrtr.h"
#include "../transport/QcomServReg.h"
#include "../transport/QcomRmtfs.h"
#include "../transport/QcomTftp.h"
#include "../commcenter/coachz_bb_sahara.h"
#include "../commcenter/coachz_bb_control.h"
#include "../commcenter/coachz_bb_esim.h"
#include "../commcenter/MarbleBsp18.h"
#include "../commcenter/XiguaBasebandBootState.h"
#include "../commcenter/XiguaModemUimPolicy.h"
#include "../commcenter/MarbleRadioStatus.h"
#include "../commcenter/MarbleReinsertPolicy.h"
#include "../commcenter/QcomModemRadio.h"
#include "../commcenter/MarbleCellularService.h"
#include "../commcenter/QcomSdx70Diag.h"

#ifdef __cplusplus
#include <errno.h>
#include "../ims/QcomModemWdsSession.h"
#include "../ims/XiguaImsDcmActivation.h"
#include "../ims/XiguaVoiceCallState.h"
#include "../ims/QcomNativeCall.h"
#include "../ims/QcomRingback.h"
#include "../commcenter/MarbleSimSlots.h"
#include "../commcenter/MarblePdc.h"
#define QCOM_UIM_RECOVERY_HOST_PURE 1
#include "../commcenter/CommCenterUimRecovery.inc"
#include "../commcenter/coachz_bb_channels.h"
#include "../commcenter/QcomModemServiceState.h"
#include "../commcenter/XiguaNasControlLifetime.h"
#include "../commcenter/XiguaNasPlmnName.h"
#include "../commcenter/XiguaNasImsPref.h"
#include "../commcenter/XiguaBasebandControlContext.h"
#endif

static int failures;
#define CHECK(c) do { \
    if (!(c)) { \
        printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); \
        failures++; \
    } \
} while (0)

/* ------------------------------------------------------------------ 1. 64-bit deadlines */
static void test_control_context_64bit(void)
{
    XiguaBasebandControlContext unbounded = { 1ull, 0ull, 1u };
    CHECK(xigua_baseband_control_context_ready(unbounded, 0ull));
    CHECK(xigua_baseband_control_context_ready(unbounded, (uint64_t)UINT32_MAX + 86400000ull));
    CHECK(xigua_baseband_control_context_has_margin(unbounded, (uint64_t)UINT32_MAX + 1000ull, 25000ull));

    XiguaBasebandControlContext long_session = { 2ull, (uint64_t)UINT32_MAX + 60000ull, 1u };
    CHECK(xigua_baseband_control_context_ready(long_session, (uint64_t)UINT32_MAX + 59999ull));
    CHECK(!xigua_baseband_control_context_ready(long_session, (uint64_t)UINT32_MAX + 60000ull));
    CHECK(xigua_baseband_control_context_has_margin(long_session, (uint64_t)UINT32_MAX + 30000ull, 25000ull));
    CHECK(!xigua_baseband_control_context_has_margin(long_session, (uint64_t)UINT32_MAX + 40000ull, 25000ull));

    XiguaBasebandControlContext denied = { 3ull, 0ull, 0u };
    XiguaBasebandControlContext no_epoch = { 0ull, 0ull, 1u };
    CHECK(!xigua_baseband_control_context_ready(denied, 10ull));
    CHECK(!xigua_baseband_control_context_ready(no_epoch, 10ull));

    CHECK(xigua_baseband_control_context_deadline_ms(5000ull, 0ull) == 0ull);
    CHECK(xigua_baseband_control_context_deadline_ms(5000ull, 1000ull) == 6000ull);
    CHECK(xigua_baseband_control_context_deadline_ms(UINT64_MAX - 5ull, 100ull) == UINT64_MAX);

    XiguaNasControlOwner nas_unbounded = { 1ull, 0ull, 1u, 1u, 1u };
    CHECK(xigua_nas_control_ready(nas_unbounded, (uint64_t)UINT32_MAX + 50000ull));
    XiguaNasControlOwner nas_bounded = { 1ull, (uint64_t)UINT32_MAX + 100ull, 1u, 1u, 1u };
    CHECK(xigua_nas_control_ready(nas_bounded, (uint64_t)UINT32_MAX + 99ull));
    CHECK(!xigua_nas_control_ready(nas_bounded, (uint64_t)UINT32_MAX + 100ull));

    if (!failures) printf("PASS XiguaBasebandControlContext (64-bit monotonic ms)\n");
}

/* ------------------------------------------------------------------ 2. Queue bounds & dual-SIM */
static void test_queue_and_dual_sim(void)
{
    CHECK(CBS_CHIP_ID == QCOM_SDX70_DEFAULT_CHIP_ID || CBS_CHIP_ID == QCOM_SDX70_MAV25_CHIP_ID);
    CHECK(xbb_tx_admit(0, 0, 100, 0) == XbbTxAccept);
    CHECK(xbb_tx_admit(0, 0, 0, 0) == XbbTxInvalid);
    CHECK(xbb_tx_admit(0, 0, XBB_TX_FRAME_MAX + 1u, 0) == XbbTxInvalid);
    CHECK(xbb_tx_admit(XBB_TX_LIMIT - XBB_TX_CONTROL_SLOTS, 0, 100, 0) == XbbTxFull);
    CHECK(xbb_tx_admit(XBB_TX_LIMIT - XBB_TX_CONTROL_SLOTS, 0, 100, 1) == XbbTxAccept);

    uint8_t tlvs[CBD_ACTIVATION_DUAL_TLVS];
    uint8_t sdu[CBD_ACTIVATION_DUAL_TLVS + 16];
    const uint8_t iccid0[CBD_ICCID_BYTES] = { 0x89, 0x86, 0x00, 1, 2, 3, 4, 5, 6, 7 };
    const uint8_t imsi0[CBD_IMSI_BYTES]   = { 0x46, 0x00, 0x01, 2, 3, 4, 5, 0x6f };
    const uint8_t iccid1[CBD_ICCID_BYTES] = { 0x89, 0x86, 0x01, 9, 8, 7, 6, 5, 4, 3 };
    const uint8_t imsi1[CBD_IMSI_BYTES]   = { 0x46, 0x00, 0x11, 2, 3, 4, 5, 0x6f };
    uint32_t len = 0;

    uint32_t t = cbd_activation_state_dual(tlvs, sizeof tlvs, 0, NULL, NULL, 1, iccid1, imsi1, 0, 0);
    sdu[0] = 4; cbd_wr16(sdu + 1, 0); cbd_wr16(sdu + 3, CBD_BSP_ACTIVATION_REGISTER); cbd_wr16(sdu + 5, t);
    memcpy(sdu + 7, tlvs, t);
    CHECK(cbd_find(sdu, 7 + t, 0x4f, &len) && *cbd_find(sdu, 7 + t, 0x4f, &len) == CBD_PROVISIONED);
    CHECK(!cbd_find(sdu, 7 + t, 0x50, &len));
    CHECK(cbd_find(sdu, 7 + t, 0x51, &len) && *cbd_find(sdu, 7 + t, 0x51, &len) == CBD_CARD_PROVISIONED);

    t = cbd_activation_state_dual(tlvs, sizeof tlvs, 1, iccid0, imsi0, 1, iccid1, imsi1, 0, 1);
    cbd_wr16(sdu + 5, t);
    memcpy(sdu + 7, tlvs, t);
    CHECK(cbd_find(sdu, 7 + t, 0x50, &len) && *cbd_find(sdu, 7 + t, 0x50, &len) == CBD_CARD_PROVISIONED);
    CHECK(cbd_find(sdu, 7 + t, 0x51, &len) && *cbd_find(sdu, 7 + t, 0x51, &len) == CBD_CARD_PROVISIONED);

    if (!failures) printf("PASS QueueBounds + Dual-SIM BSP Activation\n");
}

/* ------------------------------------------------------------------ 3. SM8550 IPA v5.5 */
static void test_ipa_v55(void)
{
    /* Verify SM8550 IPA v5.5 constants and exact 6 src / 7 dst resource group words */
    CHECK(QCOM_IPA_V55_REG_BASE == 0x03f40000ull);
    CHECK(QCOM_IPA_V55_SHARED_BASE == 0x03f50000ull);
    CHECK(QCOM_IPA_V55_GSI_BASE == 0x03e04000ull);
    CHECK(QCOM_IPA_V55_IMEM_ADDR == 0x146a8000u && QCOM_IPA_V55_IMEM_SIZE == 0x2000u);
    CHECK(QCOM_IPA_V55_SMEM_BASE == 0x81d00000u && QCOM_IPA_V55_SMEM_ITEM == 497u && QCOM_IPA_V55_SMEM_SIZE == 0xb000u);
    CHECK(QCOM_IPA_V55_SID_AP == 0x04a0u && QCOM_IPA_V55_SID_UC == 0x04a2u);
    CHECK(QCOM_IPA_V55_MODEM_ROUTE_COUNT == 11u);
    CHECK(QCOM_IPA_V55_SRC_GROUP_COUNT == 6u && QCOM_IPA_V55_DST_GROUP_COUNT == 7u);

    /* Exact SM8550 IPA v5.5 register offsets verified against torvalds/linux ipa_reg-v5.5.c */
    CHECK(QCOM_IPA_REG_FLAVOR_0 == 0x0000u);
    CHECK(QCOM_IPA_REG_COMP_CFG == 0x0048u);
    CHECK(QCOM_IPA_REG_CLKON_CFG == 0x0050u);
    CHECK(QCOM_IPA_REG_ROUTE == 0x0054u);
    CHECK(QCOM_IPA_REG_SHARED_MEM_SIZE == 0x005cu);
    CHECK(QCOM_IPA_REG_QSB_MAX_WRITES == 0x0070u);
    CHECK(QCOM_IPA_REG_QSB_MAX_READS == 0x0074u);
    CHECK(QCOM_IPA_REG_FILT_ROUT_CACHE_FLUSH == 0x0404u);
    CHECK(QCOM_IPA_CACHE_FLUSH_ROUTER == 1u && QCOM_IPA_CACHE_FLUSH_FILTER == 16u);
    CHECK(QCOM_IPA_REG_PROC_CTX_BASE == 0x0478u);
    CHECK(QCOM_IPA_REG_QTIME_TIMESTAMP == 0x04acu);
    CHECK(QCOM_IPA_REG_QTIME_DIVIDER == 0x04b0u);
    CHECK(QCOM_IPA_REG_QTIME_GRANULARITY == 0x04b4u);
    /* IPA v5.5 QTIME_TIMESTAMP_CFG drops bits 7:0 (DPL fields removed in v5.5) */
    CHECK(MwTimestamp == ((14u << 8) | (24u << 16)));
    CHECK(mwDivider(0u, 1) == (0x80000000u | 191u));
    CHECK(mwDivider(0x800000bfu, 0) == 0xbfu);
    CHECK(mwDivider(0x800000bfu, 1) == 0x800000bfu);
    /* GSI 3.0 EE0 register offsets verified against torvalds/linux gsi_reg-v5.0.c */
    CHECK(QcomGsiStatus == 0x25000 && QcomGsiChCmd == 0x25008 && QcomGsiEvCmd == 0x25010);
    CHECK(QcomGsiParam2 == 0x25040 && QcomGsiParam4 == 0x25050);
    CHECK(QcomGsiTypeIrq == 0x25080 && QcomGsiTypeIrqMsk == 0x25088);
    CHECK(QcomGsiChIrq == 0x25090 && QcomGsiChClear == 0x25098);
    CHECK(QcomGsiEvIrq == 0x2509c && QcomGsiEvClear == 0x250a4);
    CHECK(QcomGsiGlobIrq == 0x25200 && QcomGsiErrorLog == 0x25240);
    /* SM8550 apps_smmu context bank GIC INTID mapping (sm8550.dtsi) */
    CHECK(qcom_ipa_v55_smmu_cb_intid(0u) == 129u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(21u) == 150u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(22u) == 213u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(33u) == 224u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(34u) == 347u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(64u) == 377u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(65u) == 427u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(79u) == 441u);
    CHECK(qcom_ipa_v55_smmu_cb_intid(80u) == 0u);

    /* Exact packed resource limits from Linux ipa_data-v5.5.c */
    CHECK(qcom_ipa_v55_rsrc_src[0][0] == 0x0a040903u); /* PKT_CONTEXTS UL(3,9) DL(4,10) */
    CHECK(qcom_ipa_v55_rsrc_src[0][2] == 0x3f003f01u); /* PKT_CONTEXTS URLLC(1,63) U_RX_QC(0,63) */
    CHECK(qcom_ipa_v55_rsrc_src[1][0] == 0x0c0c0909u); /* DESC_LISTS UL(9,9) DL(12,12) */
    CHECK(qcom_ipa_v55_rsrc_src[2][0] == 0x18180909u); /* DESC_BUFF UL(9,9) DL(24,24) */
    CHECK(qcom_ipa_v55_rsrc_src[4][0] == 0x10101616u); /* ACK_ENTRIES UL(22,22) DL(16,16) */
    CHECK(qcom_ipa_v55_rsrc_dst[0][0] == 0x05050606u); /* DATA_SECTORS UL(6,6) DL(5,5) */
    CHECK(qcom_ipa_v55_rsrc_dst[0][3] == 0x00002727u); /* DATA_SECTORS DRB_IP(39,39) */
    CHECK(qcom_ipa_v55_rsrc_dst[1][0] == 0x03000300u); /* DPS_DMARS UL(0,3) DL(0,3) */

    /* Dynamic IPA_FLAVOR_0 validation (must accept SM8550 flavor, reject 0 / all-ones / tiny pipes) */
    const uint32_t sm8550_flavor = 0x10181024u;
    const uint32_t sm8550_shared = 0x00000a00u; /* 0xa00 * 8 = 0x5000 */
    CHECK(qcom_ipa_v55_flavor_valid(sm8550_flavor, sm8550_shared));
    CHECK(!qcom_ipa_v55_flavor_valid(0u, sm8550_shared));
    CHECK(!qcom_ipa_v55_flavor_valid(0xffffffffu, sm8550_shared));
    CHECK(!qcom_ipa_v55_flavor_valid(sm8550_flavor, 0x0100u));

    /* SRAM canaries (must NOT clobber IPA_MEM_STATS_TETHERING at 0x2910..0x2cd0) */
    uint32_t *sram = (uint32_t *)calloc(QCOM_IPA_V55_SHARED_SIZE / 4u, 4u);
    CHECK(sram != NULL);
    CHECK(qcom_ipa_v55_sram_guards(sram, QCOM_IPA_V55_SHARED_SIZE, sm8550_flavor, sm8550_shared, 1) == 0);
    CHECK(sram[QCOM_IPA_SRAM_AP_V4_FILTER / 4u - 1u] == 0u && sram[QCOM_IPA_SRAM_AP_V4_FILTER / 4u - 2u] == 0u);
    CHECK(qcom_ipa_v55_sram_guards(sram, QCOM_IPA_V55_SHARED_SIZE, sm8550_flavor, sm8550_shared, 0) == 0);
    sram[QCOM_IPA_SRAM_STATS_FR / 4u - 1u] = 0x12345678u;
    CHECK(qcom_ipa_v55_sram_guards(sram, QCOM_IPA_V55_SHARED_SIZE, sm8550_flavor, sm8550_shared, 0) > 0);
    free(sram);

    /* SM8550 IPA v5.5 HW init register constants (SM8550 dataipa ipa_utils.c & ipahal_reg.c) */
    CHECK(QCOM_IPA_V55_QSB_MAX_WRITES == 0x8cu);
    CHECK(QCOM_IPA_V55_QSB_MAX_READS == 0x0u);
    CHECK(QCOM_IPA_COMP_CFG_GSI_INORDER_DIS == 0x180u);
    CHECK(QCOM_IPA_V55_IDLE_DEBOUNCE_THRESH == 256u);
    CHECK(QCOM_IPA_V55_ROUTE_DEFAULT == 0x1010u);
    CHECK(QCOM_IPA_ENDP_INIT_CTRL_STATUS == 0x68u);
    CHECK(QCOM_IPA_ENDP_INIT_PROD_CFG == 0x6cu);
    CHECK(QCOM_IPA_V55_WAN_TX_STATUS == 0x22du);

    /* GSI 3.0 EE0 rings: CMD_TX(12,14), LAN_RX(13,16), WAN_TX(11,2), WAN_RX(1,24) */
    struct QcomGsiRing rings[4];
    for (unsigned i = 0; i < 4u; ++i)
        CHECK(qcom_gsi_ring(&rings[i], i, 32u, 32u, MwArena) == 0);
    CHECK(rings[0].channel == 12u && rings[0].endpoint == 14u && rings[0].tx == 1u);
    CHECK(rings[1].channel == 13u && rings[1].endpoint == 16u && rings[1].tx == 0u);
    CHECK(rings[2].channel == 11u && rings[2].endpoint == 2u  && rings[2].tx == 1u);
    CHECK(rings[3].channel == 1u  && rings[3].endpoint == 24u && rings[3].tx == 0u);
    CHECK(QCOM_IPA_V55_EP_MODEM_AP_RX == 22u && QCOM_IPA_V55_EP_WAN_RX == 24u);
    CHECK(QCOM_IPA_REG_IRQ_STTS == 0x0000c008u);
    /* APPS_WAN_PROD (ep 2) must route exception status to Q6_WAN_CONS (22) with STATUS_PKT_SUPPRESS=1
     * at ENDP_STATUS_n (+0x40 = 64 -> 0x22d, per SM8550 dataipa ipa_dp.c:5717-5728). */
    {
        unsigned found_status = 0u;
        for (unsigned i = 0; i < sizeof(mwProducer) / sizeof(*mwProducer); ++i) {
            if (mwProducer[i].offset == 64u) {
                CHECK(mwProducer[i].value == 0x22du);
                found_status++;
            }
        }
        CHECK(found_status == 1u);
    }
    /* APPS_WAN_CONS (ep 24) must select IPA_v5_5_GROUP_DL = 1 at ENDP_INIT_RSRC_GRP (+0x38 = 56)
     * and TX_SEL = IPA_TX_INSTANCE_DL = 1 at IPA_ENDP_INIT_PROD_CFG_n (+0x6c = 108). */
    {
        unsigned found_rsrc = 0u, found_prod_cfg = 0u;
        for (unsigned i = 0; i < sizeof(mwConsumer) / sizeof(*mwConsumer); ++i) {
            if (mwConsumer[i].offset == 56u) {
                CHECK(mwConsumer[i].value == 1u);
                found_rsrc++;
            }
            if (mwConsumer[i].offset == QCOM_IPA_ENDP_INIT_PROD_CFG) {
                CHECK(mwConsumer[i].value == QCOM_IPA_V55_TX_INSTANCE_DL);
                found_prod_cfg++;
            }
        }
        CHECK(found_rsrc == 1u);
        CHECK(found_prod_cfg == 1u);
    }
    /* PR #20 regression: compile-time WAN register counts & transport gate (timers=1 -> 23, timers=0 -> 19)
     * plus SM8550 IPA v5.5 HWIO RMSK proof for strict mwProgram() readback (+0x40 RMSK 0x3ff, +0x6c RMSK 0xfffffff7). */
    CHECK(QCOM_IPA_WAN_BASE_REG_COUNT == 19u);
    CHECK(QCOM_IPA_WAN_TIMERS_REG_COUNT == 23u);
    CHECK(mwExpectedRegCount(0) == 19u);
    CHECK(mwExpectedRegCount(1) == 23u);
    CHECK((QCOM_IPA_V55_WAN_TX_STATUS & 0x3ffu) == QCOM_IPA_V55_WAN_TX_STATUS);
    CHECK((QCOM_IPA_V55_TX_INSTANCE_DL & 0xfffffff7u) == QCOM_IPA_V55_TX_INSTANCE_DL);
    {
        volatile uint32_t wan[32];
        volatile uint32_t timers[12];
        memset((void *)wan, 0, sizeof(wan));
        memset((void *)timers, 0, sizeof(timers));
        wan[1] = 5u; wan[2] = 0u; wan[7] = 2u; wan[8] = 2u;
        timers[0] = 1u; timers[7] = 1u; timers[11] = 1u;
        /* Old hardcoded 22u must fail; actual 23u must pass when sdx70-timers=1. */
        wan[3] = 22u;
        CHECK(mwTransportReady(wan, timers) == 0);
        wan[3] = 23u;
        CHECK(mwTransportReady(wan, timers) == 1);
        /* Old hardcoded 18u must fail; actual 19u must pass when sdx70-timers=0. */
        timers[0] = 0u; timers[7] = 0u; timers[11] = 0u;
        wan[3] = 18u;
        CHECK(mwTransportReady(wan, timers) == 0);
        wan[3] = 19u;
        CHECK(mwTransportReady(wan, timers) == 1);
    }

    /* IPA v5.5 INIT_DRIVER QMI message TLVs (cold boot omits TLV 0x18 is_ssr_bootup) */
    uint8_t qmi[256];
    const size_t n = qcom_ipa_v55_init_request(qmi, sizeof(qmi), 1u, sm8550_flavor, sm8550_shared,
                                               CI_PLATFORM_MSM_ANDROID, QCOM_IPA_V55_SMEM_SIZE,
                                               QCOM_IPA_V55_SMEM_BASE + 0x10000u);
    CHECK(n == QCOM_IPA_V55_INIT_REQ_LEN && n == 189u);
    struct ci_msg m;
    CHECK(ci_parse(qmi, n, &m) && m.id == CI_INIT_DRIVER && m.type == CI_QMI_REQUEST);
    uint16_t tlen = 0;
    const uint8_t *v4r = ci_find(&m, 0x12u, &tlen);
    CHECK(v4r && tlen == 8u && ci_le32(v4r) == QCOM_IPA_SRAM_V4_ROUTE && ci_le32(v4r + 4) == 10u);
    const uint8_t *ctrl_ep = ci_find(&m, 0x17u, &tlen);
    CHECK(ctrl_ep && tlen == 4u && ci_le32(ctrl_ep) == 24u);
    CHECK(ci_find(&m, 0x18u, &tlen) == NULL);
    const uint8_t *drop_base = ci_find(&m, 0x21u, &tlen);
    CHECK(drop_base && tlen == 4u && ci_le32(drop_base) == QCOM_IPA_SRAM_STATS_DROP && ci_le32(drop_base) == 0x3870u);
    const uint8_t *drop_sz = ci_find(&m, 0x22u, &tlen);
    CHECK(drop_sz && tlen == 4u && ci_le32(drop_sz) == QCOM_IPA_SRAM_STATS_DROP_SZ && ci_le32(drop_sz) == 0x20u);
    const uint8_t *fnr = ci_find(&m, 0x23u, &tlen);
    CHECK(fnr && tlen == 10u && ci_le32(fnr) == QCOM_IPA_SRAM_STATS_FR &&
          ci_le32(fnr + 4) == QCOM_IPA_V55_Q6_FNR_STATS_SIZE &&
          fnr[8] == QCOM_IPA_V55_Q6_FNR_START_IDX && fnr[9] == QCOM_IPA_V55_Q6_FNR_END_IDX &&
          ((uint32_t)fnr[9] + 1u) * 16u <= QCOM_IPA_SRAM_STATS_FR_SZ);
    const uint8_t *q6s = ci_find(&m, 0x24u, &tlen);
    CHECK(q6s && tlen == 8u && ci_le32(q6s + 4) == QCOM_IPA_V55_SMEM_SIZE);
    const uint8_t *q6p = ci_find(&m, 0x25u, &tlen);
    CHECK(q6p && tlen == 8u && ci_le32(q6p) == QCOM_IPA_V55_SMEM_BASE + 0x10000u && ci_le32(q6p + 4) == 2048u);

    /* Peripheral stats init */
    uint32_t stats[512];
    memset(stats, 0, sizeof(stats));
    CHECK(marble_ipa_stats_init(stats, sizeof(stats)) == 0);
    CHECK(stats[0] == 12u);

    if (!failures) printf("PASS SM8550 IPA v5.5 (resources, guards, GSI 3.0, QMI 0x31)\n");
}

/* ------------------------------------------------------------------ 3b. IPA Tables, WAN Rules, Handshake */
static void test_ipa_tables_wan_and_handshake(void)
{
    /* 1. Verify IPA v5.5 table init (slots 1..7) & filter pipe bitmap 0x94e6 */
    uint64_t *arena = (uint64_t *)calloc(MwArena / 8u, 8u);
    CHECK(arena != NULL);
    struct MarbleIpaImmediate init_cmd[7];
    memset(init_cmd, 0, sizeof(init_cmd));
    CHECK(marble_ipa_tables(arena, MwArena, init_cmd) == 0);
    const uint64_t expected_bitmap =
        (1ull << 1) | (1ull << 2) | (1ull << 5) | (1ull << 6) |
        (1ull << 7) | (1ull << 10) | (1ull << 12) | (1ull << 15);
    CHECK(expected_bitmap == 0x94e6ull);
    CHECK(arena[0xa100 / 8u] == expected_bitmap);
    for (unsigned i = 0; i < 19u; ++i) CHECK(arena[0xa000 / 8u + i] == 0x10001ull);
    for (unsigned i = 1u; i <= 8u; ++i) CHECK(arena[0xa100 / 8u + i] == 0x10001ull);
    CHECK(init_cmd[0].opcode == 9u && init_cmd[1].opcode == 19u && init_cmd[2].opcode == 19u);
    CHECK(init_cmd[3].opcode == 7u && init_cmd[4].opcode == 8u &&
          init_cmd[5].opcode == 3u && init_cmd[6].opcode == 4u);
    for (unsigned slot = 1u; slot <= 7u; ++slot) {
        CHECK(marble_ipa_table_tre((uint32_t *)arena, MwArena, slot, &init_cmd[slot - 1u]) == 0);
        const uint32_t *tre = ((const uint32_t *)arena) + 4u * slot;
        CHECK(tre[0] == 0x20008000u + 32u * slot && tre[2] == init_cmd[slot - 1u].opcode && tre[3] == 0x30600u);
    }

    /* 2. Stage QMI 0x23 filter rule -> rule tables -> WAN publish slots 8..12 -> 0x24 notify */
    uint8_t req23[256];
    memset(req23, 0, sizeof(req23));
    struct ci_buf b = { req23, sizeof(req23), 0, 0 };
    ci_header(&b, CI_QMI_REQUEST, 7u, 0x23u);
    /* TLV 0x15: filter_spec_ex_list (1 rule, MarbleRuleSize=173 bytes:
     * ip=0 (IPv4), bitmap=0x0002 (protocol), r[8]=1, r[9]=6 (TCP),
     * action=0, rt_tbl_valid=1, route=1, mux_valid=0, rule_id=0x42, hashable=0) */
    uint8_t rule_tlv[1 + MarbleRuleSize];
    memset(rule_tlv, 0, sizeof(rule_tlv));
    rule_tlv[0] = 1u; /* count = 1 */
    rule_tlv[1 + 0] = 0u;    /* IPv4 */
    rule_tlv[1 + 4] = 0x02u; /* bitmap = (1 << 1) = protocol equation */
    rule_tlv[1 + 8] = 1u;    /* protocol equation enabled */
    rule_tlv[1 + 9] = 6u;    /* TCP */
    rule_tlv[1 + 154] = 0u;  /* action = pass to routing */
    rule_tlv[1 + 158] = 1u;  /* rt_tbl_hdl_valid = 1 */
    rule_tlv[1 + 159] = 1u;  /* route table index = 1 */
    rule_tlv[1 + 163] = 0u;  /* mux_id_valid = 0 */
    rule_tlv[1 + 168] = 0x42u; /* modem rule ID = 0x42 */
    rule_tlv[1 + 172] = 0u;  /* hashable = 0 (v4 linear table -> used[0]) */
    ci_u8(&b, 0x15u); ci_u16(&b, (uint16_t)sizeof(rule_tlv)); ci_put(&b, rule_tlv, sizeof(rule_tlv));
    const size_t req23_len = ci_finish(&b);
    CHECK(req23_len == CI_QMI_HDR + 3u + sizeof(rule_tlv));

    struct ci_msg m23;
    CHECK(ci_parse(req23, req23_len, &m23));
    struct MarbleFilterCache cache;
    memset(&cache, 0, sizeof(cache));
    CHECK(marble_stage_filters(&cache, &m23) == 0);
    CHECK(cache.count == 1u && cache.generation == 1u);

    uint8_t rsp23[64];
    CHECK(marble_filter_reply(&cache, 7u, rsp23, sizeof(rsp23)) > 14u);

    unsigned used[4] = { 0, 0, 0, 0 };
    CHECK(marble_ipa_rule_tables(&cache, ((uint8_t *)arena) + 0xc000u, 0x4000u, used) == 0);
    CHECK(used[0] > 0u && used[0] <= 4088u && (used[0] & 7u) == 0u);

    struct MarbleIpaImmediate wan_cmd[5];
    memset(wan_cmd, 0, sizeof(wan_cmd));
    CHECK(marble_wan_commands(arena, MwArena, used, wan_cmd) == 0);
    CHECK(wan_cmd[0].opcode == 12u); /* REGISTER_WRITE cache flush to 0x404 */
    CHECK(((wan_cmd[0].data[0] >> 16) & 0xffffu) == QCOM_IPA_REG_FILT_ROUT_CACHE_FLUSH);
    CHECK(wan_cmd[0].data[1] == QCOM_IPA_CACHE_FLUSH_FILTER);
    CHECK(marble_wan_header(0u) == 0x1318u && marble_wan_header(1u) == 0x1298u &&
          marble_wan_header(2u) == 0x1418u && marble_wan_header(3u) == 0x1398u);
    for (unsigned i = 0; i < 5u; ++i)
        CHECK(marble_ipa_table_tre((uint32_t *)arena, MwArena, 8u + i, &wan_cmd[i]) == 0);

    volatile int32_t pub[12] = { 1, 1, 0, 0, 0, 0, 12, 0, 5, 4, 1, 0 };
    uint8_t notif[128];
    const size_t notif_len = marble_ipa_notify(&cache, pub, notif, sizeof(notif));
    CHECK(notif_len > 20u);
    struct ci_msg mn;
    CHECK(ci_parse(notif, notif_len, &mn) && mn.id == 0x24u && mn.txn == 2u);

    uint8_t notif_rsp[32];
    const size_t nrsp_len = ci_success_rsp(notif_rsp, sizeof(notif_rsp), 2u, 0x24u);
    CHECK(marble_ipa_notify_reply(notif_rsp, nrsp_len) == 0);

    /* 2b. Subsequent (2nd) QMI 0x23 INSTALL_FILTER_RULE_REQ with optional 0x11..0x13 scalar TLVs,
     * double-buffered Bank 1 (0x14000) staging, live 6-cmd CMD_TX slots 13..18 + ring wrap (ord 256),
     * and gen=2 / txn=3 0x24 FILTER_INSTALLED_NOTIF_REQ + 0-rule clear (count=0). */
    {
        uint8_t req23_2[512];
        memset(req23_2, 0, sizeof(req23_2));
        struct ci_buf b2 = { req23_2, sizeof(req23_2), 0, 0 };
        ci_header(&b2, CI_QMI_REQUEST, 8u, 0x23u);
        ci_tlv_u32(&b2, 0x11u, QCOM_IPA_V55_EP_WAN_TX); /* source_pipe_index = 2 */
        ci_tlv_u32(&b2, 0x12u, 1u);                     /* num_ipv4_filters = 1 */
        ci_tlv_u32(&b2, 0x13u, 1u);                     /* num_ipv6_filters = 1 */
        uint8_t rules2[1 + 2 * MarbleRuleSize];
        memset(rules2, 0, sizeof(rules2));
        rules2[0] = 2u;
        /* Rule 0: IPv4 UDP (protocol 17), route=2, rule_id=0x51, linear */
        rules2[1 + 0] = 0u;
        rules2[1 + 4] = 0x02u;
        rules2[1 + 8] = 1u;
        rules2[1 + 9] = 17u;
        rules2[1 + 158] = 1u;
        rules2[1 + 159] = 2u;
        rules2[1 + 168] = 0x51u;
        /* Rule 1: IPv6 TCP (protocol 6), route=3, rule_id=0x52, hashable (used[3]) */
        uint8_t *r1 = rules2 + 1u + MarbleRuleSize;
        r1[0] = 1u; /* IPv6 */
        r1[4] = 0x02u;
        r1[8] = 1u;
        r1[9] = 6u;
        r1[158] = 1u;
        r1[159] = 3u;
        r1[168] = 0x52u;
        r1[172] = 1u; /* hashable -> v6 hash table */
        ci_u8(&b2, 0x15u); ci_u16(&b2, (uint16_t)sizeof(rules2)); ci_put(&b2, rules2, sizeof(rules2));
        const size_t req23_2_len = ci_finish(&b2);
        CHECK(req23_2_len > CI_QMI_HDR + sizeof(rules2));

        struct ci_msg m23_2;
        CHECK(ci_parse(req23_2, req23_2_len, &m23_2));
        CHECK(marble_stage_filters(&cache, &m23_2) == 0);
        CHECK(cache.count == 2u && cache.generation == 2u);

        uint8_t rsp23_2[64];
        const size_t rsp2_len = marble_filter_reply(&cache, 8u, rsp23_2, sizeof(rsp23_2));
        struct ci_msg mr2;
        uint16_t rlen = 0;
        uint16_t qerr = 0xffffu;
        CHECK(rsp2_len > 14u && ci_parse(rsp23_2, rsp2_len, &mr2) &&
              mr2.type == CI_QMI_RESPONSE && mr2.txn == 8u && mr2.id == 0x23u &&
              ci_result(&mr2, &qerr) == 0 && qerr == 0u);
        const uint8_t *ids = ci_find(&mr2, 0x11u, &rlen);
        CHECK(ids && rlen == 9u && ids[0] == 2u &&
              ci_le32(ids + 1u) == 0x51u && ci_le32(ids + 5u) == 0x52u);

        unsigned used2[4] = { 0, 0, 0, 0 };
        CHECK(marble_ipa_rule_tables(&cache, ((uint8_t *)arena) + marble_wan_bank_offset(1u),
                                     MarbleWanBankBytes, used2) == 0);
        CHECK(used2[0] > 0u && used2[1] == 0u && used2[2] == 0u && used2[3] > 0u);

        struct MarbleIpaImmediate wan_cmd2[6];
        memset(wan_cmd2, 0, sizeof(wan_cmd2));
        CHECK(marble_wan_commands_bank(arena, MwArena, 1u, used2, wan_cmd2) == 0);
        wan_cmd2[5] = wan_cmd2[0]; /* Trailing live filter cache flush */
        CHECK(arena[0xb000 / 8u + 0u] == 0x20014000ull);
        CHECK(arena[0xb000 / 8u + 1u] == 0x10001ull);
        CHECK(arena[0xb000 / 8u + 2u] == 0x10001ull);
        CHECK(arena[0xb000 / 8u + 3u] == 0x20017000ull);
        for (unsigned i = 0; i < 6u; ++i)
            CHECK(marble_ipa_table_tre((uint32_t *)arena, MwArena, 13u + i, &wan_cmd2[i]) == 0);
        /* Verify ring wraparound at ordinal 256 maps to ring index 0 and payload 0x8000 */
        CHECK(marble_ipa_table_tre((uint32_t *)arena, MwArena, 256u, &wan_cmd2[0]) == 0);
        CHECK(((const uint32_t *)arena)[0] == 0x20008000u && ((const uint32_t *)arena)[2] == 12u);

        volatile int32_t pub2[12] = { 1, 2, 0, 0, 0, 0, 18, 0, 6, 4, 2, 0 };
        uint8_t notif2[128];
        const size_t notif2_len = marble_ipa_notify_txn(&cache, pub2, 3u, notif2, sizeof(notif2));
        struct ci_msg mn2;
        CHECK(notif2_len > 20u && ci_parse(notif2, notif2_len, &mn2) &&
              mn2.id == 0x24u && mn2.txn == 3u);
        uint8_t notif2_rsp[32];
        const size_t nrsp2_len = ci_success_rsp(notif2_rsp, sizeof(notif2_rsp), 3u, 0x24u);
        CHECK(marble_ipa_notify_reply_txn(notif2_rsp, nrsp2_len, 3u) == 0);
        CHECK(marble_ipa_notify_reply_txn(notif2_rsp, nrsp2_len, 2u) == -2);

        /* 0-rule clear (count=0): resets all 4 headers to 0x10001 and emits valid 0x24 (rule_id_len=0) */
        uint8_t req23_clear[32];
        struct ci_buf bc = { req23_clear, sizeof(req23_clear), 0, 0 };
        ci_header(&bc, CI_QMI_REQUEST, 9u, 0x23u);
        ci_u8(&bc, 0x15u); ci_u16(&bc, 1u); ci_u8(&bc, 0u);
        const size_t clear_len = ci_finish(&bc);
        struct ci_msg mc;
        CHECK(ci_parse(req23_clear, clear_len, &mc) && marble_stage_filters(&cache, &mc) == 0);
        CHECK(cache.count == 0u && cache.generation == 3u);
        unsigned used3[4] = { 99, 99, 99, 99 };
        CHECK(marble_ipa_rule_tables(&cache, ((uint8_t *)arena) + marble_wan_bank_offset(0u),
                                     MarbleWanBankBytes, used3) == 0);
        CHECK(!used3[0] && !used3[1] && !used3[2] && !used3[3]);
        CHECK(marble_wan_commands_bank(arena, MwArena, 0u, used3, wan_cmd2) == 0);
        for (unsigned i = 0; i < 4u; ++i) CHECK(arena[0xb000 / 8u + i] == 0x10001ull);
        volatile int32_t pub3[12] = { 1, 3, 0, 0, 0, 0, 24, 0, 6, 4, 3, 0 };
        CHECK(marble_ipa_notify_txn(&cache, pub3, 4u, notif2, sizeof(notif2)) > 16u);

        /* PR #21 regression 1: 0-rule clear 0x23 with optional TLV 0x15 omitted (0x11=2, 0x12=0, 0x13=0)
         * parses as count == 0 cleanly (per SM8550 dataipa ipa_qmi_service.c:1522). */
        {
            uint8_t req23_no15[48];
            struct ci_buf bn = { req23_no15, sizeof(req23_no15), 0, 0 };
            ci_header(&bn, CI_QMI_REQUEST, 10u, 0x23u);
            ci_tlv_u32(&bn, 0x11u, QCOM_IPA_V55_EP_WAN_TX);
            ci_tlv_u32(&bn, 0x12u, 0u);
            ci_tlv_u32(&bn, 0x13u, 0u);
            const size_t no15_len = ci_finish(&bn);
            struct ci_msg m_no15;
            CHECK(ci_parse(req23_no15, no15_len, &m_no15) &&
                  marble_stage_filters(&cache, &m_no15) == 0);
            CHECK(cache.count == 0u && cache.generation == 4u);
            unsigned used_no15[4] = { 7, 7, 7, 7 };
            CHECK(marble_ipa_rule_tables(&cache, ((uint8_t *)arena) + marble_wan_bank_offset(1u),
                                         MarbleWanBankBytes, used_no15) == 0);
            CHECK(!used_no15[0] && !used_no15[1] && !used_no15[2] && !used_no15[3]);
            CHECK(marble_wan_commands_bank(arena, MwArena, 1u, used_no15, wan_cmd2) == 0);
            for (unsigned i = 0; i < 4u; ++i) CHECK(arena[0xb000 / 8u + i] == 0x10001ull);
            volatile int32_t pub4[12] = { 1, 4, 0, 0, 0, 0, 30, 0, 6, 4, 4, 0 };
            CHECK(marble_ipa_notify_txn(&cache, pub4, 5u, notif2, sizeof(notif2)) > 16u);

            /* Negative: missing 0x15/0x16 with nonzero num_ipv4 or no 0x12/0x13 MUST still fail -3 */
            struct ci_buf bbad = { req23_no15, sizeof(req23_no15), 0, 0 };
            ci_header(&bbad, CI_QMI_REQUEST, 11u, 0x23u);
            ci_tlv_u32(&bbad, 0x12u, 1u);
            ci_tlv_u32(&bbad, 0x13u, 0u);
            struct ci_msg mbad;
            CHECK(ci_parse(req23_no15, ci_finish(&bbad), &mbad) &&
                  marble_stage_filters(&cache, &mbad) == -3);
            CHECK(cache.generation == 4u);

            struct ci_buf bempty = { req23_no15, sizeof(req23_no15), 0, 0 };
            ci_header(&bempty, CI_QMI_REQUEST, 12u, 0x23u);
            CHECK(ci_parse(req23_no15, ci_finish(&bempty), &mbad) &&
                  marble_stage_filters(&cache, &mbad) == -3);
            CHECK(cache.generation == 4u);
        }

        /* PR #21 regression 2: VoLTE/IMS rule with is_mux_id_valid == 1 (mux_id = 5) and
         * metadata_meq32 via TLV 0x16 (filter_spec_ex2_list) encodes cleanly per SM8550 dataipa
         * (rmnet_ipa.c:748-750, 1012-1043; ipahal_fltrt.c:826-942); mux_id > 255 or dual
         * 0x15+0x16 is rejected. */
        {
            uint8_t req23_ims[256];
            struct ci_buf bi = { req23_ims, sizeof(req23_ims), 0, 0 };
            ci_header(&bi, CI_QMI_REQUEST, 13u, 0x23u);
            uint8_t ims_tlv[1 + MarbleRuleSize];
            memset(ims_tlv, 0, sizeof(ims_tlv));
            ims_tlv[0] = 1u;
            ims_tlv[1 + 0] = 1u;       /* IPv6 */
            ims_tlv[1 + 4] = 0x02u;    /* bitmap: protocol (bit 1) | metadata (bit 9) = 0x0202 */
            ims_tlv[1 + 5] = 0x02u;
            ims_tlv[1 + 8] = 1u;       /* protocol_eq_present */
            ims_tlv[1 + 9] = 17u;      /* UDP */
            ims_tlv[1 + 143] = 1u;     /* metadata_meq32_present */
            ims_tlv[1 + 145] = 0x00u; ims_tlv[1 + 148] = 0xffu; /* mask 0xff000000 */
            ims_tlv[1 + 149] = 0x00u; ims_tlv[1 + 152] = 0x05u; /* value mux 5 << 24 */
            ims_tlv[1 + 158] = 1u;     /* rt_tbl_hdl_valid */
            ims_tlv[1 + 159] = 2u;     /* route table 2 */
            ims_tlv[1 + 163] = 1u;     /* is_mux_id_valid = 1 */
            ims_tlv[1 + 164] = 5u;     /* mux_id = 5 */
            ims_tlv[1 + 168] = 0x88u;  /* rule_id */
            ci_u8(&bi, 0x16u); ci_u16(&bi, (uint16_t)sizeof(ims_tlv)); ci_put(&bi, ims_tlv, sizeof(ims_tlv));
            struct ci_msg m_ims;
            CHECK(ci_parse(req23_ims, ci_finish(&bi), &m_ims) &&
                  marble_stage_filters(&cache, &m_ims) == 0);
            CHECK(cache.count == 1u && cache.generation == 5u);
            unsigned used_ims[4] = { 0, 0, 0, 0 };
            CHECK(marble_ipa_rule_tables(&cache, ((uint8_t *)arena) + marble_wan_bank_offset(0u),
                                         MarbleWanBankBytes, used_ims) == 0);
            CHECK(used_ims[2] == 24u); /* 8 hdr + 8 extra (proto) + 8 metadata mask/val */

            /* Invalid mux_id > 255 fails rule encoding */
            uint8_t bad_mux_rule[MarbleRuleSize];
            memcpy(bad_mux_rule, ims_tlv + 1u, MarbleRuleSize);
            bad_mux_rule[164] = 0x00u; bad_mux_rule[165] = 0x01u; /* mux_id = 256 */
            uint8_t hw_out[64];
            CHECK(marble_ipa_rule(bad_mux_rule, 1u, hw_out, sizeof(hw_out)) == 0u);

            /* Both 0x15 and 0x16 in one request MUST be rejected (-2) */
            uint8_t req23_both[64];
            struct ci_buf bboth = { req23_both, sizeof(req23_both), 0, 0 };
            ci_header(&bboth, CI_QMI_REQUEST, 14u, 0x23u);
            ci_u8(&bboth, 0x15u); ci_u16(&bboth, 1u); ci_u8(&bboth, 0u);
            ci_u8(&bboth, 0x16u); ci_u16(&bboth, 1u); ci_u8(&bboth, 0u);
            struct ci_msg mboth;
            CHECK(ci_parse(req23_both, ci_finish(&bboth), &mboth) &&
                  marble_stage_filters(&cache, &mboth) == -2);
        }

        /* PR #21 regression 3: Unencodable 0x23 rule returns explicit QMI FAILURE (never silent
         * SUCCESS with missing 0x24) while preserving existing active WAN rules & generation. */
        {
            const struct MarbleFilterCache active_before = cache;
            struct MarbleFilterCache staged = cache;
            uint8_t req23_unsup[256];
            struct ci_buf bu = { req23_unsup, sizeof(req23_unsup), 0, 0 };
            ci_header(&bu, CI_QMI_REQUEST, 15u, 0x23u);
            uint8_t unsup_tlv[1 + MarbleRuleSize];
            memset(unsup_tlv, 0, sizeof(unsup_tlv));
            unsup_tlv[0] = 1u;
            unsup_tlv[1 + 0] = 0u;     /* IPv4 */
            unsup_tlv[1 + 4] = 0x04u;  /* bitmap bit 2 = TC equation (not encoded by marble_ipa_rule) */
            unsup_tlv[1 + 40] = 1u;    /* tc_eq_present */
            unsup_tlv[1 + 158] = 1u;
            unsup_tlv[1 + 159] = 1u;
            unsup_tlv[1 + 168] = 0x99u;
            ci_u8(&bu, 0x15u); ci_u16(&bu, (uint16_t)sizeof(unsup_tlv));
            ci_put(&bu, unsup_tlv, sizeof(unsup_tlv));
            struct ci_msg m_unsup;
            CHECK(ci_parse(req23_unsup, ci_finish(&bu), &m_unsup));
            CHECK(marble_stage_filters(&staged, &m_unsup) == 0);
            unsigned used_unsup[4] = { 0, 0, 0, 0 };
            CHECK(marble_ipa_rule_tables(&staged, ((uint8_t *)arena) + marble_wan_bank_offset(1u),
                                         MarbleWanBankBytes, used_unsup) == -3);
            /* Existing active cache remains completely untouched */
            CHECK(cache.count == active_before.count &&
                  cache.generation == active_before.generation &&
                  memcmp(cache.rules[0], active_before.rules[0], MarbleRuleSize) == 0);
            /* Error response MUST carry QMI_RESULT_FAILURE_V01 (1) + NOT_SUPPORTED (0x5e) and NO TLV 0x11 */
            uint8_t err_rsp[32];
            const size_t err_len = marble_filter_error_reply(m_unsup.txn, MarbleQmiErrNotSupported,
                                                             err_rsp, sizeof(err_rsp));
            struct ci_msg m_err;
            uint16_t err_code = 0u, opt_len = 0u;
            CHECK(err_len == 14u && ci_parse(err_rsp, err_len, &m_err) &&
                  m_err.type == CI_QMI_RESPONSE && m_err.txn == 15u && m_err.id == 0x23u);
            CHECK(ci_result(&m_err, &err_code) == -1 && err_code == MarbleQmiErrNotSupported);
            CHECK(ci_find(&m_err, 0x11u, &opt_len) == NULL);
            /* Zero error argument falls back to IPA_QMI_ERR_INTERNAL_V01 (3) */
            const size_t int_len = marble_filter_error_reply(16u, 0u, err_rsp, sizeof(err_rsp));
            CHECK(int_len == 14u && ci_parse(err_rsp, int_len, &m_err) &&
                  ci_result(&m_err, &err_code) == -1 && err_code == MarbleQmiErrInternal);
        }
    }
    free(arena);

    /* 3. Handshake deadlock regression: modem sends 0x20 + 0x35 BEFORE 0x21 reply */
    struct ci_handshake hs;
    ci_setup(&hs);
    ci_on_indication_register_answered(&hs);
    CHECK(ci_ready_step(&hs).send_init_complete == 0);
    ci_on_driver_init_complete_answered(&hs);
    CHECK(ci_ready_step(&hs).send_init_complete == 0);
    /* Now 0x21 INIT_DRIVER reply succeeds -> calling ci_ready_step MUST emit 0x22! */
    ci_on_init_driver_success(&hs);
    struct ci_step step = ci_ready_step(&hs);
    CHECK(step.send_init_complete == 1 && step.start_modem == 0);
    ci_indication_sent(&hs);
    step = ci_ready_step(&hs);
    CHECK(step.send_init_complete == 0 && step.start_modem == 1 && hs.initial_boot == 0);

    /* Verify normal ordering too: 0x21 first, then 0x20, then 0x35 */
    ci_setup(&hs);
    ci_on_init_driver_success(&hs);
    CHECK(ci_ready_step(&hs).send_init_complete == 0);
    ci_on_indication_register_answered(&hs);
    CHECK(ci_ready_step(&hs).send_init_complete == 0);
    ci_on_driver_init_complete_answered(&hs);
    CHECK(ci_ready_step(&hs).send_init_complete == 1);

    if (!failures) printf("PASS IPA v5.5 Tables, WAN Rules (slots 8..12), 0x24 Notify & Handshake Deadlock Fix\n");
}

/* ------------------------------------------------------------------ 3c. SMEM 497 Allocation in mpssPart */
static void wr32_le(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static void wr16_le(uint8_t *p, uint16_t v)
{
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8);
}

static void test_smem_497_mpss_alloc(void)
{
    const uint32_t smem_size = 0x40000u; /* 256 KiB synthetic SMEM image */
    uint8_t *mem = (uint8_t *)calloc(1u, smem_size);
    CHECK(mem != NULL);

    /* Build SMEM TOC at end of SMEM (last 4 KiB): magic "$TOC", version=1, num=1, header=32 bytes */
    const uint32_t ptable_off = smem_size - 4096u;
    wr32_le(mem + ptable_off + 0u, 0x434f5424u); /* "$TOC" */
    wr32_le(mem + ptable_off + 4u, 1u);          /* version 1 */
    wr32_le(mem + ptable_off + 8u, 1u);          /* 1 entry */

    /* Entry 0 at ptable_off + 32 (TOC_HEADER): APPS(0) <-> MPSS(1), offset=0x1000, size=0x20000, cacheline=64 */
    const uint32_t part_off = 0x1000u, part_sz = 0x20000u;
    wr32_le(mem + ptable_off + 32u + 0u, part_off);
    wr32_le(mem + ptable_off + 32u + 4u, part_sz);
    wr32_le(mem + ptable_off + 32u + 8u, 0u);
    wr16_le(mem + ptable_off + 32u + 12u, QCOM_SMEM_HOST_APPS);
    wr16_le(mem + ptable_off + 32u + 14u, 1u); /* HOST_MPSS */
    wr32_le(mem + ptable_off + 32u + 16u, 64u);

    /* Private partition header at part_off: magic "$PRT", host0=0, host1=1, size, free_uncached=32, free_cached=part_sz */
    wr32_le(mem + part_off + 0u, 0x54525024u);
    wr16_le(mem + part_off + 4u, QCOM_SMEM_HOST_APPS);
    wr16_le(mem + part_off + 6u, 1u);
    wr32_le(mem + part_off + 8u, part_sz);
    wr32_le(mem + part_off + 12u, 32u);
    wr32_le(mem + part_off + 16u, part_sz);

    const QcomSmem smem = { mem, smem_size };
    QcomSmemPartition mpssPart;
    memset(&mpssPart, 0, sizeof(mpssPart));
    CHECK(qcom_smem_partition(&smem, QCOM_SMEM_HOST_APPS, 1u, &mpssPart) == QcomSmemOk);

    uint32_t off = 0, sz = 0;
    CHECK(qcom_smem_find(&smem, &mpssPart, QCOM_IPA_V55_SMEM_ITEM, &off, &sz) == QcomSmemMissing);
    CHECK(qcom_smem_alloc(&smem, &mpssPart, QCOM_IPA_V55_SMEM_ITEM, QCOM_IPA_V55_SMEM_SIZE) == QcomSmemOk);
    /* Second allocation returns QcomSmemExists and preserves existing item */
    CHECK(qcom_smem_alloc(&smem, &mpssPart, QCOM_IPA_V55_SMEM_ITEM, QCOM_IPA_V55_SMEM_SIZE) == QcomSmemExists);
    CHECK(qcom_smem_find(&smem, &mpssPart, QCOM_IPA_V55_SMEM_ITEM, &off, &sz) == QcomSmemOk);
    CHECK(sz == QCOM_IPA_V55_SMEM_SIZE && (off & 7u) == 0u && off > part_off && off + sz <= part_off + part_sz);

    /* Verify allocated SMEM 497 range is valid for IPA v5.5 SMMU and peripheral stats init */
    ArmSmmu4KRange ranges[3];
    CHECK(qcom_ipa_v55_ap_ranges(ranges, QCOM_IPA_V55_SID_AP, 36u, 0x8d4000000ull, MwArena, off, sz) == 0);
    CHECK(marble_ipa_stats_init((volatile uint32_t *)(mem + off), sz) == 0);
    CHECK(((uint32_t *)(mem + off))[0] == 12u);

    free(mem);
    if (!failures) printf("PASS SMEM Item 497 (0xb000) Allocation & Lookup in mpssPart\n");
}

/* ------------------------------------------------------------------ 3d. Multi-Service Bootstage & RadioPeers */
struct FakeControlSvc {
    unsigned stage;
    unsigned updates;
};
static int fake_apply_bootstage(void *svc, unsigned stage)
{
    struct FakeControlSvc *c = (struct FakeControlSvc *)svc;
    c->stage = stage;
    c->updates++;
    return 1;
}

struct FakeRadioTestCtx {
    uint32_t peer_node[4], peer_port[4];
    unsigned dcm_announced;
    unsigned dcm_ready;
    unsigned del_count;
};
static void fake_update_dcm(struct FakeRadioTestCtx *ctx)
{
    ctx->dcm_ready = (ctx->dcm_announced && ctx->peer_port[3] != 0u) ? 1u : 0u;
}
static void fake_qrtr_new_server(void *c, uint32_t svc, uint32_t inst, uint32_t node, uint32_t port)
{
    struct FakeRadioTestCtx *ctx = (struct FakeRadioTestCtx *)c;
    if (inst == 1u && port) {
        for (unsigned i = 0; i < 4u; ++i) {
            if (marble_radio_queries[i].service == svc) {
                ctx->peer_node[i] = node;
                ctx->peer_port[i] = port;
            }
        }
        fake_update_dcm(ctx);
    }
}
static void fake_qrtr_del_server(void *c, uint32_t svc, uint32_t inst, uint32_t node, uint32_t port)
{
    struct FakeRadioTestCtx *ctx = (struct FakeRadioTestCtx *)c;
    (void)inst;
    ctx->del_count++;
    for (unsigned i = 0; i < 4u; ++i) {
        if (marble_radio_queries[i].service == svc &&
            ctx->peer_node[i] == node && ctx->peer_port[i] == port) {
            ctx->peer_node[i] = 0u;
            ctx->peer_port[i] = 0u;
        }
    }
    fake_update_dcm(ctx);
}

static void build_qrtr_ctrl_pkt(uint8_t out[QRTR_HDR_LEN + QRTR_CTRL_LEN],
                                uint32_t type, uint32_t svc, uint32_t inst, uint32_t node, uint32_t port)
{
    memset(out, 0, QRTR_HDR_LEN + QRTR_CTRL_LEN);
    wr32_le(out + 0u, QRTR_PROTO_VER_1);
    wr32_le(out + 4u, type);
    wr32_le(out + 8u, node);
    wr32_le(out + 12u, QRTR_PORT_CTRL);
    wr32_le(out + 20u, QRTR_CTRL_LEN);
    wr32_le(out + 24u, QRTR_LOCAL_NODE);
    wr32_le(out + 28u, QRTR_PORT_CTRL);
    wr32_le(out + QRTR_HDR_LEN + 0u, type);
    wr32_le(out + QRTR_HDR_LEN + 4u, svc);
    wr32_le(out + QRTR_HDR_LEN + 8u, inst);
    wr32_le(out + QRTR_HDR_LEN + 12u, node);
    wr32_le(out + QRTR_HDR_LEN + 16u, port);
}

static void test_bootstage_and_radio_peers(void)
{
    /* 1. Multi-service bootstage sync: all 4 control services start at 0, move 0 -> 3 -> 0 together */
    CHECK(XIGUA_CTRL_COUNT == 4);
    struct XiguaBootstageSync sync;
    memset(&sync, 0, sizeof(sync));
    struct FakeControlSvc pci = { 99u, 0u }, acipc_bb = { 99u, 0u }, acipc = { 99u, 0u }, mav = { 99u, 0u };
    CHECK(xigua_bootstage_sync_register(&sync, XIGUA_CTRL_PCI, &pci, fake_apply_bootstage) == 1u);
    CHECK(xigua_bootstage_sync_register(&sync, XIGUA_CTRL_ACIPC_BB, &acipc_bb, fake_apply_bootstage) == 1u);
    CHECK(xigua_bootstage_sync_register(&sync, XIGUA_CTRL_PCI_MAV, &mav, fake_apply_bootstage) == 1u);
    CHECK(pci.stage == 0u && acipc_bb.stage == 0u && mav.stage == 0u);

    CHECK(xigua_bootstage_sync_publish(&sync, 3u, fake_apply_bootstage) == 3u);
    CHECK(sync.published == 3u && pci.stage == 3u && acipc_bb.stage == 3u && mav.stage == 3u);

    /* Late registration of IOAppleConvergedIPCControl immediately catches up to stage 3 */
    CHECK(xigua_bootstage_sync_register(&sync, XIGUA_CTRL_ACIPC, &acipc, fake_apply_bootstage) == 1u);
    CHECK(acipc.stage == 3u);

    /* Duplicate publish is a no-op */
    CHECK(xigua_bootstage_sync_publish(&sync, 3u, fake_apply_bootstage) == 0u);

    /* Transition back to 0 updates all 4 simultaneously */
    CHECK(xigua_bootstage_sync_publish(&sync, 0u, fake_apply_bootstage) == 4u);
    CHECK(sync.published == 0u && pci.stage == 0u && acipc_bb.stage == 0u && acipc.stage == 0u && mav.stage == 0u);

    /* Transition 0 -> 3 updates all 4 simultaneously */
    CHECK(xigua_bootstage_sync_publish(&sync, 3u, fake_apply_bootstage) == 4u);
    CHECK(sync.published == 3u && pci.stage == 3u && acipc_bb.stage == 3u && acipc.stage == 3u && mav.stage == 3u);

    /* Early bootstage==0 + CBC_POWER trap fix: do NOT retire bb_native_boot before DMS exits err 0x4a / mode=5 */
    unsigned power_gated = 0u;
    CHECK(xigua_baseband_boot_power_gate_update(0u, 1u, 0u, 0u, 0u, &power_gated) == 0u && power_gated == 0u);
    CHECK(xigua_baseband_boot_power_gate_update(0u, 1u, 1u, 0u, 0u, &power_gated) == 0u && power_gated == 0u);
    /* Once DMS has reached a ready mode, explicit CBC_POWER(0) gates & retires bootstage; CBC_POWER(1) un-gates */
    CHECK(xigua_baseband_boot_power_gate_update(0u, 1u, 0u, 1u, 0u, &power_gated) == 1u && power_gated == 1u);
    CHECK(xigua_baseband_boot_power_gate_update(0u, 1u, 1u, 1u, 0u, &power_gated) == 0u && power_gated == 0u);
    /* Active ABP reset or explicit CBC_RESET_MODEM always retires bb_native_boot */
    CHECK(xigua_baseband_boot_power_gate_update(0u, 1u, 0u, 0u, 1u, &power_gated) == 1u && power_gated == 1u);
    CHECK(xigua_baseband_boot_power_gate_update(1u, 0u, 1u, 0u, 0u, &power_gated) == 1u && power_gated == 0u);

    /* Post-IPA DPM/WDA gating & re-negotiation + SM8550 endpoint 24 + MarbleCellReport BBFW telemetry layout */
    CHECK(QCOM_BASEBAND_MODEM_TX_ENDPOINT == 24u);
    CHECK(sizeof(struct MarbleCellReport) == MARBLE_NET_REPORT_TOTAL_WORDS * sizeof(int32_t));
    CHECK(MARBLE_NET_REPORT_BASE_WORDS == 32u && MARBLE_NET_REPORT_TOTAL_WORDS == 40u);
    /* Embedded-IPA SDX70 legitimately reports dl_bytes=63 with ul_bytes=2048 on single-datagram QMAP */
    {
        QmDataFormat fmt;
        memset(&fmt, 0, sizeof(fmt));
        fmt.present = 0x1efu;
        fmt.link = CBD_LLP_RAW_IP;
        fmt.ul = CBD_DAP_QMAP;
        fmt.dl = CBD_DAP_QMAP;
        fmt.dl_count = 1u;
        fmt.dl_bytes = 63u;
        fmt.ul_count = 1u;
        fmt.ul_bytes = 2048u;
        CHECK(marble_wda_rx_limits(&fmt) == 1);
        fmt.dl_bytes = 0u;
        CHECK(marble_wda_rx_limits(&fmt) == 0);
        fmt.dl_bytes = 63u;
        fmt.ul_bytes = 1500u;
        CHECK(marble_wda_rx_limits(&fmt) == 0);
    }
    /* Defer DPM/WDA while IPA INIT_DRIVER is in flight (stages 1..4) */
    CHECK(xigua_baseband_data_ipa_action(1u, 3, 0u, 0u, 0u, 0u) == 0u);
    CHECK(xigua_baseband_data_ipa_action(1u, 4, 0u, 0u, 0u, 0u) == 0u);
    /* Start DPM/WDA once native_ipa_init[17] == 1 */
    CHECK(xigua_baseband_data_ipa_action(1u, 5, 1u, 0u, 0u, 0u) == 1u);
    /* If a premature pre-IPA DPM/WDA already finished (63 B), auto-retire and re-run on 0 -> 1 */
    CHECK(xigua_baseband_data_ipa_action(1u, 5, 1u, 1u, 1u, 0u) == 2u);
    /* Once re-run with IPA complete, do not re-trigger */
    CHECK(xigua_baseband_data_ipa_action(1u, 5, 1u, 1u, 1u, 1u) == 0u);
    /* Safe fallback on non-IPA boards or if IPA init was skipped/failed */
    CHECK(xigua_baseband_data_ipa_action(0u, 0, 0u, 0u, 0u, 0u) == 1u);
    CHECK(xigua_baseband_data_ipa_action(1u, 0, 0u, 0u, 0u, 0u) == 1u);
    CHECK(xigua_baseband_data_ipa_action(1u, 5, 0u, 0u, 0u, 0u) == 1u);

    /* 2. QRTR radioPeers[0..3] population (DMS=2, UIM=11, NAS=3, WDS=1), DEL_SERVER cleanup & IMS DCM gate */
    struct qrtr_state q;
    struct FakeRadioTestCtx rctx;
    memset(&rctx, 0, sizeof(rctx));
    qrtr_init(&q, QRTR_LOCAL_NODE, NULL, fake_qrtr_new_server, &rctx);
    qrtr_set_del_server_handler(&q, fake_qrtr_del_server);

    rctx.dcm_announced = 1u;
    fake_update_dcm(&rctx);
    CHECK(rctx.dcm_ready == 0u); /* Must stay 0 until WDS peer is known */

    uint8_t pkt[QRTR_HDR_LEN + QRTR_CTRL_LEN];
    const uint32_t svcs[4]  = { 2u, 11u, 3u, 1u };
    const uint32_t ports[4] = { 100u, 101u, 102u, 103u };
    for (unsigned i = 0; i < 4u; ++i) {
        build_qrtr_ctrl_pkt(pkt, QRTR_TYPE_NEW_SERVER, svcs[i], 1u, 7u, ports[i]);
        qrtr_receive(&q, pkt, sizeof(pkt));
        CHECK(rctx.peer_node[i] == 7u && rctx.peer_port[i] == ports[i]);
    }
    CHECK(rctx.dcm_ready == 1u); /* IMS DCM announced AND WDS peer known -> dcm[1] == 1 */

    /* DEL_SERVER for WDS clears radioPeers[3] and drops dcm[1] back to 0 */
    build_qrtr_ctrl_pkt(pkt, QRTR_TYPE_DEL_SERVER, 1u, 1u, 7u, 103u);
    qrtr_receive(&q, pkt, sizeof(pkt));
    CHECK(rctx.del_count == 1u && rctx.peer_port[3] == 0u && rctx.dcm_ready == 0u);

    /* SM8550 MPSS QRTR node == 0 regression test: local_node=1, remote node=0 must be accepted */
    struct qrtr_state q0;
    struct FakeRadioTestCtx rctx0;
    memset(&rctx0, 0, sizeof(rctx0));
    qrtr_init(&q0, QRTR_LOCAL_NODE, NULL, fake_qrtr_new_server, &rctx0);
    qrtr_set_del_server_handler(&q0, fake_qrtr_del_server);
    rctx0.dcm_announced = 1u;
    for (unsigned i = 0; i < 4u; ++i) {
        build_qrtr_ctrl_pkt(pkt, QRTR_TYPE_NEW_SERVER, svcs[i], 1u, 0u, ports[i]);
        qrtr_receive(&q0, pkt, sizeof(pkt));
        CHECK(q0.remote_node_known == 1 && q0.remote_node == 0u);
        CHECK(rctx0.peer_node[i] == 0u && rctx0.peer_port[i] == ports[i]);
    }
    CHECK(rctx0.dcm_ready == 1u);
    build_qrtr_ctrl_pkt(pkt, QRTR_TYPE_DEL_SERVER, 1u, 1u, 0u, 103u);
    qrtr_receive(&q0, pkt, sizeof(pkt));
    CHECK(rctx0.del_count == 1u && rctx0.peer_port[3] == 0u && rctx0.dcm_ready == 0u);

    if (!failures) printf("PASS Multi-Service Bootstage Sync (0<->3) & QRTR radioPeers / IMS DCM Gate\n");
}

/* ------------------------------------------------------------------ 4. APPS SMMU 4K (SID 0x4a0) */
struct FakeSmmu {
    uint32_t regs[0x40000 / 4u];
    unsigned lock_count, unlock_count;
};
static uint32_t fake_smmu_rd(void *ctx, uint32_t off) {
    struct FakeSmmu *s = (struct FakeSmmu *)ctx;
    return off < sizeof(s->regs) ? s->regs[off / 4u] : 0u;
}
static void fake_smmu_wr(void *ctx, uint32_t off, uint32_t val) {
    struct FakeSmmu *s = (struct FakeSmmu *)ctx;
    if (off < sizeof(s->regs)) s->regs[off / 4u] = val;
}
static bool fake_smmu_lock(void *ctx) { ((struct FakeSmmu *)ctx)->lock_count++; return true; }
static void fake_smmu_unlock(void *ctx) { ((struct FakeSmmu *)ctx)->unlock_count++; }

static int fake_smmu4k_rd32(void *ctx, size_t off, uint32_t *val) {
    struct FakeSmmu *s = (struct FakeSmmu *)ctx;
    if ((off & 3u) || off + 4u > sizeof(s->regs)) return 1;
    *val = s->regs[off / 4u];
    return 0;
}
static int fake_smmu4k_rd64(void *ctx, size_t off, uint64_t *val) {
    struct FakeSmmu *s = (struct FakeSmmu *)ctx;
    if ((off & 7u) || off + 8u > sizeof(s->regs)) return 1;
    *val = (uint64_t)s->regs[off / 4u] | ((uint64_t)s->regs[off / 4u + 1u] << 32);
    return 0;
}
static int fake_smmu4k_wr32(void *ctx, size_t off, uint32_t val) {
    struct FakeSmmu *s = (struct FakeSmmu *)ctx;
    if ((off & 3u) || off + 4u > sizeof(s->regs)) return 1;
    /* Emulate W1C FSR at cb+0x58 and TLBSTATUS=0 (sync complete) at cb+0x7f4 */
    if ((off & 0xfffu) == 0x58u) s->regs[off / 4u] &= ~val;
    else s->regs[off / 4u] = val;
    return 0;
}
static int fake_smmu4k_wr64(void *ctx, size_t off, uint64_t val) {
    struct FakeSmmu *s = (struct FakeSmmu *)ctx;
    if ((off & 7u) || off + 8u > sizeof(s->regs)) return 1;
    s->regs[off / 4u] = (uint32_t)val;
    s->regs[off / 4u + 1u] = (uint32_t)(val >> 32);
    return 0;
}
static int fake_smmu4k_barrier(void *ctx) { (void)ctx; return 0; }

static void test_smmu_4k_sid_0x4a0(void)
{
    /* Verify high-DRAM fuxi PA (0x8c0004000+) works with 36-bit and 40-bit OAS */
    ArmSmmu4KRange ranges[3];
    const uint64_t fuxi_pa = 0x8d4000000ull; /* 36-bit high DRAM on 12 GB SM8550 */
    CHECK(qcom_ipa_v55_ap_ranges(ranges, QCOM_IPA_V55_SID_AP, 36u, fuxi_pa, MwArena, 0x10000u, QCOM_IPA_V55_SMEM_SIZE) == 0);
    CHECK(ranges[0].iova == 0x146a8000u && ranges[0].physical == 0x146a8000u && ranges[0].bytes == 0x2000u);
    CHECK(0x146a9080u >= ranges[0].iova && 0x146a9080u < ranges[0].iova + ranges[0].bytes);
    CHECK(qcom_ipa_v55_ap_ranges(ranges, QCOM_IPA_V55_SID_AP, 36u, 0x146a9000ull, 0x1000u, 0x10000u, QCOM_IPA_V55_SMEM_SIZE) != 0);
    CHECK(ranges[1].iova == 0x20000000u && ranges[1].physical == fuxi_pa && ranges[1].bytes == MwArena);
    CHECK(ranges[2].iova == QCOM_IPA_V55_SMEM_BASE + 0x10000u && ranges[2].bytes == QCOM_IPA_V55_SMEM_SIZE);

    /* Reject uC SID 0x4a2 and reject PA >= (1 << 36) under 36-bit OAS, allow under 40-bit OAS */
    ArmSmmu4KRange ranges40[3];
    CHECK(qcom_ipa_v55_ap_ranges(ranges40, QCOM_IPA_V55_SID_UC, 36u, fuxi_pa, MwArena, 0x10000u, QCOM_IPA_V55_SMEM_SIZE) != 0);
    CHECK(qcom_ipa_v55_ap_ranges(ranges40, QCOM_IPA_V55_SID_AP, 36u, 0x1000000000ull, MwArena, 0x10000u, QCOM_IPA_V55_SMEM_SIZE) != 0);
    CHECK(qcom_ipa_v55_ap_ranges(ranges40, QCOM_IPA_V55_SID_AP, 40u, 0x1000000000ull, MwArena, 0x10000u, QCOM_IPA_V55_SMEM_SIZE) == 0);

    /* Build real 4 KiB SMMU stage-1 page tables for both 36-bit fuxi high-DRAM PA and 40-bit PA */
    const size_t pt_pages = 16u;
    uint64_t *pt_mem = (uint64_t *)calloc(pt_pages * 512u, sizeof(uint64_t));
    CHECK(pt_mem != NULL);
    ArmSmmu4KConfig cfg = { 32u, 36u, fuxi_pa + MwArena, (size_t)(MwArena / 4096u) + 32u };
    ArmSmmu4KResult res;
    memset(&res, 0, sizeof(res));
    CHECK(ArmSmmu4KBuild(&cfg, ranges, 3u, pt_mem, pt_pages, &res) == ArmSmmu4KSuccess);
    CHECK(res.table_pages > 0u && res.table_pages <= pt_pages && res.leaf_pages == (MwArena + 0x2000u + QCOM_IPA_V55_SMEM_SIZE) / 4096u);

    ArmSmmu4KConfig cfg40 = { 32u, 40u, 0x1000000000ull + MwArena, (size_t)(MwArena / 4096u) + 32u };
    CHECK(ArmSmmu4KBuild(&cfg40, ranges40, 3u, pt_mem, pt_pages, &res) == ArmSmmu4KSuccess);
    CHECK(res.table_pages > 0u && res.table_pages <= pt_pages);

    /* Test APPS SMMU dynamic context bank picker + lock serialization + uC 0x4a2 rejection */
    struct FakeSmmu *fs = (struct FakeSmmu *)calloc(1, sizeof(*fs));
    CHECK(fs != NULL);
    fs->regs[0x00 / 4u] = (1u << 10);                        /* SCR0: USFCFG=1, CLIENTPD=0 */
    fs->regs[0x20 / 4u] = (1u << 30) | (1u << 27) | 16u;     /* IDR0: S1TS, SMS, 16 SMRs */
    fs->regs[0x24 / 4u] = (3u << 28) | 8u;                   /* IDR1: 16 pages, 8 CBs */
    fs->regs[0x28 / 4u] = (1u << 12) | (2u << 4) | 2u;       /* IDR2: PTFSv8_4KB, OAS=40b, IAS=40b */
    CHECK(qcom_apps_smmu_oas_bits(fs->regs[0x28 / 4u]) == 40u);

    struct qcom_apps_smmu_io io = { fs, fake_smmu_rd, fake_smmu_wr, fake_smmu_lock, fake_smmu_unlock };
    struct qcom_apps_smmu_domain dom;
    const uint16_t bad_uc = QCOM_IPA_V55_SID_UC;
    CHECK(qcom_apps_smmu_pick(&io, &bad_uc, NULL, 1u, &dom) < 0);

    /* Read-only SID 0x4a2 scan: absent initially, then detects masked SMR match without modifying regs. */
    struct qcom_apps_smmu_sid_info uc_info;
    CHECK(qcom_apps_smmu_find_sid(&io, QCOM_IPA_V55_SID_UC, &uc_info) == 0);
    CHECK(uc_info.slot == -1 && uc_info.matches == 0u && fs->lock_count == 1u && fs->unlock_count == 1u);
    fs->regs[(0x800u + 5u * 4u) / 4u] = (1u << 31) | (0x0002u << 16) | QCOM_IPA_V55_SID_AP;
    fs->regs[(0xc00u + 5u * 4u) / 4u] = (1u << 16) | 3u;
    CHECK(qcom_apps_smmu_find_sid(&io, QCOM_IPA_V55_SID_UC, &uc_info) == 0);
    CHECK(uc_info.slot == 5 && uc_info.matches == 1u &&
          uc_info.smr == ((1u << 31) | (0x0002u << 16) | QCOM_IPA_V55_SID_AP) &&
          uc_info.s2cr == ((1u << 16) | 3u) &&
          fs->lock_count == 2u && fs->unlock_count == 2u);
    fs->regs[(0x800u + 5u * 4u) / 4u] = 0u;
    fs->regs[(0xc00u + 5u * 4u) / 4u] = 0u;
    fs->lock_count = 0u;
    fs->unlock_count = 0u;

    const uint16_t good_ap = QCOM_IPA_V55_SID_AP;
    CHECK(qcom_apps_smmu_pick(&io, &good_ap, NULL, 1u, &dom) == 0);
    CHECK(dom.bank == 1u && dom.asid == 1u && fs->lock_count == 1u && fs->unlock_count == 1u);

    /* Verify ArmSmmu4KProgramDisabledContext programs CB (TCR2 at +0x10, TCR at +0x30, FSR clear) & Observe succeeds */
    ArmSmmu4KContextConfig ctx_cfg;
    memset(&ctx_cfg, 0, sizeof(ctx_cfg));
    ctx_cfg.lower = &cfg40;
    ctx_cfg.lower_tables = &res;
    ctx_cfg.id0 = dom.id0;
    ctx_cfg.id2 = dom.id2;
    ctx_cfg.asid = dom.asid;
    const ArmSmmu4KIo prog_io = {
        fs, sizeof(fs->regs),
        fake_smmu4k_rd32, fake_smmu4k_rd64, fake_smmu4k_wr32, fake_smmu4k_wr64, fake_smmu4k_barrier
    };
    ArmSmmu4KProgramResult prog_res;
    memset(&prog_res, 0, sizeof(prog_res));
    CHECK(ArmSmmu4KProgramDisabledContext(&prog_io, dom.bank, &ctx_cfg, 100u, &prog_res) == ArmSmmu4KSuccess);
    CHECK(prog_res.phase == 5u && prog_res.enabled == 1u && prog_res.tlb_synchronized == 1u);
    CHECK(ArmSmmu4KObserveOwnedContext(&prog_io, dom.bank, &ctx_cfg, &prog_res) == ArmSmmu4KSuccess);

    CHECK(qcom_apps_smmu_route(&io, &dom) == 0 && dom.routed);
    CHECK(fs->lock_count == 2u && fs->unlock_count == 2u);
    CHECK(fs->regs[0x800 / 4u] == ((1u << 31) | QCOM_IPA_V55_SID_AP));
    qcom_apps_smmu_unroute(&io, &dom);
    CHECK(!dom.routed && fs->lock_count == 3u && fs->unlock_count == 3u);

    free(fs);
    free(pt_mem);
    if (!failures) printf("PASS APPS SMMU 4K (SID 0x4a0, uC 0x4a2 guard, 36/40-bit PA, lock)\n");
}

/* ------------------------------------------------------------------ 5. QMAPv5 mux split */
static void test_qmap_mux_split(void)
{
    uint8_t ip4[20];
    memset(ip4, 0, sizeof(ip4));
    ip4[0] = 0x45; ip4[3] = 20;
    CHECK(qm_ip_packet_family(ip4, sizeof(ip4)) == 4u);

    uint8_t ip6[48];
    memset(ip6, 0, sizeof(ip6));
    ip6[0] = 0x60; ip6[5] = 8;
    CHECK(qm_ip_packet_family(ip6, sizeof(ip6)) == 6u);

    /* Ordinary TX accepts mux 1..4 only (rejects mux 0, 5, 6) */
    uint8_t qmap[128];
    CHECK(qm_qmap_encode(0, ip4, sizeof(ip4), qmap, sizeof(qmap)) == 0u);
    CHECK(qm_qmap_encode(5, ip6, sizeof(ip6), qmap, sizeof(qmap)) == 0u);
    CHECK(qm_qmap_encode(6, ip6, sizeof(ip6), qmap, sizeof(qmap)) == 0u);
    const size_t enc = qm_qmap_encode(1, ip4, sizeof(ip4), qmap, sizeof(qmap));
    CHECK(enc == 24u);

    /* Aggregated RX with mux 1 (pdp_ip0) + mux 5 (IMS SIM 1) + mux 6 (IMS SIM 2) */
    uint8_t agg[256];
    size_t pos = 0;
    memcpy(agg + pos, qmap, enc); pos += enc;
    pos += cim_egress(agg + pos, (uint32_t)(sizeof(agg) - pos), ip6, sizeof(ip6), 5u, 0u);
    pos += cim_egress(agg + pos, (uint32_t)(sizeof(agg) - pos), ip6, sizeof(ip6), 6u, 0u);

    size_t off = 0;
    struct QmQmapFrame f;
    CHECK(qm_qmap_next(agg, pos, &off, &f) == 0 && f.mux == 1u && f.family == 4u && f.bytes == 20u);
    CHECK(qm_qmap_next(agg, pos, &off, &f) == 0 && f.mux == 5u && f.family == 6u && f.bytes == 48u);
    CHECK(qm_qmap_next(agg, pos, &off, &f) == 0 && f.mux == 6u && f.family == 6u && f.bytes == 48u);
    CHECK(qm_qmap_next(agg, pos, &off, &f) == QmQmapDone);

    if (!failures) printf("PASS QMAPv5 Framing & Mux Split (1..4 PDP vs 5..6 IMS)\n");
}

/* ------------------------------------------------------------------ 6. SM8550 Transport */
struct FakeRmtfsCtx { uint8_t disk[4096]; uint8_t shared[4096]; };
static int fake_rmtfs_open(void *c, const char *p, uint32_t *fid, uint32_t *sec) {
    (void)c;
    if (strcmp(p, "/boot/modem_fs1") != 0) return -1;
    *fid = 1u; *sec = 8u; return 0;
}
static int fake_rmtfs_read(void *c, uint32_t fid, uint32_t sec, uint32_t cnt, uint64_t pa, void *va) {
    struct FakeRmtfsCtx *r = (struct FakeRmtfsCtx *)c;
    (void)pa;
    if (fid != 1u || sec + cnt > 8u || !va) return -1;
    memcpy(va, r->disk + sec * 512u, cnt * 512u);
    return 0;
}

static void test_sm8550_transport(void)
{
    /* PAS order: 0x26 DTB -> 4 MPSS -> 0x0f IPA */
    CHECK(fuxi_modem_pas_id(FuxiModemPasImageDtb) == 0x26u);
    CHECK(fuxi_modem_pas_id(FuxiModemPasImageModem) == 4u);
    CHECK(fuxi_modem_pas_id(FuxiModemPasImageIpa) == 0x0fu);
    CHECK(QCOM_SDX70_IPCRTR_INTENT_SIZE == 17408u && QCOM_SDX70_IPCRTR_INTENT_COUNT == 10u);
    CHECK(QCOM_SDX70_TX_QUEUE_SLOTS == 64u && QRTR_MAX_PACKET == 17408u);

    /* Low-meta 0x81480000 non-overlap with all SM8550 reserved regions */
    for (unsigned i = 0; i < FUXI_MODEM_LOW_META_FORBIDDEN_COUNT; ++i) {
        struct FuxiModemLowMetaRange r = fuxi_modem_low_meta_forbidden(i);
        CHECK(!fuxi_modem_low_meta_overlaps(FUXI_MODEM_LOW_META_BASE, FUXI_MODEM_LOW_META_SPAN, r.base, r.size));
    }

    /* MP_ASSIGN 2-owner HLOS + MSS_MSA for RMTFS 0x9c900000 */
    uint8_t blk[256];
    memset(blk, 0, sizeof(blk));
    const uint32_t src[1] = { FUXI_MODEM_VMID_HLOS };
    const uint32_t dst[2] = { FUXI_MODEM_VMID_HLOS, FUXI_MODEM_VMID_MSS_MSA };
    const uint32_t prm[2] = { FUXI_MODEM_PERM_RW, FUXI_MODEM_PERM_RW };
    fuxi_modem_assign_write_block_many(blk, QCOM_RMTFS_DEFAULT_PHYS, QCOM_RMTFS_DEFAULT_SIZE, src, 1u, dst, prm, 2u);
    CHECK(blk[0] == FUXI_MODEM_VMID_HLOS);
    CHECK(blk[fuxi_modem_assign_perm_offset(1u, 2u) + 24u] == FUXI_MODEM_VMID_MSS_MSA);

    /* ServReg Locator GET_DOMAIN_LIST for gps/gps_service */
    uint8_t sr_req[32] = { 0, 1, 0, 0x21, 0, 16, 0, 1, 13, 0 };
    memcpy(sr_req + 10, "gps/gps_service", 15);
    sr_req[5] = 18; sr_req[8] = 15;
    uint8_t sr_rsp[256];
    uint32_t sr_len = 0, sr_found = 0;
    CHECK(qcom_servreg_serve(sr_req, 25u, sr_rsp, sizeof(sr_rsp), &sr_len, &sr_found) == 1);
    CHECK(sr_found == 1u && sr_len > 20u);

    /* RMTFS OPEN + ALLOC_BUFF */
    struct FakeRmtfsCtx rctx;
    memset(&rctx, 0, sizeof(rctx));
    rctx.disk[0] = 0x5au;
    struct qcom_sdx70_rmtfs_ops rops;
    memset(&rops, 0, sizeof(rops));
    rops.context = &rctx;
    rops.shared_phys = QCOM_RMTFS_DEFAULT_PHYS;
    rops.shared_size = sizeof(rctx.shared);
    rops.shared_virt = rctx.shared;
    rops.open_file = fake_rmtfs_open;
    rops.read_sectors = fake_rmtfs_read;
    struct qcom_rmtfs_state rst;
    qcom_rmtfs_init(&rst, &rops);
    uint8_t ropen[32] = { 0, 1, 0, 1, 0, 18, 0, 1, 15, 0 };
    memcpy(ropen + 10, "/boot/modem_fs1", 15);
    uint8_t rrsp[128];
    CHECK(qcom_rmtfs_serve(&rst, ropen, 25u, rrsp, sizeof(rrsp)) > 14u && rst.opens == 1u);

    /* TFTP path sanitization & traversal rejection */
    char rel[64];
    int rw = 0;
    CHECK(qcom_tftp_sanitize_path("/readonly/image/modem_pr/mcfg.mbn", rel, sizeof(rel), &rw) == 1);
    CHECK(rw == 0 && strcmp(rel, "image/modem_pr/mcfg.mbn") == 0);
    CHECK(qcom_tftp_sanitize_path("/readwrite/nv/item", rel, sizeof(rel), &rw) == 1 && rw == 1);
    CHECK(qcom_tftp_sanitize_path("/readonly/../etc/passwd", rel, sizeof(rel), &rw) == 0);
    CHECK(qcom_tftp_sanitize_path("/other/file", rel, sizeof(rel), &rw) == 0);

    if (!failures) printf("PASS SM8550 Transport (PAS, MP_ASSIGN, LowMeta, ServReg, RMTFS, TFTP)\n");
}

/* ------------------------------------------------------------------ 7. NAS PLMN & AP-IMS */
static void test_nas_plmn_and_ims_pref(void)
{
    uint8_t ind[128] = { 4, 0, 0, 0x4e, 0, 0, 0 };
    uint32_t w = 7;
    const uint8_t srv_ok[3] = { 2, 2, 0 };
    w += cbd_tlv(ind + w, sizeof ind - w, 0x4c, srv_ok, 3);
    uint8_t nr[26] = { 0 };
    nr[19] = 1; memcpy(nr + 20, "310410", 6);
    w += cbd_tlv(ind + w, sizeof ind - w, 0x4d, nr, sizeof nr);
    cbd_wr16(ind + 5, w - 7);

    uint16_t mcc = 0, mnc = 0; uint8_t pcs = 0;
    CHECK(xigua_nas_extract_plmn(ind, w, &mcc, &mnc, &pcs));
    CHECK(mcc == 310u && mnc == 410u && pcs == 1u);

    const uint8_t ip6[16] = { 0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 };
    uint8_t dad[32];
    CHECK(xigua_wds_build_dad_complete_ind(ip6, 64, dad, sizeof dad) == 27u);

    /* NAS 0x00a1 IMS call state parser */
    uint8_t cs[32] = { 0, 1, 0, 0xa1, 0x00, 0, 0 };
    uint32_t cw = 7;
    const uint8_t cstatus[4] = { 1, 0, 0, 0 };
    const uint8_t ctype[8] = { 1, 0, 0, 0, 0, 0, 0, 0 };
    cw += cbd_tlv(cs + cw, sizeof cs - cw, 0x01, cstatus, 4);
    cw += cbd_tlv(cs + cw, sizeof cs - cw, 0x10, ctype, 8);
    cbd_wr16(cs + 5, cw - 7);
    uint32_t out_st = 0; uint64_t out_ty = 0;
    CHECK(xigua_nas_call_state_parse(cs, cw, &out_st, &out_ty) && out_st == 1u && out_ty == 1ull);

    if (!failures) printf("PASS NAS PLMN (0x0044->0x0040), AP-IMS, DAD, NAS 0x00a1\n");
}

/* ------------------------------------------------------------------ 7b. No-SIM (CARD_STATE_ABSENT) & Cellular Settings */
static void test_no_sim_absent_and_cellular_settings(void)
{
    /* 1. Multi-service bootstage reaches stage 3 cleanly with 0 SIMs under ONLINE (0), LPM (1), or OFFLINE (3) */
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 1000u, 11000u, 1u, 0u) == 3u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 1000u, 11000u, 1u, 1u) == 3u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 1000u, 11000u, 1u, 3u) == 3u);
    /* Resetting/shutdown/LPM-persistent modes stay 0 until woken */
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 1000u, 11000u, 1u, 4u) == 0u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 1000u, 11000u, 1u, 5u) == 0u);

    /* 2. UIM GET_SLOT_STATUS (0x47) with 2 physically ABSENT removable slots (no eUICC) */
    uint8_t uim47[64];
    memset(uim47, 0, sizeof(uim47));
    uim47[0] = CBQ_QMI_RESPONSE; cbd_wr16(uim47 + 1, 1u); cbd_wr16(uim47 + 3, CBE_UIM_GET_SLOT_STATUS);
    uint32_t w = 7u;
    const uint8_t ok_res[4] = { 0, 0, 0, 0 };
    w += cbd_tlv(uim47 + w, sizeof(uim47) - w, 0x02u, ok_res, 4u);
    uint8_t slot_tlv[1 + 2 * 10];
    memset(slot_tlv, 0, sizeof(slot_tlv));
    slot_tlv[0] = 2u; /* 2 physical slots */
    /* Slot 0: card_state=1 (ABSENT), slot_state=1 (ACTIVE), logical=1, iccid_len=0 */
    cbd_wr32(slot_tlv + 1u + 0u, 1u); cbd_wr32(slot_tlv + 1u + 4u, 1u); slot_tlv[1u + 8u] = 1u; slot_tlv[1u + 9u] = 0u;
    /* Slot 1: card_state=1 (ABSENT), slot_state=1 (ACTIVE), logical=2, iccid_len=0 */
    cbd_wr32(slot_tlv + 11u + 0u, 1u); cbd_wr32(slot_tlv + 11u + 4u, 1u); slot_tlv[11u + 8u] = 2u; slot_tlv[11u + 9u] = 0u;
    w += cbd_tlv(uim47 + w, sizeof(uim47) - w, 0x10u, slot_tlv, sizeof(slot_tlv));
    cbd_wr16(uim47 + 5, w - 7u);

    struct cbe_slots esim_slots;
    CHECK(cbe_parse_slots(&esim_slots, uim47, w) == 1);
    CHECK(esim_slots.known == 1u && esim_slots.count == 2u && esim_slots.euicc == 0u &&
          esim_slots.present[0] == 0u && esim_slots.present[1] == 0u);

    /* 3. UIM GET_CARD_STATUS (0x2f) with 2 ABSENT logical cards (CARD_STATE_ABSENT=0) */
    uint8_t uim2f[96];
    memset(uim2f, 0, sizeof(uim2f));
    uim2f[0] = CBQ_QMI_RESPONSE; cbd_wr16(uim2f + 1, 2u); cbd_wr16(uim2f + 3, CBE_UIM_GET_CARD_STATUS);
    uint32_t w2f = 7u;
    w2f += cbd_tlv(uim2f + w2f, sizeof(uim2f) - w2f, 0x02u, ok_res, 4u);
    uint8_t card_tlv[9 + 2 * 6];
    memset(card_tlv, 0, sizeof(card_tlv));
    /* 4 provisioning indices = 0xffff (unprovisioned) */
    for (unsigned i = 0; i < 8u; ++i) card_tlv[i] = 0xffu;
    card_tlv[8] = 2u; /* 2 cards */
    /* Card 0: card_state=0 (ABSENT), upin_state=0, upin_retries=0, upuk_retries=0, error=0, num_apps=0 */
    /* Card 1: card_state=0 (ABSENT), ... */
    w2f += cbd_tlv(uim2f + w2f, sizeof(uim2f) - w2f, 0x10u, card_tlv, sizeof(card_tlv));
    cbd_wr16(uim2f + 5, w2f - 7u);

    uint32_t uim_vals[5] = { 0 };
    CHECK(marble_radio_decode(1u, 2u, uim2f, w2f, uim_vals) == 0);
    CHECK(uim_vals[0] == 2u && uim_vals[1] == 0u && uim_vals[3] == 0u && uim_vals[4] == 0xffffu);

    QmStatus uim_st;
    MarbleUsimView usim_view;
    memset(&uim_st, 0, sizeof(uim_st));
    memset(&usim_view, 0, sizeof(usim_view));
    CHECK(marble_uim_view(uim2f, w2f, &uim_st, &usim_view) == 1);
    CHECK(uim_st.cards == 2u && uim_st.card_state[0] == 0u && uim_st.card_state[1] == 0u);
    CHECK(usim_view.count[0] == 0u && usim_view.count[1] == 0u);
    /* Bounded 2-poll 0-SIM readiness: never permanently waits for a SIM card */
    CHECK(xigua_modem_uim_any_ready(&uim_st, 1u) == 0);
    CHECK(xigua_modem_uim_any_ready(&uim_st, 2u) == 1);
    CHECK(xigua_modem_uim_secondary_ready(&uim_st) == 0);

    /* Never force radio ONLINE autonomously when no SIM is inserted */
    volatile int32_t dms_off[8] = { 1, 1, 0, 3, -1, -1, 0, 0 };
    volatile int32_t uim_abs[8] = { 1, 1, 0, 2, 0, 0, 0, 0xffff };
    CHECK(marble_radio_can_online(dms_off, uim_abs) == 0);

    /* cbe_card_status_fix appends TLV 0x21={0,0} (no eUICC) while preserving CARD_STATE_ABSENT */
    struct cbe esim;
    uint8_t esim_in[512], esim_resp[512];
    cbe_init(&esim, esim_in, sizeof(esim_in), esim_resp, sizeof(esim_resp));
    esim.slots = esim_slots;
    uint8_t uim2f_fixed[128];
    const uint32_t fixed_len = cbe_card_status_fix(&esim, CBE_SVC_UIM, uim2f, w2f, uim2f_fixed, sizeof(uim2f_fixed));
    CHECK(fixed_len == w2f + 5u);
    uint32_t cap_len = 0;
    const uint8_t *caps_tlv = cbd_find(uim2f_fixed, fixed_len, CBE_UIM_CAPABILITY_TLV, &cap_len);
    CHECK(caps_tlv && cap_len == 2u && caps_tlv[0] == CBE_CAP_NONE && caps_tlv[1] == CBE_CAP_NONE);

    /* 4. BSP Activation (0xb00c) with 0 SIMs: activated (0x01=0), DSDS allowed, NO ICCID/0x4f/0x50/0x51 -> No Service/No SIM */
    uint8_t act_tlvs[CBD_ACTIVATION_DUAL_TLVS];
    const uint32_t act_len = cbd_activation_state_dual(act_tlvs, sizeof(act_tlvs), 0, NULL, NULL, 0, NULL, NULL, 0, 0);
    CHECK(act_len > 0u);
    uint8_t act_sdu[CBD_ACTIVATION_DUAL_TLVS + 16];
    act_sdu[0] = CBQ_QMI_INDICATION; cbd_wr16(act_sdu + 1, 0u);
    cbd_wr16(act_sdu + 3, CBD_BSP_ACTIVATION_REGISTER); cbd_wr16(act_sdu + 5, act_len);
    memcpy(act_sdu + 7, act_tlvs, act_len);
    uint32_t flen = 0;
    const uint8_t *f01 = cbd_find(act_sdu, 7u + act_len, 0x01u, &flen);
    CHECK(f01 && flen == 1u && f01[0] == CBD_ACTIVATED);
    CHECK(!cbd_find(act_sdu, 7u + act_len, 0x4fu, &flen));
    CHECK(!cbd_find(act_sdu, 7u + act_len, 0x50u, &flen));
    CHECK(!cbd_find(act_sdu, 7u + act_len, 0x51u, &flen));
    CHECK(!cbd_find(act_sdu, 7u + act_len, 0x42u, &flen));
    CHECK(!cbd_find(act_sdu, 7u + act_len, 0x46u, &flen));
    const uint8_t *f56 = cbd_find(act_sdu, 7u + act_len, 0x56u, &flen);
    const uint8_t *f57 = cbd_find(act_sdu, 7u + act_len, 0x57u, &flen);
    CHECK(f56 && f56[0] == CBD_ACCEPTED && f57 && f57[0] == CBD_ACCEPTED);

    /* BSP 0xb001 Chip Info returns Mav23 chip ID & serial immediately */
    uint8_t chip_tlvs[16];
    CHECK(cbd_bsp_chip_info(CBS_CHIP_ID, CBS_SERIAL, chip_tlvs, sizeof(chip_tlvs)) == 11u);

    /* 5. VINYL (eSIM) queries on No-SIM / No-eUICC return immediate clean responses (zero hang!) */
    uint8_t vout[256];
    /* VINYL 0x1000 GET_CSN -> immediate 0x0204 NOCAPABLE_UICC so VinylQMICommandDriver enters Ready */
    uint8_t v_csn[16] = { 0, 1, 0, 0x00, 0x10, 9, 0, 0x02, 6, 0, CBE_VINYL_GET_CSN, 0, 0, 0, 0, 1 };
    const uint32_t v_csn_len = cbe_host(&esim, 0u, 1u, v_csn, sizeof(v_csn), vout, sizeof(vout), 1000u);
    CHECK(v_csn_len > CBQ_HDR + 7u && cbd_error(vout + CBQ_HDR, v_csn_len - CBQ_HDR) == CBE_ERR_VINYL_NOCAPABLE_UICC);

    /* VINYL 0x1005 TAPE_CAPS -> immediate success response */
    uint8_t v_caps[15] = { 0, 2, 0, 0x05, 0x10, 8, 0, 0x01, 5, 0, 1, 0, 0, 0, 0 };
    const uint32_t v_caps_len = cbe_host(&esim, 0u, 1u, v_caps, sizeof(v_caps), vout, sizeof(vout), 1000u);
    CHECK(v_caps_len > CBQ_HDR + 7u && cbd_error(vout + CBQ_HDR, v_caps_len - CBQ_HDR) == 0u);

    /* VINYL 0x1004 TAPE_EID without eUICC -> deferred job fails on next tick with CBE_R_NO_EUICC -> immediate error reply */
    uint8_t v_eid[15] = { 0, 3, 0, 0x04, 0x10, 8, 0, 0x01, 5, 0, 2, 0, 0, 0, 1 };
    CHECK(cbe_host(&esim, 0u, 1u, v_eid, sizeof(v_eid), vout, sizeof(vout), 1000u) == CBE_DEFERRED);
    cbe_tick(&esim, 1001u);
    uint8_t out_ch = 99u;
    const uint32_t v_eid_len = cbe_output(&esim, &out_ch, vout, sizeof(vout));
    CHECK(v_eid_len > CBQ_HDR + 7u && out_ch == 0u &&
          cbd_error(vout + CBQ_HDR, v_eid_len - CBQ_HDR) == CBE_ERR_INTERNAL);

    /* 6. AppleBaseband board control selectors (cbc_call) return immediately without blocking */
    struct cbc_state ctl;
    cbc_init(&ctl);
    uint64_t in_args[2] = { 1ull, 0ull }, out_args[2] = { 0 };
    uint32_t nout = 1u;
    CHECK(cbc_call(&ctl, CBC_GET_RESET, NULL, 0u, out_args, &nout) == CBC_OK && nout == 1u && out_args[0] == 0ull);
    nout = 1u;
    CHECK(cbc_call(&ctl, CBC_GET_PMU_EXTON, NULL, 0u, out_args, &nout) == CBC_OK && out_args[0] == 1ull);
    nout = 0u;
    in_args[0] = 3ull;
    CHECK(cbc_call(&ctl, CBC_SET_BASEBAND_STATE, in_args, 1u, out_args, &nout) == CBC_OK);
    nout = 1u;
    CHECK(cbc_call(&ctl, CBC_GET_BASEBAND_STATE, NULL, 0u, out_args, &nout) == CBC_OK && out_args[0] == 3ull);
    nout = 1u;
    CHECK(cbc_call(&ctl, CBC_SPMI_RAW_READ, NULL, 0u, out_args, &nout) == CBC_UNSUPPORTED);

    /* 7. QMUX bridge routes all Settings -> Cellular queries cleanly (DMS, UIM, NAS, WDS, BSP, VINYL, MFSE, unknown) */
    struct cbq_bridge br;
    cbq_init(&br);
    const uint32_t modem_svcs[] = { 1u, 2u, 3u, 5u, 9u, 11u, 0x1au, 0x24u, 0x2au, 0x2fu };
    for (unsigned i = 0; i < sizeof(modem_svcs) / sizeof(modem_svcs[0]); ++i)
        CHECK(cbq_server_new(&br, modem_svcs[i], 1u, 7u, 100u + i) == 1);

    uint8_t qout[512];
    const uint8_t cid_svcs[] = { 2u, 11u, 3u, 1u, 0xe2u, 0xe5u, 0x2cu };
    uint8_t cids[sizeof(cid_svcs)];
    for (unsigned i = 0; i < sizeof(cid_svcs); ++i) {
        uint8_t get_cid[CBQ_HDR + CBQ_CTL_HDR + 4] = {
            CBQ_IF_TYPE, 0, 0, 0, 0, 0,
            0, (uint8_t)(i + 1u), 0x22, 0x00, 4, 0,
            0x01, 1, 0, cid_svcs[i]
        };
        cbq_wr16(get_cid + 1, sizeof(get_cid) - 1u);
        const struct cbq_result r = cbq_from_host(&br, 0u, get_cid, sizeof(get_cid), qout, sizeof(qout));
        CHECK(r.kind == CBQ_TO_HOST && r.service == cid_svcs[i] && r.cid >= 1u);
        cids[i] = r.cid;
    }
    /* Absent service 0x77 rejected immediately with CBQ_ERR_INVALID_SERVICE_TYPE (31) */
    uint8_t bad_cid[CBQ_HDR + CBQ_CTL_HDR + 4] = {
        CBQ_IF_TYPE, 0, 0, 0, 0, 0,
        0, 99u, 0x22, 0x00, 4, 0,
        0x01, 1, 0, 0x77u
    };
    cbq_wr16(bad_cid + 1, sizeof(bad_cid) - 1u);
    const struct cbq_result rbad = cbq_from_host(&br, 0u, bad_cid, sizeof(bad_cid), qout, sizeof(qout));
    CHECK(rbad.kind == CBQ_TO_HOST && rbad.len >= CBQ_HDR + CBQ_CTL_HDR + 7u);
    CHECK(cbq_rd16(qout + CBQ_HDR + CBQ_CTL_HDR + 5u) == CBQ_ERR_INVALID_SERVICE_TYPE);

    /* DMS GET_DEVICE_IDS (0x25) -> routes cleanly to modem (CBQ_TO_MODEM) */
    uint8_t dms_ids[CBQ_HDR + CBQ_SDU_HDR] = {
        CBQ_IF_TYPE, 0, 0, 0, 2u, cids[0],
        0, 1, 0, 0x25, 0x00, 0, 0
    };
    cbq_wr16(dms_ids + 1, sizeof(dms_ids) - 1u);
    const struct cbq_result rdms = cbq_from_host(&br, 0u, dms_ids, sizeof(dms_ids), qout, sizeof(qout));
    CHECK(rdms.kind == CBQ_TO_MODEM && rdms.service == 2u && rdms.node == 7u && rdms.port == 101u);

    /* Private BSP / VINYL / MFSE -> CBQ_PRIVATE (never dropped!) */
    uint8_t bsp_req[CBQ_HDR + CBQ_SDU_HDR] = {
        CBQ_IF_TYPE, 0, 0, 0, 0xe2u, cids[4],
        0, 2, 0, 0x01, 0xb0, 0, 0
    };
    cbq_wr16(bsp_req + 1, sizeof(bsp_req) - 1u);
    const struct cbq_result rbsp = cbq_from_host(&br, 0u, bsp_req, sizeof(bsp_req), qout, sizeof(qout));
    CHECK(rbsp.kind == CBQ_PRIVATE && rbsp.service == 0xe2u);
    CHECK(br.dropped == 0u);

    /* Vendor reporting (NAS 0x555b) recognized for immediate local OK */
    const uint8_t nas_555b[7] = { 0, 5, 0, 0x5b, 0x55, 0, 0 };
    CHECK(cbd_vendor_reporting(CBD_SVC_NAS, nas_555b, sizeof(nas_555b)) == 1);

    /* 8. QRTR server table handles 80+ SDX70 MPSS services without dropping late QMI services */
    struct qrtr_state q80;
    qrtr_init(&q80, QRTR_LOCAL_NODE, NULL, NULL, NULL);
    uint8_t pkt[QRTR_HDR_LEN + QRTR_CTRL_LEN];
    for (uint32_t s = 1u; s <= 80u; ++s) {
        build_qrtr_ctrl_pkt(pkt, QRTR_TYPE_NEW_SERVER, s + 0x1000u, 1u, 7u, 200u + s);
        qrtr_receive(&q80, pkt, sizeof(pkt));
    }
    CHECK(q80.servers == 80u && q80.dropped == 0u);
    CHECK(qrtr_lookup(&q80, 0x1050u) == 280u);

#ifdef __cplusplus
    /* 9. C++17 MarbleSimSlots: 0-SIM (CARD_STATE_ABSENT) physical + logical decoding */
    MarbleSockets empty_socks = {};
    CHECK(msResponse(uim47, w, 1u, empty_socks) == 0);
    CHECK(empty_socks.count == 2u && empty_socks.slot[0].presence == 1u && empty_socks.slot[1].presence == 1u);
    const MarbleSimCards empty_cards = msCards(uim_st);
    CHECK(empty_cards.count == 2u && empty_cards.readyMask == 0u);
    CHECK(empty_cards.line[0].state == MsEmpty && empty_cards.line[1].state == MsEmpty);
    CHECK(msSocket(empty_socks, empty_cards, 0u).state == MsEmpty);
    CHECK(msSocket(empty_socks, empty_cards, 1u).state == MsEmpty);
    CHECK(msRoute(empty_socks, empty_cards, 0u) == 0u && msRoute(empty_socks, empty_cards, 1u) == 0u);
    volatile int32_t uim_empty_diag[11] = { 2, 0, 1, 0, 0, 0, -1, -1, 0, -1, -1 };
    CHECK(!msSecondaryOnly(empty_socks, empty_cards, uim_empty_diag, true));
#endif

    if (!failures) printf("PASS No-SIM (CARD_STATE_ABSENT -> No Service) & Cellular Settings Non-Blocking QMI\n");
}

#ifdef __cplusplus
/* ------------------------------------------------------------------ 8. C++ IMS VerifyStop, DSDS, Voice Lease */
static void test_ims_verify_stop_and_dsds_and_voice(void)
{
    /* A. IMS STOP NO_EFFECT (error 26) -> QmWdsSessionVerifyStop -> disconnected release */
    QmWdsSession s = {};
    QmWdsConfig cfg = {};
    cfg.subscription = 1; cfg.endpoint_type = 4; cfg.interface_number = 1;
    cfg.mux_id = 5; cfg.ip_family = 6; cfg.technology_preference = 1;
    cfg.call_type_present = 1; cfg.call_type = 1; cfg.profile_index = 2;
    CHECK(qm_wds_session_begin(&s, &cfg, 10ull, 0x4311u, 3u, 0x100u, 1u, 100u) == 0);
    CHECK(qm_wds_session_require_connected(&s) == 0);

    /* Fast-forward into Active state with handle */
    s.phase = QmWdsSessionActive; s.handle = 0x12345678u; s.ready = true; s.started = true;
    s.bound = 1u; s.connection = 2u; s.pending = false;
    CHECK(qm_wds_session_stop(&s, 10ull, 1u, 200u) == 0 && s.phase == QmWdsSessionStop);
    uint8_t req[64];
    CHECK(qm_wds_session_next(&s, 10ull, 1u, 200u, req, sizeof(req)) > 7u);
    qm_wds_session_sent(&s, 10ull, 1u, 0, 200u);

    /* Modem replies STOP with QMI_ERR_NO_EFFECT (26) -> must enter QmWdsSessionVerifyStop! */
    uint8_t no_eff[14] = { 2, (uint8_t)s.transaction, (uint8_t)(s.transaction >> 8),
                           0x21, 0, 7, 0, 2, 4, 0, 1, 0, 26, 0 };
    CHECK(qm_wds_session_receive(&s, 10ull, 1u, 0x4311u, 3u, 0x100u, no_eff, sizeof(no_eff), 250u) == 0);
    CHECK(s.phase == QmWdsSessionVerifyStop && s.handle == 0x12345678u && !s.uncertain && !s.stopped);

    /* Issue VerifyStop readback via mwds_verify_stop() */
    bool sent_status = false;
    CHECK(mwds_verify_stop(s, 10ull, true, 260u, [&](const uint8_t *p, unsigned n) -> int {
        sent_status = (n == 7u && cbd_rd16(p + 3) == QmWdsStatus);
        return 0;
    }));
    CHECK(sent_status && s.pending && s.message == QmWdsStatus);

    /* Modem confirms packet status = 1 (disconnected) -> handle cleanly retired */
    uint8_t disc[18] = { 2, (uint8_t)s.transaction, (uint8_t)(s.transaction >> 8),
                         0x22, 0, 11, 0, 2, 4, 0, 0, 0, 0, 0, 1, 1, 0, 1 };
    CHECK(qm_wds_session_receive(&s, 10ull, 1u, 0x4311u, 3u, 0x100u, disc, sizeof(disc), 300u) == 0);
    CHECK(s.phase == QmWdsSessionClosed && s.stopped && s.handle == 0u && !s.uncertain);

    /* Also test SIM 2 IMS config on mux 6 */
    QmWdsSession s2 = {};
    cfg.subscription = 2; cfg.mux_id = 6;
    CHECK(qm_wds_session_begin(&s2, &cfg, 10ull, 0x4312u, 3u, 0x100u, 1u, 100u) == 0);

    /* B. DSDS SIM slots (0x2f + 0x47), secondary-only SIM bringup */
    QmStatus u = {};
    u.cards = 2;
    u.provisioning_index[0] = 0xffffu;
    u.provisioning_index[2] = 0x0100u; /* slot 1, app 0 -> GW sub 2 */
    u.card_state[0] = 0; /* empty */
    u.card_state[1] = 1; u.application_count[1] = 1;
    u.application_type[1][0] = 2; u.application_state[1][0] = 7; /* USIM READY */
    const MarbleSimCards cards = msCards(u);
    CHECK(cards.readyMask == 2u);
    MarbleSockets socks = {};
    socks.count = 2;
    socks.slot[0] = { 1, 0, 0 }; /* physically absent */
    socks.slot[1] = { 2, 1, 2 }; /* present, active, logical 2 */
    CHECK(msRoute(socks, cards, 0) == 0u);
    CHECK(msRoute(socks, cards, 1) == 0x202u);
    volatile int32_t uim_diag[11] = { 1, 0, 1, 0, 1, 0, -1, -1, 1, 2, 7 };
    CHECK(msSecondaryOnly(socks, cards, uim_diag, true));

    /* C. Voice call dual-confirmation lease + early media + duplex VSID + ringback */
    CHECK(qcom_sdx70_vsid_for_sub(0) == 0x11c05000u);
    CHECK(qcom_sdx70_vsid_for_sub(1) == 0x11dc5000u);

    marble_call::NativeCall nc = {};
    uint8_t dial[16] = { 0, 7, 0, 0x20, 0, 9, 0, 1, 6, 0, '1', '0', '0', '8', '6', 0 };
    CHECK(nc.request(1ull, 0x101u, 0u, 1u, dial, sizeof(dial), 1000u, 0u));
    uint8_t dial_rsp[18] = { 2, 7, 0, 0x20, 0, 11, 0, 2, 4, 0, 0, 0, 0, 0, 0x10, 1, 0, 1 };
    CHECK(nc.response(0u, 1u, dial_rsp, sizeof(dial_rsp), 1100u) && nc.acknowledged && nc.id == 1u);

    /* Outgoing alerting (state 5) -> early media downlink authorized */
    XiguaVoiceCall board = { 1u, 1u, 5u, 1u, 0u };
    XiguaVoiceCall host  = { 1u, 1u, 5u, 1u, 0u };
    CHECK(nc.downlink(board, host, true));

    /* Connected duplex (state 3) -> full call grant authorized */
    board.state = 3u; host.state = 3u;
    CHECK(nc.select(board, host, true) && nc.connected);

    /* Terminal state (state 8 = END) -> withdraws call cleanly */
    board.state = 8u;
    CHECK(!nc.select(board, host, true) && !nc.connected && !nc.operation);

    /* Local ringback generator produces non-zero tone during burst and silence after 1 s */
    marble_voice::Ringback rb;
    int64_t energy = 0;
    for (unsigned i = 0; i < 4000u; ++i) {
        int32_t smp = rb.sample();
        energy += smp >= 0 ? smp : -smp;
    }
    CHECK(energy > 0);
    rb.frame = 100000u;
    CHECK(rb.sample() == 0);

    if (!failures) printf("PASS C++ IMS VerifyStop, DSDS SimSlots, Voice Lease & Ringback\n");
}
#endif

#include "../commcenter/MarbleSaharaImages.h"

static void test_sahara_chip_and_pk_hash(void)
{
    uint8_t reg3[8] = {0}, reg4[48];
    memset(reg4, 0xaa, sizeof(reg4));
    cbs_read_register(3u, reg3, sizeof(reg3));
    cbs_read_register(4u, reg4, sizeof(reg4));
    CHECK(cbs_get32(reg3 + 4) == CBS_CHIP_ID);
#if CBS_CHIP_ID == 0x001F30E1u
    for (unsigned i = 0; i < 48u; ++i) CHECK(reg4[i] == 0u);
    CHECK(bb_sahara_images[0] == 21u);
#elif CBS_CHIP_ID == 0x001FE0E1u
    CHECK(reg4[0] == 0xd4u && reg4[47] == 0x87u);
    CHECK(bb_sahara_images[0] == 0x26u);
#endif
    if (!failures) printf("PASS Sahara ChipId (0x%08x) & PK-Hash\n", (unsigned)CBS_CHIP_ID);
}

struct FakeWaitCtx {
    volatile uint32_t *flags;
    uint32_t inject_in_assert;
    int assert_ret;
    int block_ret;
    uint32_t last_timeout_ms;
    unsigned assert_calls;
    unsigned clear_calls;
    unsigned block_calls;
};

static int fake_assert_wait(void *c, uint32_t timeout_ms)
{
    struct FakeWaitCtx *w = (struct FakeWaitCtx *)c;
    w->assert_calls++;
    w->last_timeout_ms = timeout_ms;
    if (w->inject_in_assert && w->flags)
        __atomic_fetch_or(w->flags, w->inject_in_assert, __ATOMIC_SEQ_CST);
    return w->assert_ret;
}

static void fake_clear_wait(void *c)
{
    struct FakeWaitCtx *w = (struct FakeWaitCtx *)c;
    w->clear_calls++;
}

static int fake_block(void *c)
{
    struct FakeWaitCtx *w = (struct FakeWaitCtx *)c;
    w->block_calls++;
    return w->block_ret;
}

/* ------------------------------------------------------------------ 9. MPSS Proxy Votes & IRQ-Driven Worker */
static void test_mpss_proxy_votes_and_irq_wait(void)
{
    /* A. Proxy vote lifecycle: unconfigured -> cold boot assert -> READY (hold) ->
     *    HANDOVER (release once) -> SSR re-assert -> HANDOVER -> error cleanup -> fatal crash */
    QcomSdx70ProxyVotes pv;
    memset(&pv, 0, sizeof(pv));
    uint32_t addrs[2] = { 0, 0 }, vals[2] = { 0, 0 };
    unsigned count = 0u;

    /* Unconfigured state rejects assert/release cleanly */
    CHECK(!qcom_sdx70_proxy_prepare_assert(&pv, addrs, vals, &count));
    CHECK(!qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count));
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, QCOM_SDX70_SMP2P_HANDOVER) == QCOM_SDX70_PROXY_NONE);
    CHECK(!qcom_sdx70_proxy_configure(&pv, 0u, 10u, 0x30020u, 8u));

    /* Configure SM8550 cx.lvl (e.g. 12 levels -> max index 11) + mss.lvl (9 levels -> max index 8) */
    const uint32_t cx_addr = 0x30000u, cx_max = 11u;
    const uint32_t mss_addr = 0x30020u, mss_max = 8u;
    CHECK(qcom_sdx70_proxy_configure(&pv, cx_addr, cx_max, mss_addr, mss_max) == 1);
    CHECK(pv.configured == 1u && pv.held == 0u && pv.handed_over == 0u);

    /* Cold boot assert */
    CHECK(qcom_sdx70_proxy_prepare_assert(&pv, addrs, vals, &count) == 1);
    CHECK(count == 2u && addrs[0] == cx_addr && vals[0] == cx_max && addrs[1] == mss_addr && vals[1] == mss_max);
    /* Verify RSC v3 active request encoding for assert on TCS 2 */
    const QcomRscLayout layout = qcom_rsc_layout(QCOM_SDX70_RSC_MAJOR_V3);
    QcomRpmhWrite writes[16];
    CHECK(qcom_rpmh_active_request(&layout, 2u, addrs, vals, count, writes, 16u) > 0u);
    qcom_sdx70_proxy_commit_assert(&pv);
    CHECK(pv.held == 1u && pv.handed_over == 0u && pv.assert_count == 1u && pv.release_count == 0u);

    /* SMP2P READY alone (0x2) must NOT release proxy votes yet */
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, QCOM_SDX70_SMP2P_READY) == QCOM_SDX70_PROXY_NONE);

    /* SMP2P READY | HANDOVER (0x6) triggers handover release */
    const uint32_t smp2p_handover = QCOM_SDX70_SMP2P_READY | QCOM_SDX70_SMP2P_HANDOVER;
    CHECK(smp2p_handover == 0x6u);
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, smp2p_handover) == QCOM_SDX70_PROXY_RELEASE_HANDOVER);

    /* Simulated transient SMMU/RSC lock failure (prepare without commit): stays held and retries */
    CHECK(qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count) == 1);
    CHECK(count == 2u && addrs[0] == cx_addr && vals[0] == 0u && addrs[1] == mss_addr && vals[1] == 0u);
    CHECK(pv.held == 1u && pv.handed_over == 0u && pv.release_count == 0u);
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, smp2p_handover) == QCOM_SDX70_PROXY_RELEASE_HANDOVER);

    /* Successful handover RSC write: encodes {cx=0, mss=0} and commits ONCE */
    CHECK(qcom_rpmh_active_request(&layout, 2u, addrs, vals, count, writes, 16u) > 0u);
    qcom_sdx70_proxy_commit_release(&pv, 1);
    CHECK(pv.held == 0u && pv.handed_over == 1u && pv.release_count == 1u);

    /* Subsequent SMP2P polls with 0x6 MUST NOT re-trigger release */
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, smp2p_handover) == QCOM_SDX70_PROXY_NONE);
    CHECK(!qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count));
    CHECK(pv.release_count == 1u);

    /* SSR restart: re-assert proxy votes before PIL auth -> cleared handed_over -> release on new handover */
    CHECK(qcom_sdx70_proxy_prepare_assert(&pv, addrs, vals, &count) == 1);
    CHECK(count == 2u && vals[0] == cx_max && vals[1] == mss_max);
    qcom_sdx70_proxy_commit_assert(&pv);
    CHECK(pv.held == 1u && pv.handed_over == 0u && pv.assert_count == 2u);
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, QCOM_SDX70_SMP2P_READY) == QCOM_SDX70_PROXY_NONE);
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, smp2p_handover) == QCOM_SDX70_PROXY_RELEASE_HANDOVER);
    CHECK(qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count) == 1);
    CHECK(count == 2u && vals[0] == 0u && vals[1] == 0u);
    qcom_sdx70_proxy_commit_release(&pv, 1);
    CHECK(pv.held == 0u && pv.handed_over == 1u && pv.release_count == 2u);

    /* Error cleanup path (boot failure after assert): releases votes without marking handover */
    CHECK(qcom_sdx70_proxy_prepare_assert(&pv, addrs, vals, &count) == 1);
    qcom_sdx70_proxy_commit_assert(&pv);
    CHECK(pv.held == 1u && pv.handed_over == 0u && pv.assert_count == 3u);
    CHECK(qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count) == 1);
    CHECK(count == 2u && vals[0] == 0u && vals[1] == 0u);
    qcom_sdx70_proxy_commit_release(&pv, 0);
    CHECK(pv.held == 0u && pv.handed_over == 0u && pv.release_count == 3u);
    /* Duplicate cleanup is a safe no-op */
    CHECK(!qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count));

    /* Fatal crash before handover releases proxy votes */
    CHECK(qcom_sdx70_proxy_prepare_assert(&pv, addrs, vals, &count) == 1);
    qcom_sdx70_proxy_commit_assert(&pv);
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, QCOM_SDX70_SMP2P_FATAL) == QCOM_SDX70_PROXY_RELEASE_FATAL);
    CHECK(qcom_sdx70_proxy_smp2p_action(&pv, QCOM_SDX70_SMP2P_FATAL | QCOM_SDX70_SMP2P_HANDOVER) == QCOM_SDX70_PROXY_RELEASE_FATAL);
    CHECK(qcom_sdx70_proxy_prepare_release(&pv, addrs, vals, &count) == 1);
    qcom_sdx70_proxy_commit_release(&pv, 0);
    CHECK(pv.held == 0u && pv.handed_over == 0u && pv.release_count == 4u);

    /* Single-rail (cx.lvl only, no mss.lvl) emits count == 1 */
    QcomSdx70ProxyVotes cx_only;
    memset(&cx_only, 0, sizeof(cx_only));
    CHECK(qcom_sdx70_proxy_configure(&cx_only, cx_addr, cx_max, 0u, 99u) == 1);
    CHECK(qcom_sdx70_proxy_prepare_assert(&cx_only, addrs, vals, &count) == 1);
    CHECK(count == 1u && addrs[0] == cx_addr && vals[0] == cx_max && addrs[1] == 0u && vals[1] == 0u);
    qcom_sdx70_proxy_commit_assert(&cx_only);
    CHECK(qcom_sdx70_proxy_prepare_release(&cx_only, addrs, vals, &count) == 1);
    CHECK(count == 1u && addrs[0] == cx_addr && vals[0] == 0u && addrs[1] == 0u && vals[1] == 0u);

    /* B. Worker idle timeout policy */
    CHECK(qcom_sdx70_worker_timeout_ms(NULL) == QCOM_SDX70_WAIT_ACTIVE_MS);
    QcomSdx70WorkerState ws;
    memset(&ws, 0, sizeof(ws));
    /* Before GLINK up -> active 2 ms */
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_ACTIVE_MS);
    /* Booted, proxy released, steady idle -> 100 ms */
    ws.glink_up = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_STEADY_MS);
    /* Proxy votes still held -> 5 ms */
    ws.proxy_votes_held = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_PENDING_MS);
    ws.proxy_votes_held = 0u;
    /* TX backpressure -> 5 ms */
    ws.tx_pending = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_PENDING_MS);
    ws.tx_pending = 0u;
    /* IPA boot handshake in flight -> 5 ms */
    ws.ipa_boot_pending = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_PENDING_MS);
    ws.ipa_boot_pending = 0u;
    /* WAN GSI rings open & published, idle -> 20 ms */
    ws.wan_open = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_WAN_IDLE_MS);
    /* Active WAN burst or TX inflight overrides WAN idle -> 2 ms */
    ws.wan_burst_active = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_ACTIVE_MS);
    ws.wan_burst_active = 0u;
    ws.wan_tx_inflight = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_ACTIVE_MS);
    ws.wan_tx_inflight = 0u;
    ws.wan_open = 0u;
    /* SIM hotplug fast scan -> 20 ms */
    ws.sim_fast_scan = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_WAN_IDLE_MS);
    ws.sim_fast_scan = 0u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_STEADY_MS);

    /* PR #21 regression: SMP2P_FATAL TX drain + admission block prevents 200 Hz (5 ms) spin.
     * Reproduce live soak #51697763096: GLINK nominally open (glink_up=1, broken=0) with 15
     * queued TX packets -> SMP2P_FATAL sets QCOM_SDX70_SLAVE_FATAL -> drainTxQueue() clears
     * tx_pending to 0, qrtrEmit() rejects new packets, and worker returns 100 ms (NOT 5 ms). */
    {
        uint32_t slave_flags = 0u;
        uint32_t tx_count = 15u;
        CHECK(qcom_sdx70_tx_can_accept(slave_flags) == 1);
        CHECK(qcom_sdx70_tx_should_drain(slave_flags, 1u, 0u) == 0);
        CHECK(qcom_sdx70_tx_should_drain(slave_flags, 0u, 0u) == 1);
        CHECK(qcom_sdx70_tx_should_drain(slave_flags, 1u, 1u) == 1);

        /* Before fatal: glink_up=1 + tx_pending=1 legitimately polls at 5 ms */
        QcomSdx70WorkerState fatal_ws;
        memset(&fatal_ws, 0, sizeof(fatal_ws));
        fatal_ws.glink_up = 1u;
        fatal_ws.tx_pending = tx_count ? 1u : 0u;
        CHECK(qcom_sdx70_worker_timeout_ms(&fatal_ws) == QCOM_SDX70_WAIT_PENDING_MS);

        /* MPSS asserts SMP2P_FATAL while GLINK stays nominally open (glink_up=1, broken=0) */
        slave_flags |= QCOM_SDX70_SLAVE_FATAL;
        CHECK(qcom_sdx70_tx_can_accept(slave_flags) == 0);
        CHECK(qcom_sdx70_tx_should_drain(slave_flags, 1u, 0u) == 1);
        if (qcom_sdx70_tx_should_drain(slave_flags, 1u, 0u)) tx_count = 0u;
        /* New TX attempt while fatal is rejected -> tx_count stays 0 */
        if (qcom_sdx70_tx_can_accept(slave_flags)) tx_count++;
        CHECK(tx_count == 0u);

        /* After fatal drain, timeout MUST be 100 ms steady (never 5 ms or 2 ms), even if
         * glink drops, ipa_boot_pending was set, or wan_tx_inflight was active. */
        fatal_ws.tx_pending = tx_count ? 1u : 0u;
        fatal_ws.mpss_fatal = !qcom_sdx70_tx_can_accept(slave_flags) ? 1u : 0u;
        CHECK(qcom_sdx70_worker_timeout_ms(&fatal_ws) == QCOM_SDX70_WAIT_STEADY_MS);
        CHECK(qcom_sdx70_worker_timeout_ms(&fatal_ws) != QCOM_SDX70_WAIT_PENDING_MS);
        fatal_ws.glink_up = 0u;
        fatal_ws.ipa_boot_pending = 1u;
        fatal_ws.wan_tx_inflight = 1u;
        CHECK(qcom_sdx70_worker_timeout_ms(&fatal_ws) == QCOM_SDX70_WAIT_STEADY_MS);

        /* Modem recovery clears QCOM_SDX70_SLAVE_FATAL -> TX admission resumes cleanly */
        slave_flags &= ~QCOM_SDX70_SLAVE_FATAL;
        CHECK(qcom_sdx70_tx_can_accept(slave_flags) == 1);
        CHECK(qcom_sdx70_tx_should_drain(slave_flags, 1u, 0u) == 0);
    }

    /* WAN burst hold window boundaries */
    CHECK(qcom_sdx70_wan_burst_active(1000ull, 0ull) == 0u);
    CHECK(qcom_sdx70_wan_burst_active(1000ull, 1001ull) == 0u);
    CHECK(qcom_sdx70_wan_burst_active(1000ull, 1000ull) == 1u);
    CHECK(qcom_sdx70_wan_burst_active(1199ull, 1000ull) == 1u);
    CHECK(qcom_sdx70_wan_burst_active(1200ull, 1000ull) == 0u);

    /* C. Race-free interrupt-driven wait protocol */
    volatile uint32_t wake_flags = 0u;
    uint32_t out_flags = 0u;
    struct FakeWaitCtx wctx;
    const QcomSdx70WaitOps wops = { &wctx, fake_assert_wait, fake_clear_wait, fake_block };

    /* 1. Pre-existing wake bit returns immediately without touching waitq */
    wake_flags = 0x2u;
    memset(&wctx, 0, sizeof(wctx));
    wctx.flags = &wake_flags; wctx.assert_ret = 1; wctx.block_ret = 0;
    CHECK(qcom_sdx70_wait_for_wake(&wake_flags, 100u, &wops, &out_flags) == 1);
    CHECK(out_flags == 0x2u && wctx.assert_calls == 0u && wctx.clear_calls == 0u && wctx.block_calls == 0u);

    /* 2. Race window: ISR sets wake bit DURING assert_wait -> caught by re-check -> clear_wait, no block */
    wake_flags = 0u;
    memset(&wctx, 0, sizeof(wctx));
    wctx.flags = &wake_flags; wctx.inject_in_assert = 0x1u; wctx.assert_ret = 1; wctx.block_ret = 0;
    CHECK(qcom_sdx70_wait_for_wake(&wake_flags, 100u, &wops, &out_flags) == 1);
    CHECK(out_flags == 0x1u && wctx.assert_calls == 1u && wctx.last_timeout_ms == 100u &&
          wctx.clear_calls == 1u && wctx.block_calls == 0u);

    /* 3. Wakeup while blocked (thread_block returns THREAD_AWAKENED) */
    wake_flags = 0u;
    memset(&wctx, 0, sizeof(wctx));
    wctx.flags = &wake_flags; wctx.assert_ret = 1; wctx.block_ret = 1;
    CHECK(qcom_sdx70_wait_for_wake(&wake_flags, 100u, &wops, &out_flags) == 1);
    CHECK(wctx.assert_calls == 1u && wctx.clear_calls == 0u && wctx.block_calls == 1u);

    /* 4. Clean timeout (no wake bit, thread_block returns THREAD_TIMED_OUT) */
    wake_flags = 0u;
    memset(&wctx, 0, sizeof(wctx));
    wctx.flags = &wake_flags; wctx.assert_ret = 1; wctx.block_ret = 0;
    CHECK(qcom_sdx70_wait_for_wake(&wake_flags, 100u, &wops, &out_flags) == 0);
    CHECK(out_flags == 0u && wctx.assert_calls == 1u && wctx.last_timeout_ms == 100u &&
          wctx.clear_calls == 0u && wctx.block_calls == 1u);

    /* 5. assert_wait returns already-awakened (!THREAD_WAITING) -> no block */
    wake_flags = 0u;
    memset(&wctx, 0, sizeof(wctx));
    wctx.flags = &wake_flags; wctx.assert_ret = 0; wctx.block_ret = 0;
    CHECK(qcom_sdx70_wait_for_wake(&wake_flags, 5u, &wops, &out_flags) == 1);
    CHECK(wctx.assert_calls == 1u && wctx.last_timeout_ms == 5u && wctx.clear_calls == 0u && wctx.block_calls == 0u);

    /* 6. Zero timeout defensive guard */
    wake_flags = 0u;
    memset(&wctx, 0, sizeof(wctx));
    CHECK(qcom_sdx70_wait_for_wake(&wake_flags, 0u, &wops, &out_flags) == 0);
    CHECK(wctx.assert_calls == 0u && wctx.block_calls == 0u);

    if (!failures) printf("PASS MPSS Proxy Votes (Cold/Handover/SSR/Error/Fatal) & Race-Free IRQ Wait\n");
}

/* ------------------------------------------------------------------ 7b. Real SIM (Slot 1 & Slot 2) online + ABP reset recovery */
static void test_real_sim_online_and_abp_recovery(void)
{
    /* DMS OFFLINE (mode=3), no offline_reason (-1 or 0), no hw_restricted (-1 or 0) */
    volatile int32_t dms_off[8] = { 1, 1, 0, 3, -1, -1, 0, 0 };
    volatile int32_t dms_off_zero[8] = { 1, 1, 0, 3, 0, 0, 0, 0 };
    volatile int32_t dms_lpm[8] = { 1, 1, 0, 1, -1, -1, 0, 0 };
    volatile int32_t dms_reason[8] = { 1, 1, 0, 3, 1, -1, 0, 0 };
    volatile int32_t dms_hwr[8] = { 1, 1, 0, 3, -1, 1, 0, 0 };
    volatile int32_t dms_online[8] = { 1, 1, 0, 0, -1, -1, 0, 0 };

    /* 1. Slot-1 physical SIM (card 0 present, err 0, 1 app, gw_primary=0x0000) */
    volatile int32_t uim_slot1[8] = { 1, 1, 0, 2, 1, 0, 1, 0 };
    CHECK(marble_radio_can_online(dms_off, uim_slot1) == 1);
    CHECK(marble_radio_can_online_uim(dms_off_zero, uim_slot1, 0u) == 1);
    CHECK(marble_radio_can_online_uim(dms_lpm, uim_slot1, 0u) == 0);
    CHECK(marble_radio_can_online_uim(dms_reason, uim_slot1, 0u) == 0);
    CHECK(marble_radio_can_online_uim(dms_hwr, uim_slot1, 0u) == 0);
    CHECK(marble_radio_can_online_uim(dms_online, uim_slot1, 0u) == 0);

    /* Unprovisioned Slot-1 SIM (gw_primary=0xffff) must NOT force online without secondary_ready */
    volatile int32_t uim_slot1_unprov[8] = { 1, 1, 0, 2, 1, 0, 1, 0xffff };
    CHECK(marble_radio_can_online_uim(dms_off, uim_slot1_unprov, 0u) == 0);

    /* 2. Slot-2-only physical SIM (card 0 absent, 0 apps, gw_primary=0xffff, secondary_ready=1) */
    volatile int32_t uim_slot2_only[8] = { 1, 1, 0, 2, 0, 0, 0, 0xffff };
    CHECK(marble_radio_can_online(dms_off, uim_slot2_only) == 0);
    CHECK(marble_radio_can_online_uim(dms_off, uim_slot2_only, 0u) == 0);
    CHECK(marble_radio_can_online_uim(dms_off, uim_slot2_only, 1u) == 1);
    CHECK(marble_radio_can_online_uim(dms_off_zero, uim_slot2_only, 1u) == 1);
    CHECK(marble_radio_can_online_uim(dms_lpm, uim_slot2_only, 1u) == 0);
    CHECK(marble_radio_can_online_uim(dms_reason, uim_slot2_only, 1u) == 0);
    CHECK(marble_radio_can_online_uim(dms_hwr, uim_slot2_only, 1u) == 0);
    CHECK(marble_radio_can_online_uim(dms_online, uim_slot2_only, 1u) == 0);
    /* Still fails if UIM query itself is stale or errored */
    volatile int32_t uim_err[8] = { 1, 1, 52, 2, 0, 0, 0, 0xffff };
    CHECK(marble_radio_can_online_uim(dms_off, uim_err, 1u) == 0);

    /* 3. DMS 0x2e online transition schedule and reply decode */
    CHECK(marble_online_due(29u, 0u, 0) == 0);
    CHECK(marble_online_due(30u, 0u, 0) == 1);
    CHECK(marble_online_due(79u, 1u, 52) == 0);
    CHECK(marble_online_due(80u, 1u, 52) == 1);
    CHECK(marble_online_due(150u, 2u, 52) == 1);
    CHECK(marble_online_due(200u, 1u, 3) == 0);
    const uint8_t ok_2e[14] = { 2, 1, 0, 0x2e, 0, 7, 0, 2, 4, 0, 0, 0, 0, 0 };
    const uint8_t busy_2e[14] = { 2, 2, 0, 0x2e, 0, 7, 0, 2, 4, 0, 1, 0, 52, 0 };
    CHECK(marble_online_result(ok_2e, sizeof(ok_2e), 1u) == 0);
    CHECK(marble_online_result(busy_2e, sizeof(busy_2e), 2u) == 52);
    CHECK(marble_online_result(ok_2e, sizeof(ok_2e), 2u) == -2);

    /* 4. Real-SIM BSP 0xb00c dual-slot activation (EF_ICCID/EF_IMSI decode + Slot 1 & Slot 2-only) */
    const uint8_t ef_iccid[CBD_ICCID_BYTES] = { 0x98, 0x68, 0x00, 0x0e, 0x71, 0x62, 0xaf, 0x30, 0x50, 0x61 };
    const uint8_t ef_imsi[9] = { 8, 0x49, 0x06, 0x00, 0x21, 0x43, 0x65, 0x87, 0x99 };
    uint8_t iccid[CBD_ICCID_BYTES] = { 0 }, imsi[CBD_IMSI_BYTES] = { 0 };
    CHECK(cbd_iccid_from_ef(ef_iccid, sizeof(ef_iccid), iccid) == 1);
    CHECK(iccid[0] == 0x89 && iccid[1] == 0x86 && iccid[2] == 0x00 && iccid[9] == 0x16);
    CHECK(cbd_imsi_from_ef(ef_imsi, sizeof(ef_imsi), imsi) == 1);
    CHECK(imsi[0] == 0x46 && imsi[1] == 0x00 && imsi[2] == 0x01);

    uint8_t act_tlvs[CBD_ACTIVATION_DUAL_TLVS];
    uint8_t act_sdu[CBD_ACTIVATION_DUAL_TLVS + 16];
    uint32_t flen = 0;

    /* Slot 1 provisioned: 0x4f=2, 0x50=3, 0x42=iccid, 0x43=imsi, NO 0x51/0x46 */
    uint32_t n = cbd_activation_state_dual(act_tlvs, sizeof(act_tlvs), 1u, iccid, imsi, 0u, NULL, NULL, 0u, 0u);
    CHECK(n > 0u);
    act_sdu[0] = CBQ_QMI_INDICATION; cbd_wr16(act_sdu + 1, 0u);
    cbd_wr16(act_sdu + 3, CBD_BSP_ACTIVATION_REGISTER); cbd_wr16(act_sdu + 5, n);
    memcpy(act_sdu + 7, act_tlvs, n);
    const uint8_t *t = cbd_find(act_sdu, 7u + n, 0x4fu, &flen);
    CHECK(t && flen == 1u && t[0] == CBD_PROVISIONED);
    t = cbd_find(act_sdu, 7u + n, 0x50u, &flen);
    CHECK(t && flen == 1u && t[0] == CBD_CARD_PROVISIONED);
    CHECK(!cbd_find(act_sdu, 7u + n, 0x51u, &flen));
    CHECK(cbd_find(act_sdu, 7u + n, 0x42u, &flen) && flen == CBD_ICCID_BYTES);
    CHECK(cbd_find(act_sdu, 7u + n, 0x43u, &flen) && flen == CBD_IMSI_BYTES);
    CHECK(!cbd_find(act_sdu, 7u + n, 0x46u, &flen));

    /* Slot 2-only provisioned: 0x4f=2, 0x51=3, 0x46=iccid, 0x47=imsi, NO 0x50/0x42 */
    n = cbd_activation_state_dual(act_tlvs, sizeof(act_tlvs), 0u, NULL, NULL, 1u, iccid, imsi, 0u, 0u);
    CHECK(n > 0u);
    cbd_wr16(act_sdu + 5, n);
    memcpy(act_sdu + 7, act_tlvs, n);
    t = cbd_find(act_sdu, 7u + n, 0x4fu, &flen);
    CHECK(t && flen == 1u && t[0] == CBD_PROVISIONED);
    CHECK(!cbd_find(act_sdu, 7u + n, 0x50u, &flen));
    t = cbd_find(act_sdu, 7u + n, 0x51u, &flen);
    CHECK(t && flen == 1u && t[0] == CBD_CARD_PROVISIONED);
    CHECK(!cbd_find(act_sdu, 7u + n, 0x42u, &flen));
    CHECK(cbd_find(act_sdu, 7u + n, 0x46u, &flen) && flen == CBD_ICCID_BYTES);
    CHECK(cbd_find(act_sdu, 7u + n, 0x47u, &flen) && flen == CBD_IMSI_BYTES);

    /* 5. CommCenter restart / ABP reset recovery: accept mode=1 (LPM) and mode=3 (OFFLINE) */
    QmStatus dm;
    memset(&dm, 0, sizeof(dm));
    dm.operating_mode = 1u;
    CHECK(qm_abp_reset_firmware_ready(&dm) == 1);
    dm.operating_mode = 3u;
    CHECK(qm_abp_reset_firmware_ready(&dm) == 1);
    dm.hardware_restricted = 1u;
    CHECK(qm_abp_reset_firmware_ready(&dm) == 0);
    dm.hardware_restricted = 0u;
    dm.offline_reason = 1u;
    CHECK(qm_abp_reset_firmware_ready(&dm) == 0);
    dm.offline_reason = 0u;
    dm.operating_mode = 0u; /* handled by bb_abp_reset_reply online path, not lowPower */
    CHECK(qm_abp_reset_firmware_ready(&dm) == 0);
    dm.operating_mode = 4u; /* resetting */
    CHECK(qm_abp_reset_firmware_ready(&dm) == 0);
    dm.operating_mode = 5u; /* shutting down */
    CHECK(qm_abp_reset_firmware_ready(&dm) == 0);
    /* Bootstage helper agrees with mode 0/1/3 = 3, mode 4/5 = 0 */
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 100u, 200u, 1u, 0u) == 3u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 100u, 200u, 1u, 1u) == 3u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 100u, 200u, 1u, 3u) == 3u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 100u, 200u, 1u, 4u) == 0u);
    CHECK(xigua_baseband_firmware_bootstage(1u, 1ull, 1ull, 100u, 200u, 1u, 5u) == 0u);

#ifdef __cplusplus
    /* 6. End-to-end Slot-2-only QmStatus + MarbleSockets + marble_radio_can_online_uim */
    QmStatus u2 = {};
    u2.cards = 2u;
    u2.provisioning_index[0] = 0xffffu;
    u2.provisioning_index[1] = 0xffffu;
    u2.provisioning_index[2] = 0x0100u;
    u2.provisioning_index[3] = 0xffffu;
    u2.card_state[0] = 0u;
    u2.card_state[1] = 1u;
    u2.application_count[1] = 1u;
    u2.application_type[1][0] = 2u;
    u2.application_state[1][0] = 7u;
    CHECK(xigua_modem_uim_any_ready(&u2, 1u) == 1);
    CHECK(xigua_modem_uim_secondary_ready(&u2) == 1);
    const MarbleSimCards c2 = msCards(u2);
    MarbleSockets s2 = {};
    s2.count = 2u;
    s2.slot[0] = { 1u, 0u, 0u };
    s2.slot[1] = { 2u, 1u, 2u };
    volatile int32_t uim2_diag[11] = { 1, 0, 1, 0, 1, 0, -1, -1, 1, 2, 7 };
    const bool sec_ok = msSecondaryOnly(s2, c2, uim2_diag, true);
    CHECK(sec_ok == true);
    CHECK(marble_radio_can_online_uim(dms_off, uim_slot2_only, sec_ok ? 1u : 0u) == 1);
#endif

    if (!failures) printf("PASS Real-SIM (Slot 1 & Slot 2) Online Transition, BSP Activation & ABP Reset Mode=3 Recovery\n");
}

/* ------------------------------------------------------------------ 10. Sdx70Diag zero-PII snapshot */
static void test_sdx70_diag_snapshot(void)
{
    struct QcomSdx70Diag d;
    qcom_sdx70_diag_init(&d);
    CHECK(!d.dirty && !d.uim_valid && d.num_cards == 0u);
    CHECK(d.gw0_idx == 0xffffu && d.gw1_idx == 0xffffu && d.c1x0_idx == 0xffffu && d.c1x1_idx == 0xffffu);
    CHECK(d.card[0].card_state == -1 && d.card[0].app0_type == -1 && d.card[0].app0_state == -1);
    CHECK(d.card[1].card_state == -1 && d.card[1].app1_type == -1 && d.card[1].app1_state == -1);
    CHECK(d.dms_mode == -1 && d.dms_rc == -1 && d.uim_rc == -1 && d.slot_rc == -1);

    /* Skip reason recording, dedup dirty flag, sanitization, and truncation */
    qcom_sdx70_diag_record_skip(&d, "uim_wait");
    CHECK(d.dirty == 1u && strcmp(d.radio_skip_reason, "uim_wait") == 0);
    d.dirty = 0u;
    qcom_sdx70_diag_record_skip(&d, "uim_wait");
    CHECK(d.dirty == 0u);
    qcom_sdx70_diag_record_skip(&d, "a\nb\x01" "c_very_long_reason_exceeding_buffer");
    CHECK(d.dirty == 1u && strlen(d.radio_skip_reason) == QCOM_SDX70_DIAG_REASON_MAX - 1u);
    CHECK(d.radio_skip_reason[1] == '?' && d.radio_skip_reason[3] == '?');

    /* TFTP hit/miss tracking, deduplication, empty path, sanitization, and 8-path cap */
    d.dirty = 0u;
    qcom_sdx70_diag_record_tftp_stat(&d, "image/modem_pr/mcfg/a.mbn", 0);
    qcom_sdx70_diag_record_tftp_stat(&d, "image/modem_pr/mcfg/a.mbn", 0);
    CHECK(d.tftp_hits == 2u && d.tftp_hit_count == 1u && d.tftp_misses == 0u && d.tftp_miss_count == 0u && d.dirty == 1u);
    CHECK(strcmp(d.tftp_hit_paths[0], "image/modem_pr/mcfg/a.mbn") == 0);
    qcom_sdx70_diag_record_tftp_stat(&d, "image/modem_pr/miss1.cfg", -2);
    qcom_sdx70_diag_record_tftp_stat(&d, "image/modem_pr/miss1.cfg", -2);
    qcom_sdx70_diag_record_tftp_stat(&d, "", -13);
    qcom_sdx70_diag_record_tftp_stat(&d, NULL, -5);
    CHECK(d.tftp_hits == 2u && d.tftp_misses == 4u && d.tftp_last_miss_rc == -5);
    CHECK(d.tftp_miss_count == 2u);
    CHECK(strcmp(d.tftp_miss_paths[0], "image/modem_pr/miss1.cfg") == 0 && d.tftp_miss_rcs[0] == -2);
    CHECK(strcmp(d.tftp_miss_paths[1], "<empty>") == 0 && d.tftp_miss_rcs[1] == -5);

    char pathbuf[160];
    for (unsigned i = 0; i < 10u; ++i) {
        snprintf(pathbuf, sizeof(pathbuf), "mcfg/unique_%u.mbn", i);
        qcom_sdx70_diag_record_tftp_stat(&d, pathbuf, -2);
    }
    CHECK(d.tftp_miss_count == QCOM_SDX70_DIAG_TFTP_MISSES_MAX);
    CHECK(d.tftp_misses == 14u);
    CHECK(strcmp(d.tftp_miss_paths[2], "mcfg/unique_0.mbn") == 0);
    CHECK(strcmp(d.tftp_miss_paths[7], "mcfg/unique_5.mbn") == 0);

    for (unsigned i = 0; i < 10u; ++i) {
        snprintf(pathbuf, sizeof(pathbuf), "mcfg/hit_%u.mbn", i);
        qcom_sdx70_diag_record_tftp_stat(&d, pathbuf, 0);
    }
    CHECK(d.tftp_hit_count == QCOM_SDX70_DIAG_TFTP_HITS_MAX);
    CHECK(d.tftp_hits == 12u);
    CHECK(strcmp(d.tftp_hit_paths[1], "mcfg/hit_0.mbn") == 0);
    CHECK(strcmp(d.tftp_hit_paths[7], "mcfg/hit_6.mbn") == 0);

    /* Verify long miss path truncates safely with NUL termination */
    struct QcomSdx70Diag dlong;
    qcom_sdx70_diag_init(&dlong);
    memset(pathbuf, 'x', sizeof(pathbuf) - 1u);
    pathbuf[sizeof(pathbuf) - 1u] = '\0';
    pathbuf[3] = '\x7f';
    qcom_sdx70_diag_record_tftp_stat(&dlong, pathbuf, -2);
    CHECK(dlong.tftp_miss_count == 1u && strlen(dlong.tftp_miss_paths[0]) == QCOM_SDX70_DIAG_TFTP_PATH_MAX - 1u);
    CHECK(dlong.tftp_miss_paths[0][3] == '?');

    /* Physical slot snapshot dirty tracking */
    d.dirty = 0u;
    qcom_sdx70_diag_set_slots(&d, 2u, 2u, 1u, 1u, 1u, 0u, 0u, 0x0101u, 0u, 0);
    CHECK(d.dirty == 1u && d.slot_count == 2u && d.slot_presence[0] == 2u && d.route[0] == 0x0101u && d.slot_rc == 0);
    d.dirty = 0u;
    qcom_sdx70_diag_set_slots(&d, 2u, 2u, 1u, 1u, 1u, 0u, 0u, 0x0101u, 0u, 0);
    CHECK(d.dirty == 0u);

    /* MPSS crash reason sanitization, unterminated SMEM bound, trailing trim, truncation & dedup */
    d.dirty = 0u;
    CHECK(d.mpss_crash[0] == '\0');
    qcom_sdx70_diag_record_mpss_crash(&d, "err_fatal:\tfoo\nbar\x01\r\n   ", 24u);
    CHECK(d.dirty == 1u && strcmp(d.mpss_crash, "err_fatal: foo bar?") == 0);
    d.dirty = 0u;
    qcom_sdx70_diag_record_mpss_crash(&d, "err_fatal: foo bar?", 19u);
    CHECK(d.dirty == 0u);
    /* Unterminated buffer stops strictly at raw_len */
    const char unterminated[8] = { 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H' };
    qcom_sdx70_diag_record_mpss_crash(&d, unterminated, 5u);
    CHECK(d.dirty == 1u && strcmp(d.mpss_crash, "ABCDE") == 0);
    /* Realistic >160-byte IPA fatal assert with FEC_ADDR must NOT truncate now that CRASH_MAX == 256 */
    const char fec_crash[] =
        "ipa_hal.c:2919:IPA Assert: !(ipa_hal.irq.irq_stts_fatal.value & IPA_CFG_HW_FATAL_IRQ_ENABLED_MASK) "
        "failed: Received FATAL IPA IRQ. IRQ_STTS: 0x00000001, FEC_ADDR: 0x12345678, DATA: 0xdeadbeef";
    CHECK(strlen(fec_crash) > 160u && strlen(fec_crash) < QCOM_SDX70_DIAG_CRASH_MAX);
    qcom_sdx70_diag_record_mpss_crash(&d, fec_crash, strlen(fec_crash));
    CHECK(d.dirty == 1u && strcmp(d.mpss_crash, fec_crash) == 0);
    /* Overlong crash reason truncates cleanly to QCOM_SDX70_DIAG_CRASH_MAX - 1 */
    char long_crash[320];
    memset(long_crash, 'C', sizeof(long_crash));
    long_crash[2] = '\x7f';
    qcom_sdx70_diag_record_mpss_crash(&d, long_crash, sizeof(long_crash));
    CHECK(d.dirty == 1u && strlen(d.mpss_crash) == QCOM_SDX70_DIAG_CRASH_MAX - 1u);
    CHECK(d.mpss_crash[2] == '?');
    /* NULL / empty clears string cleanly */
    qcom_sdx70_diag_record_mpss_crash(&d, NULL, 0u);
    CHECK(d.dirty == 1u && d.mpss_crash[0] == '\0');

    /* Link & SMP2P snapshot dirty tracking + freestanding summary formatting */
    d.dirty = 0u;
    qcom_sdx70_diag_set_link(&d, 0x80000000u, 0u, 1u, 64u, -2, 123u, 45u, 6u, 0x7u, 3u);
    CHECK(d.dirty == 1u);
    d.dirty = 0u;
    qcom_sdx70_diag_set_link(&d, 0x80000000u, 0u, 1u, 64u, -2, 123u, 45u, 6u, 0x7u, 3u);
    CHECK(d.dirty == 0u);
    char link_buf[160];
    qcom_sdx70_diag_format_link(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "slave=0x80000000 glink=0/1 txq=64/-2 rx=123 tx=45 drop=6") == 0);
    qcom_sdx70_diag_format_smp2p(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "val=0x7 chg=3") == 0);
    /* Tiny buffer safely truncates and NUL-terminates without overflow */
    char tiny[12];
    qcom_sdx70_diag_format_link(&d, tiny, sizeof(tiny));
    CHECK(strlen(tiny) == sizeof(tiny) - 1u && strcmp(tiny, "slave=0x800") == 0);
    /* INT32_MIN formatting is UBSan-clean */
    qcom_sdx70_diag_set_link(&d, 0u, 1u, 0u, 0u, INT32_MIN, 0u, 0u, 0u, 0u, 0u);
    qcom_sdx70_diag_format_link(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "slave=0x0 glink=1/0 txq=0/-2147483648 rx=0 tx=0 drop=0") == 0);

    /* WAN, SMMU, and IPA HW telemetry formatting & dirty tracking */
    d.dirty = 0u;
    qcom_sdx70_diag_set_wan(&d, 5u, 0u, 12u, 3u, 0x10u, 0x20u, 0u, 0u);
    CHECK(d.dirty == 1u);
    d.dirty = 0u;
    qcom_sdx70_diag_set_wan(&d, 5u, 0u, 12u, 3u, 0x10u, 0x20u, 0u, 0u);
    CHECK(d.dirty == 0u);
    qcom_sdx70_diag_format_wan(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "st=5 err=0 rx=12 tx=3 gsi=0x10/0x20") == 0);
    qcom_sdx70_diag_set_wan(&d, 1u, 5u, 0u, 0u, 0u, 0u, 0x1c38u, 0x0u);
    qcom_sdx70_diag_format_wan(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "st=1 err=5 rx=0 tx=0 gsi=0x0/0x0 reg=0x1c38:0x0") == 0);

    d.dirty = 0u;
    qcom_sdx70_diag_set_smmu(&d, 1, 0u, 0u, 0u, 0u, 0u, -1, 0u, 0u, 0u);
    CHECK(d.dirty == 1u);
    qcom_sdx70_diag_format_smmu(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "b=1 fsr=0x0 syn=0x0 far=0x0 f=0 uc=miss") == 0);
    qcom_sdx70_diag_set_smmu(&d, 2, 0x40000002u, 0x11u, 0x12u, 0x3456789au, 3u, 7, 0x800004a2u, 0x10000u, 2u);
    qcom_sdx70_diag_format_smmu(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "b=2 fsr=0x40000002 syn=0x11 far=0x123456789a f=3 uc=7/0x800004a2/0x10000x2") == 0);

    d.dirty = 0u;
    qcom_sdx70_diag_set_ipa_hw(&d, 1u, 3u, 0u, 0u, 0u, 0u);
    CHECK(d.dirty == 1u);
    qcom_sdx70_diag_format_ipa_hw(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "in=0x1 out=0x3 irq=na gsi=na") == 0);
    qcom_sdx70_diag_set_ipa_hw(&d, 1u, 3u, 3u, 0x1u, 0x4u, 0x80u);
    qcom_sdx70_diag_format_ipa_hw(&d, link_buf, sizeof(link_buf));
    CHECK(strcmp(link_buf, "in=0x1 out=0x3 irq=0x1 gsi=0x4/0x80") == 0);

#ifdef __cplusplus
    /* End-to-end QMI UIM 0x2f TLV 0x10 wire decode -> msCards (MsWaiting) -> QcomSdx70Diag snapshot:
     * Card 0 present, unbound gw0=0xffff, 2 apps: USIM (type=2, state=1 DETECTED, pin1=2) + ISIM (type=5, state=1)
     * Card 1 absent. Ensures unbound app0/app1 are visible in diagnostics while zero AID bytes are retained. */
    uint8_t sdu[128] = {};
    sdu[0] = 2u; sdu[1] = 9u; sdu[2] = 0u; sdu[3] = 0x2fu; sdu[4] = 0u;
    uint32_t w = 7u;
    const uint8_t ok_res[4] = { 0, 0, 0, 0 };
    w += cbd_tlv(sdu + w, sizeof(sdu) - w, 0x02u, ok_res, 4u);

    uint8_t tlv10[96] = {};
    unsigned t = 0u;
    /* gw0=0xffff, c1x0=0xffff, gw1=0xffff, c1x1=0xffff */
    for (unsigned i = 0; i < 8u; ++i) tlv10[t++] = 0xffu;
    tlv10[t++] = 2u; /* 2 logical cards */
    /* Card 0: present=1, upin_state=0, upin_retries=3, upuk_retries=10, err=0, num_apps=2 */
    tlv10[t++] = 1u; tlv10[t++] = 0u; tlv10[t++] = 3u; tlv10[t++] = 10u; tlv10[t++] = 0u; tlv10[t++] = 2u;
    /* App 0: USIM(2), DETECTED(1), perso(0,0,0,0), aid_len=7, aid, univ_pin=0, pin1_state=2, retries */
    tlv10[t++] = 2u; tlv10[t++] = 1u; t += 4u;
    tlv10[t++] = 7u;
    const uint8_t usim_aid[7] = { 0xa0, 0x00, 0x00, 0x00, 0x87, 0x10, 0x02 };
    memcpy(tlv10 + t, usim_aid, sizeof(usim_aid)); t += sizeof(usim_aid);
    tlv10[t++] = 0u; tlv10[t++] = 2u; t += 5u;
    /* App 1: ISIM(5), DETECTED(1), perso(0,0,0,0), aid_len=7, aid, univ_pin=0, pin1_state=0, retries */
    tlv10[t++] = 5u; tlv10[t++] = 1u; t += 4u;
    tlv10[t++] = 7u;
    const uint8_t isim_aid[7] = { 0xa0, 0x00, 0x00, 0x00, 0x87, 0x10, 0x04 };
    memcpy(tlv10 + t, isim_aid, sizeof(isim_aid)); t += sizeof(isim_aid);
    tlv10[t++] = 0u; tlv10[t++] = 0u; t += 5u;
    /* Card 1: absent=0, ..., num_apps=0 */
    tlv10[t++] = 0u; t += 5u;

    w += cbd_tlv(sdu + w, sizeof(sdu) - w, 0x10u, tlv10, t);
    cbd_wr16(sdu + 5u, w - 7u);

    uint32_t decoded[5] = {};
    CHECK(marble_radio_decode(1u, 9u, sdu, w, decoded) == 0);
    CHECK(decoded[0] == 2u && decoded[1] == 1u && decoded[2] == 0u && decoded[3] == 2u && decoded[4] == 0xffffu);

    QmStatus u = {};
    MarbleUsimView view = {};
    CHECK(marble_uim_view(sdu, w, &u, &view) == 1);
    CHECK(u.cards == 2u && view.count[0] == 1u && view.pin[0] == 2u && view.upin[0] == 0u);
    const MarbleSimCards mc = msCards(u);
    CHECK(mc.readyMask == 0u && mc.line[0].state == MsWaiting && mc.line[1].state == MsEmpty);

    struct QcomSdx70DiagCard cards[2];
    for (unsigned i = 0; i < 2u; ++i) {
        qcom_sdx70_diag_clear_card(&cards[i]);
        if (i < u.cards) {
            cards[i].card_state = (int32_t)u.card_state[i];
            cards[i].error_code = (int32_t)u.card_error[i];
            cards[i].num_apps = (int32_t)u.application_count[i];
            cards[i].upin_state = (int32_t)view.upin[i];
            if (view.count[i]) cards[i].pin1_state = (int32_t)view.pin[i];
            if (u.application_count[i] > 0u) {
                cards[i].app0_type = (int32_t)u.application_type[i][0];
                cards[i].app0_state = (int32_t)u.application_state[i][0];
            }
            if (u.application_count[i] > 1u) {
                cards[i].app1_type = (int32_t)u.application_type[i][1];
                cards[i].app1_state = (int32_t)u.application_state[i][1];
            }
        }
        cards[i].sim_state = (int32_t)mc.line[i].state;
        cards[i].sim_sub = (int32_t)mc.line[i].subscription;
    }
    d.dirty = 0u;
    qcom_sdx70_diag_set_uim(&d, u.cards, u.provisioning_index[0], u.provisioning_index[2],
                            u.provisioning_index[1], u.provisioning_index[3],
                            cards, 0u, 0u, 0u, 0u, mc.readyMask);
    CHECK(d.dirty == 1u && d.uim_valid == 1u && d.num_cards == 2u);
    CHECK(d.gw0_idx == 0xffffu && d.gw1_idx == 0xffffu);
    CHECK(d.card[0].card_state == 1 && d.card[0].error_code == 0 && d.card[0].num_apps == 2);
    CHECK(d.card[0].app0_type == 2 && d.card[0].app0_state == 1 && d.card[0].pin1_state == 2);
    CHECK(d.card[0].app1_type == 5 && d.card[0].app1_state == 1);
    CHECK(d.card[0].sim_state == MsWaiting && d.card[0].sim_sub == 0);
    CHECK(d.card[1].card_state == 0 && d.card[1].num_apps == 0 && d.card[1].app0_type == -1 && d.card[1].sim_state == MsEmpty);

    /* Ensure repeating the exact same UIM snapshot does not re-dirty */
    d.dirty = 0u;
    qcom_sdx70_diag_set_uim(&d, u.cards, u.provisioning_index[0], u.provisioning_index[2],
                            u.provisioning_index[1], u.provisioning_index[3],
                            cards, 0u, 0u, 0u, 0u, mc.readyMask);
    CHECK(d.dirty == 0u);
#endif

    if (!failures) printf("PASS Sdx70Diag Zero-PII Snapshot (UIM 0x2f, Slots, Skip Reason, TFTP Misses)\n");
}

#ifdef __cplusplus
/* Minimal isolated harness to exercise the real MarbleReinsert.inc state machine. */
namespace mr_test_harness {
static const uint32_t kRadioPort = 0x4000u;
static const uint32_t QCOM_QRTR_DATA = 1u;
static uint32_t gNowMs = 0u;
static uint32_t gRemoteNode = 0u;
static uint64_t xiguaEpoch = 1ull;
static uint32_t gTxCount = 0u;
static struct { uint32_t node, port; uint16_t txn; bool waiting; } radioPeers[4] = {};
static volatile int32_t native_xigua_sim_slots[40] = {};
static volatile int32_t native_xigua_nas2[4] = {};
static volatile int32_t native_xigua_nas_routes[2][4] = {};
static volatile int32_t native_xigua_uim[11] = {};
static volatile int32_t native_xigua_reinsert[20] = {};
static volatile int32_t native_radio_status[4][8] = {};
static struct QcomSdx70Diag gDiag;

static unsigned gEmittedCount = 0u;
static uint8_t gEmittedPkt[64] = {};
static unsigned gEmittedLen = 0u;
static uint32_t gEmittedDstPort = 0u;
static unsigned gQueryRadioCalls = 0u;
static unsigned gDiagPublishCalls = 0u;

static inline uint32_t mft_ms() { return gNowMs; }
static inline void syncDiagAndPublish(bool) { gDiagPublishCalls++; }
static inline void queryRadio(bool) { gQueryRadioCalls++; }
static inline int qrtrEmit(uint32_t, uint32_t, uint32_t, uint32_t dst_port,
                           const uint8_t *buf, uint32_t len)
{
    gEmittedCount++;
    gEmittedDstPort = dst_port;
    gEmittedLen = len;
    if (len <= sizeof(gEmittedPkt)) memcpy(gEmittedPkt, buf, len);
    return 0;
}
#define IOLog(...) do {} while (0)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#include "../commcenter/MarbleSimSlots.inc"
#pragma clang diagnostic pop
#include "../commcenter/MarbleReinsert.inc"
#undef IOLog

static void reset_env(uint32_t now_ms, int32_t dms_mode, int32_t dms_off, int32_t dms_hwr)
{
    gNowMs = now_ms;
    gRemoteNode = 0u;
    xiguaEpoch = 1ull;
    gTxCount = 0u;
    gEmittedCount = 0u;
    gEmittedLen = 0u;
    gEmittedDstPort = 0u;
    memset(gEmittedPkt, 0, sizeof(gEmittedPkt));
    gQueryRadioCalls = 0u;
    gDiagPublishCalls = 0u;
    memset(radioPeers, 0, sizeof(radioPeers));
    radioPeers[0] = { 0u, 100u, 1u, false };
    radioPeers[1] = { 0u, 101u, 1u, false };
    memset((void *)native_xigua_sim_slots, 0, sizeof(native_xigua_sim_slots));
    native_xigua_sim_slots[0] = 1;
    memset((void *)native_xigua_nas2, 0, sizeof(native_xigua_nas2));
    native_xigua_nas2[0] = 1;
    memset((void *)native_xigua_uim, 0, sizeof(native_xigua_uim));
    memset((void *)native_xigua_reinsert, 0, sizeof(native_xigua_reinsert));
    memset((void *)native_radio_status, 0, sizeof(native_radio_status));
    native_radio_status[0][0] = 1;
    native_radio_status[0][1] = 1;
    native_radio_status[0][2] = 0;
    native_radio_status[0][3] = dms_mode;
    native_radio_status[0][4] = dms_off;
    native_radio_status[0][5] = dms_hwr;
    qcom_sdx70_diag_init(&gDiag);
    ms = {};
    ms.node = 0u;
    ms.port = 101u;
    ms.epoch = xiguaEpoch;
    ms.sockets.count = 2u;
    ms.sockets.slot[0] = { 2u, 1u, 1u };
    ms.sockets.slot[1] = { 1u, 0u, 0u };
}

static void make_unbound_usim(QmStatus &u, MarbleUsimView &view, const uint8_t aid[7],
                              unsigned pin, unsigned upin, unsigned view_count, unsigned err)
{
    u = {};
    u.cards = 2u;
    for (unsigned i = 0; i < 4u; ++i) u.provisioning_index[i] = 0xffffu;
    u.card_state[0] = 1u;
    u.card_error[0] = (uint8_t)err;
    u.application_count[0] = 1u;
    u.application_type[0][0] = 2u;
    u.application_state[0][0] = 1u;
    u.card_state[1] = 0u;
    ms.cards = msCards(u);
    view = {};
    view.count[0] = (uint8_t)view_count;
    view.aid[0] = aid;
    view.len[0] = 7u;
    view.pin[0] = (uint8_t)pin;
    view.upin[0] = (uint8_t)upin;
}
} /* namespace mr_test_harness */
#endif

/* ------------------------------------------------------------------ 11. Cold-boot UIM 0x38 & CommCenterUimRecovery */
static void test_uim_coldboot_provisioning_and_recovery(void)
{
    /* 1. Pure policy checks (C11 & C++17) */
    volatile int32_t dms_offline[8] = { 1, 1, 0, 3, -1, -1, 0, 0 };
    volatile int32_t dms_offline_zero[8] = { 1, 1, 0, 3, 0, 0, 0, 0 };
    volatile int32_t dms_offline_reason[8] = { 1, 1, 0, 3, 2, -1, 0, 0 };
    volatile int32_t dms_offline_hwr[8] = { 1, 1, 0, 3, -1, 1, 0, 0 };
    volatile int32_t dms_online[8] = { 1, 1, 0, 0, -1, -1, 0, 0 };
    volatile int32_t dms_online_hwr[8] = { 1, 1, 0, 0, -1, 1, 0, 0 };
    volatile int32_t dms_lpm[8] = { 1, 1, 0, 1, -1, -1, 0, 0 };
    volatile int32_t dms_shutting[8] = { 1, 1, 0, 5, -1, -1, 0, 0 };
    volatile int32_t dms_none[8] = { 0, 0, 0, 3, -1, -1, 0, 0 };
    volatile int32_t dms_err[8] = { 1, 1, 1, 3, -1, -1, 0, 0 };

    CHECK(mr_dms_allows_provisioning(dms_offline) == 1);
    CHECK(mr_dms_allows_provisioning(dms_offline_zero) == 1);
    CHECK(mr_dms_allows_provisioning(dms_online) == 1);
    CHECK(mr_dms_allows_provisioning(dms_offline_reason) == 0);
    CHECK(mr_dms_allows_provisioning(dms_offline_hwr) == 0);
    CHECK(mr_dms_allows_provisioning(dms_online_hwr) == 0);
    CHECK(mr_dms_allows_provisioning(dms_lpm) == 0);
    CHECK(mr_dms_allows_provisioning(dms_shutting) == 0);
    CHECK(mr_dms_allows_provisioning(dms_none) == 0);
    CHECK(mr_dms_allows_provisioning(dms_err) == 0);

    CHECK(mr_pin_safe(0u) == 1 && mr_pin_safe(2u) == 1 && mr_pin_safe(3u) == 1);
    CHECK(mr_pin_safe(1u) == 0 && mr_pin_safe(4u) == 0 && mr_pin_safe(5u) == 0);

    CHECK(mr_slot_eligible(0, 0, 0, 1000u, 0u) == 1);       /* cold boot */
    CHECK(mr_slot_eligible(0, 0, 1, 1000u, 0u) == 0);       /* already attempted */
    CHECK(mr_slot_eligible(1, 0, 0, 1000u, 0u) == 0);       /* already healthy */
    CHECK(mr_slot_eligible(0, 1, 0, 1000u, 31000u) == 1);   /* hot-swap in window */
    CHECK(mr_slot_eligible(0, 1, 0, 31000u, 31000u) == 0);  /* hot-swap expired */
    CHECK(mr_slot_eligible(0, 1, 0, 1000u, 0u) == 0);       /* hot-swap unarmed */
    CHECK(mr_slot_eligible(0, 1, 1, 1000u, 31000u) == 0);   /* hot-swap attempted */
    CHECK(mr_slot_eligible(0, 1, 0, 0xfffffff0u, 0x1000u) == 1); /* wraparound */

    /* 2. QMI UIM 0x0038 encode/decode */
    const uint8_t aid[7] = { 0xa0, 0x00, 0x00, 0x00, 0x87, 0x10, 0x02 };
    uint8_t req[MR_REQ_MAX_LEN];
    CHECK(mr_encode_change_provisioning(0x1234u, 2u, aid, 7u, req) == 0u);
    CHECK(mr_encode_change_provisioning(0x1234u, 0u, aid, 4u, req) == 0u);
    CHECK(mr_encode_change_provisioning(0x1234u, 0u, aid, 33u, req) == 0u);
    CHECK(mr_encode_change_provisioning(0x1234u, 0u, NULL, 7u, req) == 0u);
    unsigned req_len = mr_encode_change_provisioning(0x1234u, 0u, aid, 7u, req);
    CHECK(req_len == 24u);
    CHECK(req[0] == 0u && req[1] == 0x34u && req[2] == 0x12u && req[3] == 0x38u && req[4] == 0u);
    CHECK(req[5] == 17u && req[6] == 0u);
    CHECK(req[7] == 0x01u && req[8] == 2u && req[9] == 0u && req[10] == 0u && req[11] == 1u);
    CHECK(req[12] == 0x10u && req[13] == 9u && req[14] == 0u && req[15] == 1u && req[16] == 7u);
    CHECK(memcmp(req + 17, aid, 7u) == 0);
    /* Slot 1 -> Secondary GW (session_type=2, slot_id=2) */
    CHECK(mr_encode_change_provisioning(0x8f01u, 1u, aid, 7u, req) == 24u);
    CHECK(req[10] == 2u && req[15] == 2u);

    const uint8_t rsp_ok[14] = { 2, 0x34, 0x12, 0x38, 0, 7, 0, 2, 4, 0, 0, 0, 0, 0 };
    const uint8_t rsp_err[14] = { 2, 0x34, 0x12, 0x38, 0, 7, 0, 2, 4, 0, 1, 0, 0x03, 0 };
    const uint8_t rsp_opt[18] = { 2, 0x34, 0x12, 0x38, 0, 11, 0, 2, 4, 0, 0, 0, 0, 0, 0x10, 1, 0, 1 };
    const uint8_t rsp_bad[14] = { 2, 0x34, 0x12, 0x38, 0, 7, 0, 2, 4, 0, 1, 0, 0, 0 };
    CHECK(mr_decode_change_provisioning_reply(0x1234u, rsp_ok, sizeof(rsp_ok)) == 0);
    CHECK(mr_decode_change_provisioning_reply(0x1234u, rsp_err, sizeof(rsp_err)) == 3);
    CHECK(mr_decode_change_provisioning_reply(0x1234u, rsp_opt, sizeof(rsp_opt)) == 0);
    CHECK(mr_decode_change_provisioning_reply(0x1234u, rsp_bad, sizeof(rsp_bad)) == -1);
    CHECK(mr_decode_change_provisioning_reply(0x9999u, rsp_ok, sizeof(rsp_ok)) == -2);

    /* 3. Sdx70Diag uim_prov fields */
    struct QcomSdx70Diag d;
    qcom_sdx70_diag_init(&d);
    CHECK(d.uim_prov_tx == 0u && d.uim_prov_rx == 0u && d.uim_prov_slot == 0 &&
          d.uim_prov_mode == -1 && d.uim_prov_rc == -1);
    qcom_sdx70_diag_record_uim_prov_tx(&d, 1u, 3, -115);
    CHECK(d.dirty == 1u && d.uim_prov_tx == 1u && d.uim_prov_rx == 0u &&
          d.uim_prov_slot == 1 && d.uim_prov_mode == 3 && d.uim_prov_rc == -115);
    d.dirty = 0u;
    qcom_sdx70_diag_record_uim_prov_result(&d, 1u, -60, 0); /* timeout: no rx bump */
    CHECK(d.dirty == 1u && d.uim_prov_rx == 0u && d.uim_prov_rc == -60);
    d.dirty = 0u;
    qcom_sdx70_diag_record_uim_prov_result(&d, 1u, 0, 1); /* reply ok */
    CHECK(d.dirty == 1u && d.uim_prov_rx == 1u && d.uim_prov_rc == 0);

#ifdef __cplusplus
    /* 4. CommCenterUimRecovery: bb_uim_decode_dual, bb_uim_extract_card_states, bb_uim_recovery_encode */
    {
        /* Dual-slot extended TLV (gw count=2, c1x count=2, slots=2):
         * Slot 0: present, gw0=0xffff, 2 apps (ISIM app0 + USIM app1 DETECTED)
         * Slot 1: present, gw1=0x0100, 1 app (USIM app0 READY) */
        uint8_t ext[128] = {};
        unsigned at = 0u;
        ext[at++] = 2u; ext[at++] = 0xffu; ext[at++] = 0xffu; ext[at++] = 0x00u; ext[at++] = 0x01u;
        ext[at++] = 2u; ext[at++] = 0xffu; ext[at++] = 0xffu; ext[at++] = 0xffu; ext[at++] = 0xffu;
        ext[at++] = 2u; /* 2 slots */
        /* Slot 0 */
        ext[at++] = 1u; ext[at++] = 0u; ext[at++] = 3u; ext[at++] = 10u; ext[at++] = 0u; ext[at++] = 2u;
        /* app0: USIM(2), DETECTED(1), aid0 (wrong aid) */
        const uint8_t aid_a[7] = { 0xa0, 0, 0, 0, 0x87, 0x10, 0x01 };
        const uint8_t aid_b[7] = { 0xa0, 0, 0, 0, 0x87, 0x10, 0x02 };
        ext[at++] = 2u; ext[at++] = 1u; at += 4u;
        ext[at++] = 7u; memcpy(ext + at, aid_a, 7u); at += 7u; at += 7u;
        /* app1: USIM(2), DETECTED(1), aid_b (expected aid!) */
        ext[at++] = 2u; ext[at++] = 1u; at += 4u;
        ext[at++] = 7u; memcpy(ext + at, aid_b, 7u); at += 7u; at += 7u;
        /* Slot 1 */
        ext[at++] = 1u; ext[at++] = 0u; ext[at++] = 3u; ext[at++] = 10u; ext[at++] = 0u; ext[at++] = 1u;
        ext[at++] = 2u; ext[at++] = 7u; at += 4u;
        ext[at++] = 7u; memcpy(ext + at, aid, 7u); at += 7u; at += 7u;

        uint8_t exp_aid[2][32] = {};
        uint8_t exp_len[2] = { 7u, 0u };
        memcpy(exp_aid[0], aid_b, 7u);
        UsimSlotBinding parsed[2];
        CHECK(bb_uim_decode_dual(ext, at, parsed, exp_aid, exp_len) == true);
        CHECK(parsed[0].present && !parsed[0].ready && parsed[0].unbound);
        CHECK(parsed[0].aid_bytes == 7u && memcmp(parsed[0].aid, aid_b, 7u) == 0);
        CHECK(parsed[1].present && parsed[1].ready && !parsed[1].unbound);
        CHECK(parsed[1].aid_bytes == 7u && memcmp(parsed[1].aid, aid, 7u) == 0);
        CHECK(bb_uim_decode_dual(ext, at - 1u, parsed) == false);

        /* Wrap in 0x32 indication TLV 0x12 and verify bb_uim_extract_card_states */
        uint8_t ind[160] = {};
        ind[0] = 4u; ind[1] = 1u; ind[2] = 0u; ind[3] = 0x32u; ind[4] = 0u;
        uint32_t iw = 7u + cbd_tlv(ind + 7u, sizeof(ind) - 7u, 0x12u, ext, at);
        cbd_wr16(ind + 5u, iw - 7u);
        uint8_t states[2] = {};
        unsigned scount = 0u;
        CHECK(bb_uim_extract_card_states(ind, iw, states, &scount) == true);
        CHECK(scount == 2u && states[0] == 1u && states[1] == 1u);

        /* bb_uim_recovery_encode matches 0x0038 with txn 0x8f00 / 0x8f01 */
        UimSlotRecovery st = {};
        memcpy(st.aid, aid_b, 7u);
        st.aid_bytes = 7u;
        uint8_t rec_req[MR_REQ_MAX_LEN];
        CHECK(bb_uim_recovery_encode(0u, st, rec_req) == 24u);
        CHECK(rec_req[1] == 0x00u && rec_req[2] == 0x8fu && rec_req[3] == 0x38u && rec_req[10] == 0u && rec_req[15] == 1u);
        CHECK(bb_uim_recovery_encode(1u, st, rec_req) == 24u);
        CHECK(rec_req[1] == 0x01u && rec_req[2] == 0x8fu && rec_req[3] == 0x38u && rec_req[10] == 2u && rec_req[15] == 2u);
    }

    /* 5. End-to-end MarbleReinsert.inc: cold boot OFFLINE (3) -> settle -> single 0x38 -> reply rc=0 */
    {
        using namespace mr_test_harness;
        reset_env(1000u, 3, -1, -1);
        QmStatus u = {}; MarbleUsimView view = {};
        make_unbound_usim(u, view, aid, 0u, 0u, 1u, 0u);
        mrSample(u, view);
        CHECK(gEmittedCount == 0u && ms.recovery.slot[0].since == 1000u);
        gNowMs = 3499u;
        mrSample(u, view);
        CHECK(gEmittedCount == 0u);
        gNowMs = 3500u;
        mrSample(u, view);
        CHECK(gEmittedCount == 1u && gEmittedDstPort == 101u && gEmittedLen == 24u);
        CHECK(gEmittedPkt[0] == 0u && gEmittedPkt[3] == 0x38u && gEmittedPkt[10] == 0u && gEmittedPkt[15] == 1u);
        CHECK(memcmp(gEmittedPkt + 17, aid, 7u) == 0);
        CHECK(ms.recovery.slot[0].attempted == true && ms.recovery.inflight == 1u);
        CHECK(gDiag.uim_prov_tx == 1u && gDiag.uim_prov_mode == 3 && gDiag.uim_prov_slot == 1 &&
              gDiag.uim_prov_rc == -EINPROGRESS);
        /* Subsequent samples must NOT resend (capped at 1 attempt) */
        gNowMs = 6000u;
        mrSample(u, view);
        CHECK(gEmittedCount == 1u);
        /* Deliver valid rc=0 reply */
        const uint8_t ok[14] = { 2, gEmittedPkt[1], gEmittedPkt[2], 0x38, 0, 7, 0, 2, 4, 0, 0, 0, 0, 0 };
        mrReply(0u, 101u, ok, sizeof(ok));
        CHECK(ms.recovery.inflight == 0u && native_xigua_reinsert[6] == 0 && native_xigua_reinsert[8] == 1);
        CHECK(gDiag.uim_prov_rx == 1u && gDiag.uim_prov_rc == 0 && ms.recovery.fastUntil != 0u);
        /* Verify mrPoll() triggers fast-scan queryRadio(true) right after mrReply() */
        mrPoll();
        CHECK(gQueryRadioCalls == 1u);
    }

    /* 5b. End-to-end MarbleReinsert.inc: mrPoll() timeout records -ETIMEDOUT without bumping rx */
    {
        using namespace mr_test_harness;
        reset_env(1000u, 3, -1, -1);
        QmStatus u = {}; MarbleUsimView view = {};
        make_unbound_usim(u, view, aid, 0u, 0u, 1u, 0u);
        mrSample(u, view);
        gNowMs = 3500u;
        mrSample(u, view);
        CHECK(ms.recovery.inflight == 1u && gDiag.uim_prov_tx == 1u && gDiag.uim_prov_rx == 0u);
        gNowMs = 7500u;
        mrPoll();
        CHECK(ms.recovery.inflight == 0u && native_xigua_reinsert[6] == -ETIMEDOUT);
        CHECK(gDiag.uim_prov_rx == 0u && gDiag.uim_prov_rc == -ETIMEDOUT && gDiag.uim_prov_slot == 1);
    }

    /* 6. End-to-end MarbleReinsert.inc: hot-swap reinsert still works identically */
    {
        using namespace mr_test_harness;
        reset_env(1000u, 0, -1, -1);
        ms.recovery.slot[0] = { true, false, false, 0u, 0u };
        ms.sockets.slot[0] = { 1u, 0u, 0u };
        mrPhysical();
        CHECK(ms.recovery.slot[0].removed == true && ms.recovery.slot[0].healthy == false);
        gNowMs = 2000u;
        ms.sockets.slot[0] = { 2u, 1u, 1u };
        QmStatus u = {}; MarbleUsimView view = {};
        make_unbound_usim(u, view, aid, 0u, 0u, 1u, 0u);
        mrPhysical();
        CHECK(ms.recovery.slot[0].until == 32000u);
        mrSample(u, view);
        CHECK(gEmittedCount == 0u);
        gNowMs = 4600u;
        mrSample(u, view);
        CHECK(gEmittedCount == 1u && gEmittedPkt[3] == 0x38u && gDiag.uim_prov_mode == 0);
        const uint8_t ok[14] = { 2, gEmittedPkt[1], gEmittedPkt[2], 0x38, 0, 7, 0, 2, 4, 0, 0, 0, 0, 0 };
        mrReply(0u, 101u, ok, sizeof(ok));
        CHECK(ms.recovery.inflight == 0u && gDiag.uim_prov_rc == 0);
    }

    /* 7. End-to-end MarbleReinsert.inc: refusals (PIN, PUK, multi-app, error, hwr, off reason, LPM) */
    {
        using namespace mr_test_harness;
        struct RefusalCase { int32_t mode, off, hwr; unsigned pin, upin, vcount, err; };
        const RefusalCase cases[] = {
            { 3, -1, -1, 1u, 0u, 1u, 0u }, /* PIN-locked */
            { 3, -1, -1, 4u, 0u, 1u, 0u }, /* PUK-locked */
            { 3, -1, -1, 0u, 0u, 2u, 0u }, /* multi-app */
            { 3, -1, -1, 0u, 0u, 1u, 1u }, /* card error */
            { 3, -1,  1, 0u, 0u, 1u, 0u }, /* DMS hw_restricted */
            { 3,  1, -1, 0u, 0u, 1u, 0u }, /* DMS explicit offline reason */
            { 1, -1, -1, 0u, 0u, 1u, 0u }, /* DMS LPM */
        };
        for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
            const auto &c = cases[i];
            reset_env(1000u, c.mode, c.off, c.hwr);
            QmStatus u = {}; MarbleUsimView view = {};
            make_unbound_usim(u, view, aid, c.pin, c.upin, c.vcount, c.err);
            mrSample(u, view);
            gNowMs = 5000u;
            mrSample(u, view);
            CHECK(gEmittedCount == 0u && !ms.recovery.slot[0].attempted);
        }
    }
#endif

    if (!failures) printf("PASS UIM Cold-Boot 0x38 Provisioning, Policy Refusals & CommCenterUimRecovery\n");
}

#ifdef __cplusplus
/* Minimal isolated harness exercising the real ipa/QcomIpaWan.inc (mwOpen, mwProgram,
 * mwControl, mwPoll) with SM8550 IPA v5.5 HWIO readback masks and repeated 0x23 updates. */
namespace wan_test_harness {
#include "../commcenter/XiguaBasebandTx.h"
static constexpr uint32_t kFatal = 1u << 31;
static constexpr uint32_t kEvSend = 1u;

struct FakeMmio {
    uint32_t words[0x26000 / 4u];
    bool is_gsi;
};
struct FakeDmaOwner {
    uint8_t *buf;
    void *getBytesNoCopy() const { return buf; }
};
struct { FakeDmaOwner *owner; } ipaDma = {};

static FakeMmio ipaConfig = {}, ipaGsi = {};
static uint32_t gNowMs = 1000u;
static bool xiguaAdmitted = true, xiguaOwner = true, gBasebandConfigured = true;
static uint64_t xiguaEpoch = 1ull;
static uint32_t gSlave = 0u, gTxCount = 0u;
static volatile uint32_t native_xigua_wan[32] = {};
static volatile uint32_t native_xigua_timers[16] = {};
static volatile uint32_t native_xigua_data[24] = {};
static volatile int32_t native_xigua_uim[12] = {};
static volatile int32_t native_xigua_nas2[4] = {};
static volatile int32_t native_xigua_ingress[12] = {};
static volatile int32_t native_xigua_ims_excluded = 0;
static volatile int32_t native_ipa_dma[12] = {};
static volatile int32_t native_ipa_gsi[16] = {};
static volatile int32_t native_ipa_ap[16] = {};
static volatile int32_t native_ipa_publish[12] = {};
static volatile int32_t native_ipa_notify[12] = {};
static struct MarbleFilterCache ipaFilters = {};
static struct QcomGsiRing ipaRings[4] = {};
static struct { uint32_t node, port; } radioPeers[4] = {};
static struct { int sockets, cards; } ms = {};
static void (*gDataReceiver)(uint32_t, const uint8_t *, uint32_t, uint32_t) = nullptr;

namespace qcomIms {
struct Dispatch { explicit Dispatch(unsigned) {} };
struct FakeClient { unsigned current; };
struct FakePdp {
    unsigned slot_index, ip_family;
    bool accepted, indicated, failure, closing, completed;
    uint32_t requester_node;
    QmWdsSession wds;
};
static FakePdp imsdcm_pdp[2] = {};
static FakeClient client(unsigned) { return { 0u }; }
static uint64_t imsdcm_packet_epoch() { return 0ull; }
}

static inline bool msSecondaryOnly(int, int, const volatile int32_t *, int32_t) { return false; }
static inline uint32_t mft_ms() { return gNowMs; }
static inline void IOSleep(unsigned) {}
static inline void wake(uint32_t) {}
static inline void cleanToPoc(const void *, size_t) {}
static inline int observeIpaAp() { return native_ipa_ap[11] ? -EIO : 0; }

static inline uint32_t rd(const FakeMmio &m, uint32_t off)
{
    return (off < sizeof(m.words)) ? m.words[off / 4u] : 0u;
}
static inline void wr(FakeMmio &m, uint32_t off, uint32_t val)
{
    if (off >= sizeof(m.words)) return;
    if (!m.is_gsi && off >= QCOM_IPA_REG_ENDP_BASE) {
        const uint32_t sub = (off - QCOM_IPA_REG_ENDP_BASE) % QCOM_IPA_REG_ENDP_STRIDE;
        /* Emulate exact SM8550 IPA v5.5 HWIO writable masks (dump/ipa5.5/ipa_hwio.h):
         *   IPA_ENDP_STATUS_n (+0x40):        RMSK = 0x3ff
         *   IPA_ENDP_INIT_PROD_CFG_n (+0x6c): RMSK = 0xfffffff7 */
        if (sub == 0x40u) val &= 0x3ffu;
        else if (sub == QCOM_IPA_ENDP_INIT_PROD_CFG) val &= 0xfffffff7u;
    }
    m.words[off / 4u] = val;
    if (m.is_gsi) {
        if (off == QcomGsiChClear) {
            m.words[QcomGsiChIrq / 4u] &= ~val;
        } else if (off == QcomGsiChCmd && (val >> 24) == 1u) {
            const uint32_t ch = val & 0xffu;
            const uint32_t ctx = 0x14000u + ch * 128u;
            m.words[ctx / 4u] = (m.words[ctx / 4u] & ~(0xfu << 20)) | (2u << 20); /* STARTED */
            m.words[QcomGsiChIrq / 4u] |= (1u << ch);
        }
    }
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#include "../ipa/QcomIpaWan.inc"
#pragma clang diagnostic pop

static void init_env(uint8_t *arena_buf, FakeDmaOwner &dma_owner, bool timers_enabled)
{
    memset(&ipaConfig, 0, sizeof(ipaConfig));
    memset(&ipaGsi, 0, sizeof(ipaGsi));
    ipaGsi.is_gsi = true;
    memset(arena_buf, 0, MwArena);
    dma_owner.buf = arena_buf;
    ipaDma.owner = &dma_owner;
    baseband = {};
    xiguaAdmitted = true; xiguaOwner = true; gBasebandConfigured = true;
    xiguaEpoch = 1ull; gSlave = 0u; gTxCount = 0u; gNowMs = 1000u;
    memset((void *)native_xigua_wan, 0, sizeof(native_xigua_wan));
    memset((void *)native_xigua_timers, 0, sizeof(native_xigua_timers));
    memset((void *)native_xigua_data, 0, sizeof(native_xigua_data));
    memset((void *)native_xigua_uim, 0, sizeof(native_xigua_uim));
    memset((void *)native_ipa_dma, 0, sizeof(native_ipa_dma));
    memset((void *)native_ipa_gsi, 0, sizeof(native_ipa_gsi));
    memset((void *)native_ipa_ap, 0, sizeof(native_ipa_ap));
    memset((void *)native_ipa_publish, 0, sizeof(native_ipa_publish));
    memset((void *)native_ipa_notify, 0, sizeof(native_ipa_notify));
    memset(&ipaFilters, 0, sizeof(ipaFilters));

    native_xigua_wan[0] = 1u;
    native_xigua_timers[0] = timers_enabled ? 1u : 0u;
    native_xigua_timers[7] = timers_enabled ? 1u : 0u;
    native_xigua_uim[3] = 1;
    native_ipa_dma[6] = MwArena;
    native_ipa_gsi[0] = 3;
    native_ipa_ap[0] = 6;

    /* Valid WDA data format matching mwReady() */
    native_xigua_data[10] = 1u;
    native_xigua_data[12] = 0x1efu;
    native_xigua_data[4] = 2u; native_xigua_data[5] = 5u; native_xigua_data[6] = 5u;
    native_xigua_data[7] = 1u; native_xigua_data[8] = 2048u;
    native_xigua_data[13] = 2u; native_xigua_data[14] = 5u; native_xigua_data[15] = 5u;
    native_xigua_data[16] = 1u; native_xigua_data[17] = 2048u;
    native_xigua_data[18] = 1u; native_xigua_data[19] = 2048u;

    /* Gen 1 rules published and 0x24 acknowledged */
    ipaFilters.count = 1u;
    ipaFilters.generation = 1u;
    native_ipa_publish[0] = 1; native_ipa_publish[1] = 1; native_ipa_publish[2] = 0;
    native_ipa_publish[8] = 5; native_ipa_publish[9] = 4; native_ipa_publish[10] = 1;
    native_ipa_publish[11] = 0;
    native_ipa_notify[0] = 1; native_ipa_notify[1] = 1; native_ipa_notify[4] = 1;
    native_ipa_notify[6] = 0; native_ipa_notify[7] = 1;

    for (unsigned i = 0; i < 4u; ++i) {
        qcom_gsi_ring(&ipaRings[i], i, 32u, 32u, MwArena);
        const auto &r = ipaRings[i];
        ipaGsi.words[r.ch_context / 4u] = (1u << 20); /* ALLOCATED */
        ipaGsi.words[r.ev_context / 4u] = (1u << 20);
        ipaGsi.words[(r.ch_context + 8u) / 4u] = r.transfer[2];
        ipaGsi.words[(r.ev_context + 8u) / 4u] = r.completion[2];
        ipaGsi.words[(r.ev_context + 0x10u) / 4u] = r.completion[2];
        ipaGsi.words[(r.ch_context + 0x48u) / 4u] = qcom_gsi_qos(&r);
    }
    gDataReceiver = [](uint32_t, const uint8_t *, uint32_t, uint32_t) {};
}
} /* namespace wan_test_harness */

static void test_wan_open_and_second_filter_rule(void)
{
    uint8_t *arena_buf = (uint8_t *)calloc(1u, MwArena);
    CHECK(arena_buf != NULL);
    if (!arena_buf) return;
    wan_test_harness::FakeDmaOwner dma_owner = { arena_buf };

    /* 1. mwOpen() with sdx70-timers=1 writes 23 registers and satisfies marbleTransport() */
    {
        using namespace wan_test_harness;
        init_env(arena_buf, dma_owner, true);
        CHECK(mwControl() == true);
        mwPoll();
        CHECK(baseband.error == 0 && native_xigua_wan[1] == 5u && native_xigua_wan[2] == 0u);
        CHECK(native_xigua_wan[3] == 23u && native_xigua_wan[3] == mwExpectedRegCount(1));
        CHECK(native_xigua_timers[11] == 1u && native_xigua_wan[7] == 2u && native_xigua_wan[8] == 2u);
        CHECK(mwTransportReady(native_xigua_wan, native_xigua_timers) == 1);
        /* Verify SM8550 IPA v5.5 ep 2 ENDP_STATUS (+0x40) = 0x22d and ep 24 PROD_CFG (+0x6c) = 1 */
        const unsigned ep2 = QCOM_IPA_REG_ENDP_BASE + QCOM_IPA_REG_ENDP_STRIDE * QCOM_IPA_V55_EP_WAN_TX;
        const unsigned ep24 = QCOM_IPA_REG_ENDP_BASE + QCOM_IPA_REG_ENDP_STRIDE * QCOM_IPA_V55_EP_WAN_RX;
        CHECK(rd(ipaConfig, ep2 + 0x40u) == 0x22du);
        CHECK(rd(ipaConfig, ep24 + QCOM_IPA_ENDP_INIT_PROD_CFG) == QCOM_IPA_V55_TX_INSTANCE_DL);
        qcom_sdx70_wan_publication(1u);
        CHECK(baseband.published == true);

        /* 2. Simulate 2nd INSTALL_FILTER_RULE_REQ (0x23) from MPSS while WAN is active:
         *    (a) staged (gen=2, pub still gen=1, notify still gen=1)
         *    (b) published to Bank 1 (gen=2, pub=2, pub[8]=6, 0x24 txn=3 in flight)
         *    (c) 0x24 txn=3 acknowledged (notify[4]=2, notify[6]=0, notify[7]=1)
         *    mwControl() and mwPoll() MUST stay healthy across ALL three phases! */
        uint8_t req23[256];
        memset(req23, 0, sizeof(req23));
        struct ci_buf b = { req23, sizeof(req23), 0, 0 };
        ci_header(&b, CI_QMI_REQUEST, 12u, 0x23u);
        uint8_t rule_tlv[1 + MarbleRuleSize];
        memset(rule_tlv, 0, sizeof(rule_tlv));
        rule_tlv[0] = 1u;
        rule_tlv[1 + 0] = 1u; /* IPv6 */
        rule_tlv[1 + 4] = 0x02u;
        rule_tlv[1 + 8] = 1u;
        rule_tlv[1 + 9] = 17u; /* UDP */
        rule_tlv[1 + 158] = 1u;
        rule_tlv[1 + 159] = 4u;
        rule_tlv[1 + 168] = 0x77u;
        ci_u8(&b, 0x15u); ci_u16(&b, (uint16_t)sizeof(rule_tlv)); ci_put(&b, rule_tlv, sizeof(rule_tlv));
        const size_t req_len = ci_finish(&b);
        struct ci_msg m23;
        CHECK(ci_parse(req23, req_len, &m23) && marble_stage_filters(&ipaFilters, &m23) == 0);
        CHECK(ipaFilters.generation == 2u && native_ipa_publish[11] == 0);

        uint8_t rsp23[64];
        struct ci_msg mr;
        uint16_t qerr = 0xffffu;
        const size_t rsp_len = marble_filter_reply(&ipaFilters, m23.txn, rsp23, sizeof(rsp23));
        CHECK(rsp_len > 14u && ci_parse(rsp23, rsp_len, &mr) && ci_result(&mr, &qerr) == 0 && qerr == 0u);

        /* Phase (a): staged gen=2 before publish */
        gNowMs += 100u;
        CHECK(mwControl() == true);
        mwPoll();
        CHECK(baseband.error == 0 && native_xigua_wan[2] == 0u && baseband.published == true);

        /* Phase (b): published gen=2 (Bank 1, 6 cmds), 0x24 txn=3 sent and awaiting reply */
        native_ipa_publish[1] = 2; native_ipa_publish[8] = 6; native_ipa_publish[10] = 2;
        native_ipa_notify[1] = 2; native_ipa_notify[4] = 2; native_ipa_notify[6] = -3;
        gNowMs += 100u;
        CHECK(mwControl() == true);
        mwPoll();
        CHECK(baseband.error == 0 && native_xigua_wan[2] == 0u && baseband.published == true);

        /* Phase (c): 0x24 txn=3 acknowledged */
        uint8_t nrsp[32];
        const size_t nrsp_len = ci_success_rsp(nrsp, sizeof(nrsp), 3u, 0x24u);
        CHECK(marble_ipa_notify_reply_txn(nrsp, nrsp_len, 3u) == 0);
        native_ipa_notify[6] = 0; native_ipa_notify[7] = 1;
        gNowMs += 100u;
        CHECK(mwControl() == true);
        mwPoll();
        CHECK(baseband.error == 0 && native_xigua_wan[2] == 0u &&
              native_ipa_publish[11] == 0 && baseband.published == true);

        /* Negative check: real HW publish fault (native_ipa_publish[2] != 0) fails closed */
        native_ipa_publish[2] = -EIO;
        CHECK(mwControl() == false);
        mwPoll();
        CHECK(baseband.error == ENETDOWN && native_xigua_wan[2] == ENETDOWN && !baseband.published);
    }

    /* 3. mwOpen() with sdx70-timers=0 writes 19 registers and satisfies marbleTransport() */
    {
        using namespace wan_test_harness;
        init_env(arena_buf, dma_owner, false);
        CHECK(mwControl() == true);
        mwPoll();
        CHECK(baseband.error == 0 && native_xigua_wan[1] == 5u && native_xigua_wan[2] == 0u);
        CHECK(native_xigua_wan[3] == 19u && native_xigua_wan[3] == mwExpectedRegCount(0));
        CHECK(native_xigua_wan[7] == 2u && native_xigua_wan[8] == 2u);
        CHECK(mwTransportReady(native_xigua_wan, native_xigua_timers) == 1);
    }

    free(arena_buf);
    if (!failures) printf("PASS QcomIpaWan.inc mwOpen (timers=1->23, timers=0->19) & 2nd 0x23 Live Update\n");
}
#endif

/* ------------------------------------------------------------------ 11. TFTP RFC 2347/7440 + RFS compliance */
struct FakeTftpCtx {
    uint8_t file_data[128];
    uint32_t file_size;
    uint8_t wr_data[128];
    uint32_t wr_size;
    uint32_t wr_calls;
    uint32_t unlink_calls;
    char last_unlinked[64];
    int unlink_rc;
    uint8_t tx_pkt[256];
    uint32_t tx_len;
    uint32_t tx_local_port;
    uint32_t tx_count;
};

static int fake_tftp_stat(void *ctx, const char *rel, uint32_t *size_out)
{
    struct FakeTftpCtx *f = (struct FakeTftpCtx *)ctx;
    if (strcmp(rel, "image/test.bin") == 0) {
        *size_out = f->file_size;
        return 0;
    }
    return -2;
}

static int fake_tftp_read(void *ctx, const char *rel, uint32_t off,
                          void *dst, uint32_t len, uint32_t *read_out)
{
    struct FakeTftpCtx *f = (struct FakeTftpCtx *)ctx;
    if (strcmp(rel, "image/test.bin") != 0 || off > f->file_size) return -2;
    const uint32_t avail = f->file_size - off;
    const uint32_t take = len < avail ? len : avail;
    if (take > 0u) memcpy(dst, f->file_data + off, take);
    *read_out = take;
    return 0;
}

static int fake_tftp_write(void *ctx, const char *rel, uint32_t off,
                           const void *src, uint32_t len)
{
    struct FakeTftpCtx *f = (struct FakeTftpCtx *)ctx;
    (void)rel;
    if (!src) return -1;
    if (off + len > sizeof(f->wr_data)) return -1;
    if (len > 0u) memcpy(f->wr_data + off, src, len);
    if (off + len > f->wr_size || (off == 0u && len == 0u)) f->wr_size = off + len;
    f->wr_calls++;
    return 0;
}

static int fake_tftp_unlink(void *ctx, const char *rel)
{
    struct FakeTftpCtx *f = (struct FakeTftpCtx *)ctx;
    f->unlink_calls++;
    snprintf(f->last_unlinked, sizeof(f->last_unlinked), "%s", rel ? rel : "");
    return f->unlink_rc;
}

static int fake_tftp_send(void *ctx, uint32_t local_port, uint32_t dst_node,
                          uint32_t dst_port, const uint8_t *data, uint32_t len)
{
    struct FakeTftpCtx *f = (struct FakeTftpCtx *)ctx;
    (void)dst_node;
    (void)dst_port;
    f->tx_count++;
    f->tx_local_port = local_port;
    f->tx_len = len < sizeof(f->tx_pkt) ? len : (uint32_t)sizeof(f->tx_pkt);
    if (f->tx_len) memcpy(f->tx_pkt, data, f->tx_len);
    return 0;
}

static uint32_t tftp_append_str(uint8_t *buf, uint32_t off, const char *s)
{
    const size_t n = strlen(s) + 1u;
    memcpy(buf + off, s, n);
    return off + (uint32_t)n;
}

static int tftp_oack_has_key(const uint8_t *pkt, uint32_t len, const char *key, const char **val_out)
{
    if (len < 2u || pkt[0] != 0u || pkt[1] != QCOM_TFTP_OACK) return 0;
    uint32_t p = 2u;
    while (p < len) {
        const char *k = (const char *)(pkt + p);
        while (p < len && pkt[p] != 0u) p++;
        if (p >= len) return 0;
        p++;
        const char *v = (const char *)(pkt + p);
        while (p < len && pkt[p] != 0u) p++;
        if (p >= len) return 0;
        p++;
        if (strcmp(k, key) == 0) {
            if (val_out) *val_out = v;
            return 1;
        }
    }
    return 0;
}

static void test_tftp_rfs_protocol_compliance(void)
{
    struct FakeTftpCtx f;
    memset(&f, 0, sizeof(f));
    f.file_size = 64u;
    for (unsigned i = 0; i < f.file_size; ++i) f.file_data[i] = (uint8_t)(0x40u + i);

    struct qcom_sdx70_tftp_ops ops;
    memset(&ops, 0, sizeof(ops));
    ops.context = &f;
    ops.stat_file = fake_tftp_stat;
    ops.read_file = fake_tftp_read;
    ops.write_file = fake_tftp_write;
    ops.unlink_file = fake_tftp_unlink;

    struct qcom_tftp_state st;
    qcom_tftp_init(&st, &ops, fake_tftp_send, &f);

    uint8_t req[192];
    const char *val = NULL;

    /* 1. RRQ with ONLY tsize (case-insensitive): OACK MUST NOT include unsolicited blksize */
    uint32_t n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_RRQ;
    n = tftp_append_str(req, n, "/readonly/image/test.bin");
    n = tftp_append_str(req, n, "OCTET");
    n = tftp_append_str(req, n, "TSIZE");
    n = tftp_append_str(req, n, "0");
    n = tftp_append_str(req, n, "unknownopt");
    n = tftp_append_str(req, n, "abc");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5000u, req, n);
    CHECK(f.tx_len > 2u && f.tx_pkt[1] == QCOM_TFTP_OACK);
    CHECK(!tftp_oack_has_key(f.tx_pkt, f.tx_len, "blksize", NULL));
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "tsize", &val) && strcmp(val, "64") == 0);
    CHECK(!tftp_oack_has_key(f.tx_pkt, f.tx_len, "unknownopt", NULL));
    CHECK((st.opt_mask & QCOM_TFTP_OPT_TSIZE) != 0u && (st.opt_mask & QCOM_TFTP_OPT_BLKSIZE) == 0u);
    const uint8_t abort_err[5] = { 0, QCOM_TFTP_ERROR, 0, 0, 0 };
    qcom_tftp_receive(&st, f.tx_local_port, 0u, 5000u, abort_err, sizeof(abort_err));

    /* 2. RRQ with seek + rsize + timeout + timeoutms + tsize reads exact slice */
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_RRQ;
    n = tftp_append_str(req, n, "/readonly/image/test.bin");
    n = tftp_append_str(req, n, "octet");
    n = tftp_append_str(req, n, "seek");      n = tftp_append_str(req, n, "10");
    n = tftp_append_str(req, n, "rsize");     n = tftp_append_str(req, n, "12");
    n = tftp_append_str(req, n, "timeout");   n = tftp_append_str(req, n, "5");
    n = tftp_append_str(req, n, "TimeoutMS"); n = tftp_append_str(req, n, "250");
    n = tftp_append_str(req, n, "tsize");     n = tftp_append_str(req, n, "0");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5001u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_OACK);
    CHECK(!tftp_oack_has_key(f.tx_pkt, f.tx_len, "blksize", NULL));
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "seek", &val) && strcmp(val, "10") == 0);
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "rsize", &val) && strcmp(val, "12") == 0);
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "timeout", &val) && strcmp(val, "5") == 0);
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "timeoutms", &val) && strcmp(val, "250") == 0);
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "tsize", &val) && strcmp(val, "64") == 0);
    const uint32_t xfer_port = f.tx_local_port;
    const uint8_t ack0[4] = { 0, QCOM_TFTP_ACK, 0, 0 };
    qcom_tftp_receive(&st, xfer_port, 0u, 5001u, ack0, sizeof(ack0));
    CHECK(f.tx_pkt[1] == QCOM_TFTP_DATA && f.tx_pkt[3] == 1u && f.tx_len == 4u + 12u);
    CHECK(memcmp(f.tx_pkt + 4u, f.file_data + 10u, 12u) == 0);
    const uint8_t ack1[4] = { 0, QCOM_TFTP_ACK, 0, 1 };
    qcom_tftp_receive(&st, xfer_port, 0u, 5001u, ack1, sizeof(ack1));

    /* 3. WRQ + unlink: invokes unlink_file, sends OACK with unlink, no slot leak */
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_WRQ;
    n = tftp_append_str(req, n, "/readwrite/mcfg.tmp");
    n = tftp_append_str(req, n, "octet");
    n = tftp_append_str(req, n, "Unlink");
    n = tftp_append_str(req, n, "0");
    f.unlink_rc = 0;
    qcom_tftp_receive(&st, 0x4003u, 0u, 5002u, req, n);
    CHECK(f.unlink_calls == 1u && strcmp(f.last_unlinked, "mcfg.tmp") == 0);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_OACK);
    CHECK(!tftp_oack_has_key(f.tx_pkt, f.tx_len, "blksize", NULL));
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "unlink", &val) && strcmp(val, "0") == 0);
    CHECK(st.unlink_count == 1u && !st.slots[0].active);

    /* Unlink on missing file returns ERROR(1) */
    f.unlink_rc = -2;
    qcom_tftp_receive(&st, 0x4003u, 0u, 5003u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_ERROR && f.tx_pkt[3] == QCOM_TFTP_ERR_NOTFOUND);

    /* Unlink on /readonly/ path returns ERROR(2) */
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_WRQ;
    n = tftp_append_str(req, n, "/readonly/image/test.bin");
    n = tftp_append_str(req, n, "octet");
    n = tftp_append_str(req, n, "unlink");
    n = tftp_append_str(req, n, "0");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5004u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_ERROR && f.tx_pkt[3] == QCOM_TFTP_ERR_ACCESS);

    /* Unlink on RRQ returns ERROR(8) */
    req[1] = QCOM_TFTP_RRQ;
    qcom_tftp_receive(&st, 0x4003u, 0u, 5005u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_ERROR && f.tx_pkt[3] == QCOM_TFTP_ERR_OPTNEG);

    /* 4. WRQ with windowsize=8 echoes windowsize=1 (RFC 7440) and deduplicates retransmitted DATA */
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_WRQ;
    n = tftp_append_str(req, n, "/readwrite/mcfg.tmp");
    n = tftp_append_str(req, n, "octet");
    n = tftp_append_str(req, n, "blksize");    n = tftp_append_str(req, n, "8");
    n = tftp_append_str(req, n, "windowsize"); n = tftp_append_str(req, n, "8");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5006u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_OACK);
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "blksize", &val) && strcmp(val, "8") == 0);
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "windowsize", &val) && strcmp(val, "1") == 0);
    const uint32_t wr_port = f.tx_local_port;
    const uint8_t d1[12] = { 0, QCOM_TFTP_DATA, 0, 1, 'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H' };
    qcom_tftp_receive(&st, wr_port, 0u, 5006u, d1, sizeof(d1));
    CHECK(f.wr_calls == 1u && f.wr_size == 8u && f.tx_pkt[1] == QCOM_TFTP_ACK && f.tx_pkt[3] == 1u);
    /* Retransmit block 1: MUST re-ACK 1 without calling write_file again */
    qcom_tftp_receive(&st, wr_port, 0u, 5006u, d1, sizeof(d1));
    CHECK(f.wr_calls == 1u && f.wr_size == 8u && f.tx_pkt[1] == QCOM_TFTP_ACK && f.tx_pkt[3] == 1u);
    /* Final short block 2 */
    const uint8_t d2[7] = { 0, QCOM_TFTP_DATA, 0, 2, '1', '2', '3' };
    qcom_tftp_receive(&st, wr_port, 0u, 5006u, d2, sizeof(d2));
    CHECK(f.wr_calls == 2u && f.wr_size == 11u && memcmp(f.wr_data, "ABCDEFGH123", 11u) == 0);

    /* 5. WRQ with wsize=4 echoes wsize=1; out-of-sequence block returns ERROR(4) without corrupting offset */
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_WRQ;
    n = tftp_append_str(req, n, "/readwrite/mcfg.tmp");
    n = tftp_append_str(req, n, "octet");
    n = tftp_append_str(req, n, "wsize"); n = tftp_append_str(req, n, "4");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5007u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_OACK);
    CHECK(!tftp_oack_has_key(f.tx_pkt, f.tx_len, "blksize", NULL));
    CHECK(tftp_oack_has_key(f.tx_pkt, f.tx_len, "wsize", &val) && strcmp(val, "1") == 0);
    const uint32_t bad_port = f.tx_local_port;
    const uint8_t bad_d3[6] = { 0, QCOM_TFTP_DATA, 0, 3, 'X', 'Y' };
    qcom_tftp_receive(&st, bad_port, 0u, 5007u, bad_d3, sizeof(bad_d3));
    CHECK(f.wr_calls == 2u && f.tx_pkt[1] == QCOM_TFTP_ERROR && f.tx_pkt[3] == QCOM_TFTP_ERR_BADOP);

    /* 6. 0-byte WRQ invokes write_file(ctx, path, 0, non-null, 0) and ACKs block 1 */
    f.wr_calls = 0u;
    f.wr_size = 99u;
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_WRQ;
    n = tftp_append_str(req, n, "/readwrite/empty.tmp");
    n = tftp_append_str(req, n, "octet");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5008u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_ACK && f.tx_pkt[3] == 0u);
    const uint8_t d1_empty[4] = { 0, QCOM_TFTP_DATA, 0, 1 };
    qcom_tftp_receive(&st, f.tx_local_port, 0u, 5008u, d1_empty, sizeof(d1_empty));
    CHECK(f.wr_calls == 1u && f.wr_size == 0u && f.tx_pkt[1] == QCOM_TFTP_ACK && f.tx_pkt[3] == 1u);

    /* 7. Malformed option value returns ERROR(8) */
    n = 0u;
    req[n++] = 0u; req[n++] = QCOM_TFTP_RRQ;
    n = tftp_append_str(req, n, "/readonly/image/test.bin");
    n = tftp_append_str(req, n, "octet");
    n = tftp_append_str(req, n, "blksize"); n = tftp_append_str(req, n, "abc");
    qcom_tftp_receive(&st, 0x4003u, 0u, 5009u, req, n);
    CHECK(f.tx_pkt[1] == QCOM_TFTP_ERROR && f.tx_pkt[3] == QCOM_TFTP_ERR_OPTNEG);

    CHECK(st.rrq_count == 2u && st.wrq_count == 3u && st.unlink_count == 2u && st.errors == 5u);
    if (!failures) printf("PASS TFTP RFC 2347/7440 + RFS (unlink, rsize/seek, wsize=1, dedup, 0-byte)\n");
}

#ifdef __cplusplus
extern "C" {
volatile int32_t native_xigua_nas[16] = { 1 };
volatile int32_t native_xigua_nas2[16] = { 1 };
volatile int32_t native_xigua_nas_routes[2][12] = {};
volatile int32_t native_xigua_voice[40] = {};
volatile int32_t native_xigua_voice2[40] = {};
volatile uint32_t native_xigua_frames[12] = {};
}

/* Isolated harness exercising the real commcenter/MarbleNasBridge.inc
 * (+ MarbleNasState.inc + MarbleNasOwner.inc) and commcenter/MarbleCarrier.inc
 * (+ MarbleLineInfo.inc + MarbleSimState.inc) against live cold-boot flows. */
namespace carrier_nas_test_harness {
struct PushedFrame {
    uint32_t channel;
    uint32_t len;
    uint8_t data[512];
};
struct TxPacket {
    uint32_t local_port, node, port, len;
    uint8_t data[256];
};
struct FakeEsim { uint8_t freeze, route_failed; };

static struct cbq_bridge bb_qmux;
static XiguaBasebandControlContext bb_native_control;
static FakeEsim bb_esim;
static uint8_t bb_act_known;
static uint32_t bb_activations;
static uint8_t bb_out[4096];
static uint32_t gNowMs = 10000u;
static int gFakeLockStorage = 1;
static void *bb_lock = &gFakeLockStorage;
static bool gCellularVoice[2] = {};
static PushedFrame gPushed[64];
static unsigned gPushedCount = 0u;
static TxPacket gTx[32];
static unsigned gTxCount = 0u;

static inline uint32_t bb_now_ms() { return gNowMs; }
static inline void IOLockLock(void *) {}
static inline void IOLockUnlock(void *) {}
static inline void *IOMallocData(size_t sz) { return calloc(1u, sz); }
static inline bool mtCellularVoice(unsigned sub, uint32_t) { return sub < 2u && gCellularVoice[sub]; }
static void mnQueued(unsigned channel, uint8_t *frame, unsigned n);

static void bb_push(uint32_t channel, const uint8_t *data, uint32_t len)
{
    if (gPushedCount < 64u) {
        auto &f = gPushed[gPushedCount++];
        f.channel = channel;
        f.len = len <= sizeof(f.data) ? len : (uint32_t)sizeof(f.data);
        if (f.len) memcpy(f.data, data, f.len);
        if (channel == CBH_QMUX1 || channel == CBH_QMUX2)
            mnQueued(channel == CBH_QMUX2, f.data, f.len);
    }
}

static bool bb_queue_tx(uint32_t local_port, uint32_t node, uint32_t port, const uint8_t *data, uint32_t len)
{
    if (gTxCount >= 32u || !data || len > sizeof(gTx[0].data)) return false;
    auto &t = gTx[gTxCount++];
    t.local_port = local_port;
    t.node = node;
    t.port = port;
    t.len = len;
    memcpy(t.data, data, len);
    return true;
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#include "../commcenter/MarbleNasBridge.inc"
#include "../commcenter/MarbleCarrier.inc"
#pragma clang diagnostic pop

static void reset_env()
{
    cbq_init(&bb_qmux);
    bb_native_control = { 1ull, 0ull, 1u };
    bb_esim = {};
    bb_act_known = 0u;
    bb_activations = 0u;
    gNowMs = 10000u;
    gCellularVoice[0] = gCellularVoice[1] = false;
    gPushedCount = 0u;
    gTxCount = 0u;
    memset(gPushed, 0, sizeof(gPushed));
    memset(gTx, 0, sizeof(gTx));
    memset((void *)native_xigua_nas, 0, sizeof(native_xigua_nas));
    memset((void *)native_xigua_nas2, 0, sizeof(native_xigua_nas2));
    memset((void *)native_xigua_nas_routes, 0, sizeof(native_xigua_nas_routes));
    memset((void *)native_xigua_carrier, 0, sizeof(native_xigua_carrier));
    memset((void *)native_xigua_socket_cookie, 0, sizeof(native_xigua_socket_cookie));
    memset((void *)native_xigua_confirmed_empty, 0, sizeof(native_xigua_confirmed_empty));
    native_xigua_nas_starting = 0u;
    native_xigua_nas[0] = 1;
    native_xigua_nas2[0] = 1;
    CHECK(mnAllocate());
    memset(mnStorage, 0, sizeof(*mnStorage));
    mnStorage->relay_serial = kNasRelayBase;
    memset(mnGeneration, 0, sizeof(mnGeneration));
    memset(mnBindUnavailable, 0, sizeof(mnBindUnavailable));
    memset(mnInterest, 0, sizeof(mnInterest));
    memset(bb_nas_client_sub, 0, sizeof(bb_nas_client_sub));
    memset(mnPresentation, 0, sizeof(mnPresentation));
    bb_carrier_reset();
    cbq_server_new(&bb_qmux, kNasService, 1u, 0u, 200u);
    cbq_server_new(&bb_qmux, CBD_SVC_UIM, 1u, 0u, 201u);
}

static void release_env()
{
    if (mnStorage) {
        free(mnStorage);
        mnStorage = nullptr;
    }
}

static unsigned alloc_host_client(uint8_t channel, uint8_t service, uint8_t cid)
{
    for (unsigned i = 0; i < CBQ_MAX_CLIENTS; ++i) {
        if (!bb_qmux.client[i].used) {
            bb_qmux.client[i] = { 1u, channel, service, cid, (uint8_t)cbq_private_service(service), 0u };
            bb_qmux.generation[i]++;
            return i;
        }
    }
    return CBQ_MAX_CLIENTS;
}

static void setup_active_owner(unsigned sub, uint32_t route, uint64_t cookie)
{
    __atomic_store_n(native_xigua_socket_cookie + sub, cookie, __ATOMIC_RELEASE);
    __atomic_store_n(&native_xigua_nas_routes[sub][0], (int32_t)route, __ATOMIC_RELEASE);
    const int oslot = cbq_client_alloc(&bb_qmux, CBQ_INTERNAL, kNasService);
    CHECK(oslot >= 0);
    if (oslot < 0) return;
    auto &o = bb_nas_state.owners[sub];
    o = {};
    o.epoch = bb_native_control.epoch;
    o.route = route;
    o.owner_generation = bb_qmux.generation[oslot];
    qm_nas_init(&o.client, CBQ_PORT_BASE + (unsigned)oslot, 0u, 200u, o.epoch, sub);
    o.client.bound = true;
    o.registered = true;
    o.plmn_valid = true;
    o.plmn_mcc = 460u;
    o.plmn_mnc = 0u;
    o.opname_queried = true;
    o.due = gNowMs + kNasRefresh;
}
} /* namespace carrier_nas_test_harness */
#endif

/* ------------------------------------------------------------------ 12. Hex ICCID validation & NAS resume */
static void test_iccid_validation_and_carrier_nas_resume(void)
{
    /* 1. Pure C11/C++17 ITU-T E.118 + hex ICCID validation */
    const uint8_t ef_cmcc[CBD_ICCID_BYTES] = { 0x98, 0x68, 0x00, 0x0e, 0x71, 0x62, 0xaf, 0x30, 0x50, 0x61 };
    const uint8_t expect_cmcc[CBD_ICCID_BYTES] = { 0x89, 0x86, 0x00, 0xe0, 0x17, 0x26, 0xfa, 0x03, 0x05, 0x16 };
    const uint8_t ef_dec20[CBD_ICCID_BYTES] = { 0x98, 0x68, 0x10, 0x32, 0x54, 0x76, 0x98, 0x10, 0x32, 0x54 };
    const uint8_t ef_dec19[CBD_ICCID_BYTES] = { 0x98, 0x10, 0x14, 0x30, 0x12, 0x11, 0x81, 0x15, 0x70, 0xf2 };
    const uint8_t ef_dec18[CBD_ICCID_BYTES] = { 0x98, 0x44, 0x01, 0x21, 0x43, 0x65, 0x87, 0x09, 0x21, 0xff };
    uint8_t out[CBD_ICCID_BYTES];

    memset(out, 0xaa, sizeof(out));
    CHECK(cbd_iccid_from_ef(ef_cmcc, sizeof(ef_cmcc), out) == 1);
    CHECK(memcmp(out, expect_cmcc, sizeof(expect_cmcc)) == 0);
    CHECK(cbd_iccid_valid(out) == 1);

    CHECK(cbd_iccid_from_ef(ef_dec20, sizeof(ef_dec20), out) == 1);
    CHECK(out[0] == 0x89u && out[1] == 0x86u && out[2] == 0x01u && out[9] == 0x45u);
    CHECK(cbd_iccid_from_ef(ef_dec19, sizeof(ef_dec19), out) == 1);
    CHECK(out[0] == 0x89u && out[1] == 0x01u && out[2] == 0x41u && out[9] == 0x2fu);
    CHECK(cbd_iccid_from_ef(ef_dec18, sizeof(ef_dec18), out) == 1);
    CHECK(out[0] == 0x89u && out[1] == 0x44u && out[2] == 0x10u && out[9] == 0xffu);

    /* Reject invalid ICCIDs and keep caller buffer untouched */
    const uint8_t bad_cases[][CBD_ICCID_BYTES] = {
        { 0x89, 0x68, 0x00, 0x0e, 0x71, 0x62, 0xaf, 0x30, 0x50, 0x61 }, /* wrong MII (0x98 after swap) */
        { 0x00, 0x68, 0x00, 0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34 }, /* MII 0x00 */
        { 0x98, 0xa8, 0x00, 0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34 }, /* non-decimal lo in byte 1 (0x8a) */
        { 0x98, 0x6b, 0x00, 0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34 }, /* non-decimal hi in byte 1 (0xb6) */
        { 0x98, 0x68, 0xf0, 0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34 }, /* non-decimal lo in byte 2 (0x0f) */
        { 0x98, 0x68, 0x0e, 0x12, 0x34, 0x56, 0x78, 0x90, 0x12, 0x34 }, /* non-decimal hi in byte 2 (0xe0) */
        { 0x98, 0x68, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 }, /* all-0x00 tail */
        { 0x98, 0x68, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff }, /* all-0xff tail */
        { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 }, /* blank EF */
        { 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff }, /* erased EF */
    };
    const uint8_t sentinel[CBD_ICCID_BYTES] = { 0x5a, 0x5a, 0x5a, 0x5a, 0x5a, 0x5a, 0x5a, 0x5a, 0x5a, 0x5a };
    for (unsigned i = 0; i < sizeof(bad_cases) / sizeof(bad_cases[0]); ++i) {
        memcpy(out, sentinel, sizeof(out));
        CHECK(cbd_iccid_from_ef(bad_cases[i], CBD_ICCID_BYTES, out) == 0);
        CHECK(memcmp(out, sentinel, sizeof(out)) == 0);
    }
    CHECK(cbd_iccid_from_ef(ef_cmcc, 9u, out) == 0);
    CHECK(cbd_iccid_from_ef(ef_cmcc, 11u, out) == 0);
    CHECK(cbd_iccid_from_ef(NULL, CBD_ICCID_BYTES, out) == 0);
    CHECK(cbd_iccid_from_ef(ef_cmcc, CBD_ICCID_BYTES, NULL) == 0);
    CHECK(cbd_iccid_valid(NULL) == 0);

#ifdef __cplusplus
    /* 2. End-to-end real MarbleCarrier.inc + MarbleNasBridge.inc cold-boot recovery */
    {
        using namespace carrier_nas_test_harness;
        reset_env();

        /* Register BSP activation client on QMUX1 */
        const unsigned bsp_slot = alloc_host_client(0u, CBD_SVC_BSP, 1u);
        CHECK(bsp_slot < CBQ_MAX_CLIENTS);
        const cbq_result bsp_r = { CBQ_PRIVATE, 7u, 0u, 0u, CBQ_PORT_BASE + bsp_slot, 0u, CBD_SVC_BSP, 1u };
        mcRegister(CBH_QMUX1, bsp_r);
        CHECK(native_xigua_carrier[3] == 0u);

        /* Allocate 3 CommCenter NAS clients BEFORE route/owner/carrier are ready:
         * - nas_ev_slot  (cid 10): binds sub=0, registers all 5 NAS event TLVs
         * - nas_qry_slot (cid 11): binds sub=0, query-only (NEVER sends kNasRegisterEvents)
         * - nas_sub1_slot(cid 12): binds sub=1 (empty slot 2), query-only */
        const unsigned nas_ev_slot = alloc_host_client(0u, kNasService, 10u);
        const unsigned nas_qry_slot = alloc_host_client(0u, kNasService, 11u);
        const unsigned nas_sub1_slot = alloc_host_client(0u, kNasService, 12u);
        CHECK(nas_sub1_slot < CBQ_MAX_CLIENTS);

        const uint8_t bind0_sdu[11] = { 0, 1, 0, QmNasBind, 0, 4, 0, 1, 1, 0, 0 };
        const uint8_t bind1_sdu[11] = { 0, 1, 0, QmNasBind, 0, 4, 0, 1, 1, 0, 1 };
        const cbq_result r_ev_bind = { CBQ_TO_MODEM, sizeof(bind0_sdu), 0u, 200u, CBQ_PORT_BASE + nas_ev_slot, 0u, kNasService, 10u };
        const cbq_result r_qry_bind = { CBQ_TO_MODEM, sizeof(bind0_sdu), 0u, 200u, CBQ_PORT_BASE + nas_qry_slot, 0u, kNasService, 11u };
        const cbq_result r_sub1_bind = { CBQ_TO_MODEM, sizeof(bind1_sdu), 0u, 200u, CBQ_PORT_BASE + nas_sub1_slot, 0u, kNasService, 12u };
        CHECK(marbleNasHost(r_ev_bind, bind0_sdu) == true);
        CHECK(marbleNasHost(r_qry_bind, bind0_sdu) == true);
        CHECK(marbleNasHost(r_sub1_bind, bind1_sdu) == true);
        CHECK(mnBindUnavailable[nas_ev_slot] == true);
        CHECK(mnBindUnavailable[nas_qry_slot] == true);
        CHECK(mnBindUnavailable[nas_sub1_slot] == true);
        CHECK(mnInterest[nas_ev_slot].epoch == 1ull && mnInterest[nas_ev_slot].sub == 0u && mnInterest[nas_ev_slot].events == 0u);
        CHECK(mnInterest[nas_qry_slot].epoch == 1ull && mnInterest[nas_qry_slot].sub == 0u && mnInterest[nas_qry_slot].events == 0u);
        CHECK(mnInterest[nas_sub1_slot].epoch == 1ull && mnInterest[nas_sub1_slot].sub == 1u && mnInterest[nas_sub1_slot].events == 0u);

        /* Event subscriber sends kNasRegisterEvents (0x03) while unavailable */
        const uint8_t reg_sdu[27] = {
            0, 2, 0, kNasRegisterEvents, 0, 20, 0,
            kNasRegisterSignal, 1, 0, 1,
            kNasRegisterSystem, 1, 0, 1,
            kNasRegisterServing, 1, 0, 1,
            kNasRegisterOperatorName, 1, 0, 1,
            XIGUA_NAS_REG_IMS_PREF_TLV, 1, 0, 1
        };
        const cbq_result r_ev_reg = { CBQ_TO_MODEM, sizeof(reg_sdu), 0u, 200u, CBQ_PORT_BASE + nas_ev_slot, 0u, kNasService, 10u };
        CHECK(marbleNasHost(r_ev_reg, reg_sdu) == true);
        CHECK(mnInterest[nas_ev_slot].events == 0x1fu);

        /* Query-only client attempts QmNasSystemInfo (0x4d) while unavailable -> gets err 0x4a */
        const uint8_t sysinfo_req[7] = { 0, 3, 0, QmNasSystemInfo, 0, 0, 0 };
        const cbq_result r_qry_sys = { CBQ_TO_MODEM, sizeof(sysinfo_req), 0u, 200u, CBQ_PORT_BASE + nas_qry_slot, 0u, kNasService, 11u };
        gPushedCount = 0u;
        CHECK(marbleNasHost(r_qry_sys, sysinfo_req) == true);
        CHECK(gPushedCount == 1u && gPushed[0].data[5] == 11u &&
              cbd_error(gPushed[0].data + CBQ_HDR, gPushed[0].len - CBQ_HDR) == kNasInformationUnavailable);
        CHECK(mnInterest[nas_qry_slot].events == 0u);

        /* Bring up NAS owner[0] (5G NR registered, fresh 0x4e + 0x40 cached, no 0x51 signal yet) */
        const uint64_t cookie0 = (1ull << 32) | 0x101u;
        setup_active_owner(0u, 0x101u, cookie0);
        auto &o0 = bb_nas_state.owners[0];
        const uint8_t nr_sys_ind[13] = { 4, 1, 0, kNasSystemIndication, 0, 6, 0, 0x4c, 3, 0, 2, 0, 0 };
        memcpy(o0.system_indication, nr_sys_ind, sizeof(nr_sys_ind));
        o0.system_size = sizeof(nr_sys_ind);
        o0.system_time = gNowMs;
        o0.system_sequence = 1u;
        const uint8_t op_ind[15] = { 4, 1, 0, kNasOperatorNameIndication, 0, 8, 0, 0x12, 5, 0, 0, 0, 0, 'C', 'M' };
        memcpy(o0.operator_name_indication, op_ind, sizeof(op_ind));
        o0.operator_name_size = sizeof(op_ind);
        o0.operator_name_time = gNowMs;
        o0.operator_name_sequence = 1u;
        o0.signal_size = 0u; /* missing signal triggers signal_due refresh on resume */

        /* Before ICCID recovery (native_xigua_carrier[3] == 0), NAS clients remain gated */
        gPushedCount = 0u;
        marbleNasPoll();
        CHECK(mnBindUnavailable[nas_ev_slot] == true);
        CHECK(mnBindUnavailable[nas_qry_slot] == true);
        CHECK(mnBindUnavailable[nas_sub1_slot] == true);
        CHECK(gPushedCount == 0u);

        /* Invalid/erased ICCIDs in mcRecoverSlot() MUST be rejected */
        for (unsigned i = 0; i < sizeof(bad_cases) / sizeof(bad_cases[0]); ++i) {
            mcRecoverSlot(1ull, 0u, 0x101u, cookie0, bad_cases[i], false);
            CHECK(bb_iccid_known[0] == 0u && native_xigua_carrier[3] == 0u);
        }

        /* Real China Mobile hex ICCID unlocks bb_iccid_known[0], BSP 0xb00c, and native_xigua_carrier[3] */
        gPushedCount = 0u;
        mcRecoverSlot(1ull, 0u, 0x101u, cookie0, ef_cmcc, false);
        CHECK(bb_iccid_known[0] == 1u);
        CHECK(memcmp(bb_iccid[0], expect_cmcc, sizeof(expect_cmcc)) == 0);
        CHECK(bb_slot_prov_ready[0] == 1u);
        CHECK(native_xigua_carrier[3] == 1u);
        CHECK(gPushedCount == 1u && gPushed[0].data[4] == CBD_SVC_BSP);
        {
            const uint8_t *bsp_sdu = gPushed[0].data + CBQ_HDR;
            const uint32_t bsp_len = gPushed[0].len - CBQ_HDR;
            uint32_t flen = 0u;
            const uint8_t *t4f = cbd_find(bsp_sdu, bsp_len, 0x4fu, &flen);
            const uint8_t *t50 = cbd_find(bsp_sdu, bsp_len, 0x50u, &flen);
            const uint8_t *t42 = cbd_find(bsp_sdu, bsp_len, 0x42u, &flen);
            CHECK(t4f && *t4f == CBD_PROVISIONED);
            CHECK(t50 && *t50 == CBD_CARD_PROVISIONED);
            CHECK(t42 && flen == CBD_ICCID_BYTES && memcmp(t42, expect_cmcc, CBD_ICCID_BYTES) == 0);
        }

        /* Now marbleNasPoll() -> mnResumeEvents() unblocks BOTH event & query-only sub=0 clients */
        gPushedCount = 0u;
        gTxCount = 0u;
        marbleNasPoll();
        CHECK(mnBindUnavailable[nas_ev_slot] == false);
        CHECK(mnBindUnavailable[nas_qry_slot] == false);
        CHECK(mnBindUnavailable[nas_sub1_slot] == true); /* slot 2 still empty: no cross-SIM leak */

        /* Verify full host binding + event flags on event-subscribing client */
        const auto &h_ev = bb_nas_state.hosts[nas_ev_slot];
        CHECK(h_ev.sub == 0u && h_ev.explicit_bind == true &&
              h_ev.requests_logical_primary == true && h_ev.bound_secondary == false &&
              bb_nas_client_sub[nas_ev_slot] == 0u);
        CHECK(h_ev.subscribed == true && h_ev.signal_client == true && h_ev.signal_proxied == true &&
              h_ev.serving_subscribed == true && h_ev.operator_name_subscribed == true &&
              h_ev.ims_pref_subscribed == true);
        CHECK(o0.signal_due == true && o0.due == gNowMs);

        /* Verify immediate 0x4e + 0x40 delivery ONLY to event subscriber (cid 10), NOT cid 11 */
        bool saw_4e = false, saw_40 = false, saw_qry_unsolicited = false;
        for (unsigned i = 0; i < gPushedCount; ++i) {
            const uint8_t cid = gPushed[i].data[5];
            const uint16_t msg = cbd_rd16(gPushed[i].data + CBQ_HDR + 3u);
            if (cid == 10u && msg == kNasSystemIndication) saw_4e = true;
            if (cid == 10u && msg == kNasOperatorNameIndication) saw_40 = true;
            if (cid == 11u) saw_qry_unsolicited = true;
        }
        CHECK(saw_4e && saw_40 && !saw_qry_unsolicited);

        /* Verify query-only client (q.events == 0) has full binding restored and relays queries + 0x00a1 */
        const auto &h_qry = bb_nas_state.hosts[nas_qry_slot];
        CHECK(h_qry.sub == 0u && h_qry.explicit_bind == true &&
              h_qry.requests_logical_primary == true && h_qry.bound_secondary == false &&
              bb_nas_client_sub[nas_qry_slot] == 0u);
        CHECK(!h_qry.subscribed && !h_qry.signal_client && !h_qry.signal_proxied);
        gPushedCount = 0u;
        gTxCount = 0u;
        CHECK(marbleNasHost(r_qry_sys, sysinfo_req) == true);
        CHECK(gTxCount == 1u && cbd_rd16(gTx[0].data + 3u) == QmNasSystemInfo && gPushedCount == 0u);

        /* XIGUA_NAS_IMS_CALL_STATE (0x00a1) requires host.explicit_bind == true */
        const uint8_t call_state_req[25] = {
            0, 4, 0, (uint8_t)XIGUA_NAS_IMS_CALL_STATE, (uint8_t)(XIGUA_NAS_IMS_CALL_STATE >> 8), 18, 0,
            0x01, 4, 0, 1, 0, 0, 0,                   /* status=1 (start) */
            0x10, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0        /* call_type=1 (voice) */
        };
        const cbq_result r_qry_call = { CBQ_TO_MODEM, sizeof(call_state_req), 0u, 200u, CBQ_PORT_BASE + nas_qry_slot, 0u, kNasService, 11u };
        gTxCount = 0u;
        gPushedCount = 0u;
        CHECK(marbleNasHost(r_qry_call, call_state_req) == true);
        CHECK(gTxCount == 1u && cbd_rd16(gTx[0].data + 3u) == XIGUA_NAS_IMS_CALL_STATE && gPushedCount == 0u);

        /* Dual-SIM secondary (sub=1): verify query-only + system-subscriber resume & stale 0x4e refresh */
        const unsigned nas_sub1_ev_slot = alloc_host_client(0u, kNasService, 13u);
        CHECK(nas_sub1_ev_slot < CBQ_MAX_CLIENTS);
        const cbq_result r_sub1_ev_bind = { CBQ_TO_MODEM, sizeof(bind1_sdu), 0u, 200u, CBQ_PORT_BASE + nas_sub1_ev_slot, 0u, kNasService, 13u };
        const uint8_t reg_sys_only[11] = { 0, 2, 0, kNasRegisterEvents, 0, 4, 0, kNasRegisterSystem, 1, 0, 1 };
        const cbq_result r_sub1_ev_reg = { CBQ_TO_MODEM, sizeof(reg_sys_only), 0u, 200u, CBQ_PORT_BASE + nas_sub1_ev_slot, 0u, kNasService, 13u };
        CHECK(marbleNasHost(r_sub1_ev_bind, bind1_sdu) == true);
        CHECK(marbleNasHost(r_sub1_ev_reg, reg_sys_only) == true);
        CHECK(mnBindUnavailable[nas_sub1_ev_slot] == true && mnInterest[nas_sub1_ev_slot].events == 2u);

        const uint64_t cookie1 = (1ull << 32) | 0x202u;
        setup_active_owner(1u, 0x202u, cookie1);
        bb_nas_state.owners[1].system_size = 0u; /* absent cached 0x4e -> must schedule immediate 0x4d */
        mcRecoverSlot(1ull, 1u, 0x202u, cookie1, ef_dec19, false);
        CHECK((native_xigua_carrier[3] & 2u) != 0u);
        marbleNasPoll();
        CHECK(mnBindUnavailable[nas_sub1_slot] == false);
        CHECK(mnBindUnavailable[nas_sub1_ev_slot] == false);
        const auto &h_s1 = bb_nas_state.hosts[nas_sub1_slot];
        CHECK(h_s1.sub == 1u && h_s1.explicit_bind == true &&
              h_s1.requests_logical_primary == false && h_s1.bound_secondary == true &&
              bb_nas_client_sub[nas_sub1_slot] == 1u);
        CHECK(bb_nas_state.hosts[nas_sub1_ev_slot].subscribed == true);
        CHECK(bb_nas_state.owners[1].due == gNowMs);

        /* Verify bb_sim_request()/bb_sim_answer() path accepts hex EF_ICCID + EF_IMSI & rejects blank */
        const unsigned uim_slot = alloc_host_client(0u, CBD_SVC_UIM, 20u);
        CHECK(uim_slot < CBQ_MAX_CLIENTS);
        const uint8_t uim_iccid_req[18] = {
            0, 7, 0, CBD_UIM_READ_TRANSPARENT, 0, 11, 0,
            0x01, 2, 0, 0, 0,                 /* Primary GW session */
            0x02, 3, 0, 0xe2, 0x2f, 0         /* EF_ICCID 0x2fe2 */
        };
        const uint8_t uim_imsi_req[18] = {
            0, 8, 0, CBD_UIM_READ_TRANSPARENT, 0, 11, 0,
            0x01, 2, 0, 0, 0,                 /* Primary GW session */
            0x02, 3, 0, 0x07, 0x6f, 0         /* EF_IMSI 0x6f07 */
        };
        const cbq_result r_uim_iccid = { CBQ_TO_MODEM, sizeof(uim_iccid_req), 0u, 201u, CBQ_PORT_BASE + uim_slot, 0u, CBD_SVC_UIM, 20u };
        const cbq_result r_uim_imsi = { CBQ_TO_MODEM, sizeof(uim_imsi_req), 0u, 201u, CBQ_PORT_BASE + uim_slot, 0u, CBD_SVC_UIM, 20u };
        mcForget(0u);
        bb_sim_request(r_uim_iccid, uim_iccid_req);
        uint8_t uim_iccid_rsp[29] = { 2, 7, 0, CBD_UIM_READ_TRANSPARENT, 0, 22, 0, 2, 4, 0, 0, 0, 0, 0, 0x11, 12, 0, 10, 0 };
        /* First feed blank/all-0xff tail -> must be rejected */
        memcpy(uim_iccid_rsp + 19, bad_cases[7], CBD_ICCID_BYTES);
        bb_sim_answer(r_uim_iccid, uim_iccid_rsp, sizeof(uim_iccid_rsp));
        CHECK(bb_iccid_known[0] == 0u);
        /* Next feed real China Mobile hex EF_ICCID + EF_IMSI -> emits 0xb00c with 0x42 + 0x43 */
        bb_sim_request(r_uim_iccid, uim_iccid_req);
        memcpy(uim_iccid_rsp + 19, ef_cmcc, CBD_ICCID_BYTES);
        bb_sim_answer(r_uim_iccid, uim_iccid_rsp, sizeof(uim_iccid_rsp));
        CHECK(bb_iccid_known[0] == 1u && bb_slot_prov_ready[0] == 1u &&
              memcmp(bb_iccid[0], expect_cmcc, CBD_ICCID_BYTES) == 0);
        const uint8_t ef_imsi[9] = { 8, 0x49, 0x06, 0x00, 0x21, 0x43, 0x65, 0x87, 0x99 };
        uint8_t uim_imsi_rsp[28] = { 2, 8, 0, CBD_UIM_READ_TRANSPARENT, 0, 21, 0, 2, 4, 0, 0, 0, 0, 0, 0x11, 11, 0, 9, 0 };
        memcpy(uim_imsi_rsp + 19, ef_imsi, sizeof(ef_imsi));
        gPushedCount = 0u;
        bb_sim_request(r_uim_imsi, uim_imsi_req);
        bb_sim_answer(r_uim_imsi, uim_imsi_rsp, sizeof(uim_imsi_rsp));
        CHECK(bb_imsi_known[0] == 1u && gPushedCount == 1u && gPushed[0].data[4] == CBD_SVC_BSP);
        {
            const uint8_t *bsp_sdu = gPushed[0].data + CBQ_HDR;
            const uint32_t bsp_len = gPushed[0].len - CBQ_HDR;
            uint32_t flen = 0u;
            const uint8_t *t42 = cbd_find(bsp_sdu, bsp_len, 0x42u, &flen);
            CHECK(t42 && flen == CBD_ICCID_BYTES && memcmp(t42, expect_cmcc, CBD_ICCID_BYTES) == 0);
            const uint8_t *t43 = cbd_find(bsp_sdu, bsp_len, 0x43u, &flen);
            CHECK(t43 && flen == CBD_IMSI_BYTES && t43[0] == 0x46u && t43[1] == 0x00u && t43[2] == 0x01u);
        }

        release_env();
    }
#endif

    if (!failures) printf("PASS Hex ICCID Validation (ITU-T E.118 + CMCC), mcRecoverSlot & mnResumeEvents (Events + Query-Only + 0x00a1 + Dual-SIM)\n");
}

/* ------------------------------------------------------------------ 19. PR #23: DEL_CLIENT Wire Format, Guaranteed Delivery & Non-HoL Flow-Aware TX Queue */
struct Pr23CapturedPkt {
    uint32_t src_port_arg;
    uint32_t dst_node_arg;
    uint32_t dst_port_arg;
    uint32_t len;
    uint8_t  raw[128];
};
struct Pr23LinkCtx {
    struct Pr23CapturedPkt pkts[128];
    uint32_t count;
    int busy;
};

static uint32_t pr23_rd32(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void pr23_wr32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}

static int pr23_fake_link_send(void *ctx, uint32_t src_port, uint32_t dst_node, uint32_t dst_port,
                               const void *data, uint32_t len)
{
    struct Pr23LinkCtx *lc = (struct Pr23LinkCtx *)ctx;
    if (lc->busy) return QRTR_SEND_LINK_BUSY;
    if (lc->count < 128u) {
        struct Pr23CapturedPkt *cap = &lc->pkts[lc->count++];
        cap->src_port_arg = src_port;
        cap->dst_node_arg = dst_node;
        cap->dst_port_arg = dst_port;
        cap->len = len;
        uint32_t copy_len = len < sizeof(cap->raw) ? len : (uint32_t)sizeof(cap->raw);
        memcpy(cap->raw, data, copy_len);
    }
    return 0;
}

static void pr23_flush_txq(QcomSdx70TxQueue *txq, struct qrtr_state *qrtr, QcomSdx70TxEntry *scratch)
{
    QcomSdx70TxDest skipped[QCOM_SDX70_TX_QUEUE_SLOTS];
    uint32_t skipped_count = 0u;
    for (uint32_t iter = 0u; iter < QCOM_SDX70_TX_QUEUE_SLOTS * 2u; iter++) {
        uint32_t pick_pos = 0u;
        if (!qcom_sdx70_txq_pick_runnable(txq, qrtr, skipped, &skipped_count,
                                          QCOM_SDX70_TX_QUEUE_SLOTS, &pick_pos, scratch))
            break;
        const int rc = (scratch->type == QRTR_TYPE_DATA)
            ? qrtr_send_data(qrtr, scratch->local, scratch->node, scratch->port, scratch->data, scratch->len)
            : qrtr_send_from(qrtr, scratch->local, scratch->node, scratch->port, scratch->type, scratch->data, scratch->len);
        if (rc == 0) {
            CHECK(qcom_sdx70_txq_remove_seq(txq, pick_pos, scratch->seq) == 1);
        } else if (rc == QRTR_SEND_FLOW_BLOCKED && scratch->type == QRTR_TYPE_DATA) {
            qcom_sdx70_txq_dest_add(skipped, &skipped_count, QCOM_SDX70_TX_QUEUE_SLOTS,
                                    scratch->node, scratch->port);
        } else {
            break;
        }
    }
    for (uint32_t i = 0u; i < skipped_count; i++)
        qrtr_flow_note_blocked(qrtr, skipped[i].node, skipped[i].port);
}

static void test_qrtr_del_client_and_non_hol_txq(void)
{
    /* ---- Fix 1A: QRTR_TYPE_DEL_CLIENT wire format & qrtr_node_enqueue broadcast rewrite ---- */
    struct Pr23LinkCtx lc;
    memset(&lc, 0, sizeof(lc));
    struct qrtr_state *q = (struct qrtr_state *)calloc(1u, sizeof(*q));
    CHECK(q != NULL);
    qrtr_init(q, QRTR_LOCAL_NODE, pr23_fake_link_send, NULL, &lc);

    /* Send initial HELLO (remote_node_known == 0 -> stays QRTR_NODE_BCAST) */
    uint8_t hello_body[QRTR_CTRL_LEN];
    memset(hello_body, 0, sizeof(hello_body));
    pr23_wr32(hello_body + 0, QRTR_TYPE_HELLO);
    pr23_wr32(hello_body + 4, QRTR_LOCAL_NODE);
    pr23_wr32(hello_body + 8, QRTR_PORT_CTRL);
    CHECK(qrtr_send(q, QRTR_NODE_BCAST, QRTR_PORT_CTRL, QRTR_TYPE_HELLO, hello_body, sizeof(hello_body)) == 0);
    CHECK(lc.count == 1u && pr23_rd32(lc.pkts[0].raw + 24) == QRTR_NODE_BCAST);

    /* DEL_CLIENT before peer HELLO: src_port == local_port, dst_node == BCAST, zeroed body[12..19] */
    CHECK(qrtr_send_del_client(q, 0x4012u) == 0);
    CHECK(lc.count == 2u);
    CHECK(lc.pkts[1].src_port_arg == 0x4012u);
    CHECK(lc.pkts[1].dst_node_arg == QRTR_NODE_BCAST);
    CHECK(lc.pkts[1].dst_port_arg == QRTR_PORT_CTRL);
    CHECK(pr23_rd32(lc.pkts[1].raw + 4) == QRTR_TYPE_DEL_CLIENT);
    CHECK(pr23_rd32(lc.pkts[1].raw + 8) == QRTR_LOCAL_NODE);
    CHECK(pr23_rd32(lc.pkts[1].raw + 12) == 0x4012u);
    CHECK(pr23_rd32(lc.pkts[1].raw + 20) == QRTR_CTRL_LEN);
    CHECK(pr23_rd32(lc.pkts[1].raw + 24) == QRTR_NODE_BCAST);
    CHECK(pr23_rd32(lc.pkts[1].raw + 28) == QRTR_PORT_CTRL);
    CHECK(pr23_rd32(lc.pkts[1].raw + 32) == QRTR_TYPE_DEL_CLIENT);
    CHECK(pr23_rd32(lc.pkts[1].raw + 36) == QRTR_LOCAL_NODE);
    CHECK(pr23_rd32(lc.pkts[1].raw + 40) == 0x4012u);
    CHECK(pr23_rd32(lc.pkts[1].raw + 44) == 0u && pr23_rd32(lc.pkts[1].raw + 48) == 0u);

    /* Receive peer HELLO from MPSS node 0 -> remote_node_known = 1, remote_node = 0 */
    uint8_t mpss_hello[QRTR_HDR_LEN + QRTR_CTRL_LEN];
    memset(mpss_hello, 0, sizeof(mpss_hello));
    pr23_wr32(mpss_hello + 0, QRTR_PROTO_VER_1);
    pr23_wr32(mpss_hello + 4, QRTR_TYPE_HELLO);
    pr23_wr32(mpss_hello + 8, 0u);
    pr23_wr32(mpss_hello + 12, QRTR_PORT_CTRL);
    pr23_wr32(mpss_hello + 20, QRTR_CTRL_LEN);
    pr23_wr32(mpss_hello + 24, QRTR_NODE_BCAST);
    pr23_wr32(mpss_hello + 28, QRTR_PORT_CTRL);
    pr23_wr32(mpss_hello + 32, QRTR_TYPE_HELLO);
    qrtr_receive(q, mpss_hello, sizeof(mpss_hello));
    CHECK(q->remote_node_known == 1u && q->remote_node == 0u);

    /* DEL_CLIENT after peer HELLO: src_port == 0x4015, dst_node == 0 (MPSS), dst_port == QRTR_PORT_CTRL */
    lc.count = 0u;
    CHECK(qrtr_send_del_client(q, 0x4015u) == 0);
    CHECK(lc.count == 1u);
    CHECK(lc.pkts[0].src_port_arg == 0x4015u);
    CHECK(lc.pkts[0].dst_node_arg == 0u);
    CHECK(lc.pkts[0].dst_port_arg == QRTR_PORT_CTRL);
    CHECK(pr23_rd32(lc.pkts[0].raw + 4) == QRTR_TYPE_DEL_CLIENT);
    CHECK(pr23_rd32(lc.pkts[0].raw + 12) == 0x4015u);
    CHECK(pr23_rd32(lc.pkts[0].raw + 24) == 0u);
    CHECK(pr23_rd32(lc.pkts[0].raw + 28) == QRTR_PORT_CTRL);
    CHECK(pr23_rd32(lc.pkts[0].raw + 32) == QRTR_TYPE_DEL_CLIENT);
    CHECK(pr23_rd32(lc.pkts[0].raw + 36) == QRTR_LOCAL_NODE);
    CHECK(pr23_rd32(lc.pkts[0].raw + 40) == 0x4015u);
    CHECK(pr23_rd32(lc.pkts[0].raw + 44) == 0u && pr23_rd32(lc.pkts[0].raw + 48) == 0u);

    /* qrtr_send_from() rewrites QRTR_NODE_BCAST -> remote_node (0) for any control packet targeting QRTR_PORT_CTRL,
     * while preserving explicit non-broadcast dst_node (e.g. peer_node = 5). */
    lc.count = 0u;
    uint8_t ctrl_body[QRTR_CTRL_LEN];
    memset(ctrl_body, 0, sizeof(ctrl_body));
    pr23_wr32(ctrl_body + 0, QRTR_TYPE_DEL_CLIENT);
    pr23_wr32(ctrl_body + 4, QRTR_LOCAL_NODE);
    pr23_wr32(ctrl_body + 8, 0x4020u);
    CHECK(qrtr_send_from(q, 0x4020u, QRTR_NODE_BCAST, QRTR_PORT_CTRL, QRTR_TYPE_DEL_CLIENT, ctrl_body, sizeof(ctrl_body)) == 0);
    CHECK(lc.count == 1u && lc.pkts[0].dst_node_arg == 0u && pr23_rd32(lc.pkts[0].raw + 24) == 0u);
    CHECK(qrtr_send_lookup_to(q, 5u, 0u, 0u, 0u) == 0);
    CHECK(lc.count == 2u && lc.pkts[1].dst_node_arg == 5u && pr23_rd32(lc.pkts[1].raw + 24) == 5u);

    /* ---- Fix 1B: Guaranteed DEL_CLIENT delivery via cbq_peek_release / cbq_complete_release ---- */
    struct cbq_bridge b;
    cbq_init(&b);
    CHECK(cbq_server_new(&b, 2u, 1u, 0u, 42u) == 1);
    const int s0 = cbq_client_alloc(&b, 0u, 2u);
    const int s1 = cbq_client_alloc(&b, 0u, 2u);
    const int s2 = cbq_client_alloc(&b, 0u, 2u);
    CHECK(s0 == 0 && s1 == 1 && s2 == 2);
    cbq_client_free(&b, (unsigned)s0);
    cbq_client_free(&b, (unsigned)s1);
    cbq_client_free(&b, (unsigned)s2);
    /* Released slots must stay reserved while release_pending == 1 */
    const int s3 = cbq_client_alloc(&b, 0u, 2u);
    CHECK(s3 == 3);
    /* Peek returns ports in order WITHOUT clearing release_pending */
    const uint32_t p0 = cbq_peek_release(&b, 0u);
    const uint32_t p1 = cbq_peek_release(&b, (p0 - CBQ_PORT_BASE) + 1u);
    const uint32_t p2 = cbq_peek_release(&b, (p1 - CBQ_PORT_BASE) + 1u);
    const uint32_t p3 = cbq_peek_release(&b, (p2 - CBQ_PORT_BASE) + 1u);
    CHECK(p0 == CBQ_PORT_BASE + 0u && p1 == CBQ_PORT_BASE + 1u && p2 == CBQ_PORT_BASE + 2u && p3 == 0u);
    /* Simulate EAGAIN on p0: nothing completed -> all 3 remain pending */
    CHECK(b.client[0].release_pending == 1u && b.client[1].release_pending == 1u && b.client[2].release_pending == 1u);
    /* Simulate success on p0, EAGAIN on p1 -> only p0 cleared, p1 & p2 stay pending */
    cbq_complete_release(&b, p0);
    CHECK(b.client[0].release_pending == 0u && b.client[1].release_pending == 1u && b.client[2].release_pending == 1u);
    CHECK(cbq_peek_release(&b, 0u) == CBQ_PORT_BASE + 1u);
    /* Now slot 0 is reusable while slots 1 & 2 stay protected */
    CHECK(cbq_client_alloc(&b, 0u, 2u) == 0);
    cbq_complete_release(&b, p1);
    cbq_complete_release(&b, p2);
    CHECK(cbq_peek_release(&b, 0u) == 0u);

    /* ---- Fix 2: Non-HoL flow-aware TX queue, per-dest cap, idle-safe worker wait, RESUME_TX ---- */
    QcomSdx70TxEntry *pool = (QcomSdx70TxEntry *)calloc(QCOM_SDX70_TX_QUEUE_SLOTS, sizeof(*pool));
    QcomSdx70TxEntry *scratch = (QcomSdx70TxEntry *)calloc(1u, sizeof(*scratch));
    CHECK(pool != NULL && scratch != NULL);
    QcomSdx70TxQueue txq;
    qcom_sdx70_txq_init(&txq, pool);

    /* Saturate destination (node 0, port 65) to QRTR_TX_FLOW_HIGH (10) */
    lc.count = 0u;
    q->dropped = 0u;
    q->flow_blocked = 0u;
    uint8_t dummy_qmi[8] = { 0, 1, 0, 0x20, 0, 1, 0, 0 };
    for (uint32_t i = 0u; i < QRTR_TX_FLOW_HIGH; i++) {
        dummy_qmi[1] = (uint8_t)(i + 1u);
        CHECK(qrtr_send_data(q, 0x4010u, 0u, 65u, dummy_qmi, sizeof(dummy_qmi)) == 0);
    }
    CHECK(qrtr_flow_pending(q, 0u, 65u) == QRTR_TX_FLOW_HIGH);
    CHECK(qrtr_flow_blocked(q, 0u, 65u) == 1);
    /* Packet 5 (index 4) must have set confirm_rx == 1 */
    CHECK(lc.count == QRTR_TX_FLOW_HIGH && pr23_rd32(lc.pkts[QRTR_TX_FLOW_LOW - 1u].raw + 16) == 1u);
    /* Direct send while credit-high must return QRTR_SEND_FLOW_BLOCKED and NOT increment q->dropped */
    CHECK(qrtr_send_data(q, 0x4010u, 0u, 65u, dummy_qmi, sizeof(dummy_qmi)) == QRTR_SEND_FLOW_BLOCKED);
    CHECK(q->dropped == 0u && q->flow_blocked == 1u);

    /* Queue 8 DATA packets to blocked (0, 65); 9th must fail with QCOM_SDX70_TXQ_DEST_FULL (cap = 8) */
    for (uint32_t i = 0u; i < QCOM_SDX70_TX_PER_DEST_MAX; i++) {
        dummy_qmi[7] = (uint8_t)(0xa0u + i);
        CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4010u, 0u, 65u, dummy_qmi, sizeof(dummy_qmi)) == QCOM_SDX70_TXQ_OK);
    }
    CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4010u, 0u, 65u, dummy_qmi, sizeof(dummy_qmi)) == QCOM_SDX70_TXQ_DEST_FULL);
    CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4010u, 0u, 42u, dummy_qmi, QCOM_SDX70_TX_PAYLOAD_MAX + 1u) == QCOM_SDX70_TXQ_EMSGSIZE);

    /* Queue DMS (0, 42), UIM (0, 43), and DEL_CLIENT BEHIND the 8 blocked (0, 65) packets */
    uint8_t dms_pkt[8] = { 0, 0x11, 0, 0x2d, 0, 1, 0, 0x55 };
    uint8_t uim_pkt[8] = { 0, 0x22, 0, 0x2f, 0, 1, 0, 0x66 };
    uint8_t del_pkt[QRTR_CTRL_LEN];
    memset(del_pkt, 0, sizeof(del_pkt));
    pr23_wr32(del_pkt + 0, QRTR_TYPE_DEL_CLIENT);
    pr23_wr32(del_pkt + 4, QRTR_LOCAL_NODE);
    pr23_wr32(del_pkt + 8, 0x4099u);
    CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4011u, 0u, 42u, dms_pkt, sizeof(dms_pkt)) == QCOM_SDX70_TXQ_OK);
    CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4012u, 0u, 43u, uim_pkt, sizeof(uim_pkt)) == QCOM_SDX70_TXQ_OK);
    CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DEL_CLIENT, 0x4099u, QRTR_NODE_BCAST, QRTR_PORT_CTRL, del_pkt, sizeof(del_pkt)) == QCOM_SDX70_TXQ_OK);
    CHECK(txq.count == QCOM_SDX70_TX_PER_DEST_MAX + 3u);
    CHECK(qcom_sdx70_txq_runnable_count(&txq, q) == 3u);

    /* Non-HoL flush must deliver DMS, UIM, and DEL_CLIENT immediately past blocked (0, 65) */
    lc.count = 0u;
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == 3u);
    CHECK(lc.pkts[0].dst_port_arg == 42u && lc.pkts[0].raw[QRTR_HDR_LEN + 7u] == 0x55u);
    CHECK(lc.pkts[1].dst_port_arg == 43u && lc.pkts[1].raw[QRTR_HDR_LEN + 7u] == 0x66u);
    CHECK(lc.pkts[2].src_port_arg == 0x4099u && lc.pkts[2].dst_node_arg == 0u && lc.pkts[2].dst_port_arg == QRTR_PORT_CTRL);
    CHECK(pr23_rd32(lc.pkts[2].raw + 4) == QRTR_TYPE_DEL_CLIENT && pr23_rd32(lc.pkts[2].raw + 44) == 0u);
    /* All 8 blocked (0, 65) packets stay queued with 0 drops and 0 runnable entries */
    CHECK(txq.count == QCOM_SDX70_TX_PER_DEST_MAX);
    CHECK(q->dropped == 0u);
    CHECK(qcom_sdx70_txq_runnable_count(&txq, q) == 0u);

    /* Idle-safe worker wait: tx_pending = hasRunnableTx (0) must NOT busy-spin at 5 ms */
    QcomSdx70WorkerState ws;
    memset(&ws, 0, sizeof(ws));
    ws.glink_up = 1u;
    ws.tx_pending = qcom_sdx70_txq_runnable_count(&txq, q) ? 1u : 0u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_STEADY_MS);
    ws.wan_open = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_WAN_IDLE_MS);

    /* Same-destination strict FIFO when dynamically hitting high watermark mid-pass (port 70 at pending=9) */
    for (uint32_t i = 0u; i < QRTR_TX_FLOW_HIGH - 1u; i++) {
        CHECK(qrtr_send_data(q, 0x4020u, 0u, 70u, dummy_qmi, sizeof(dummy_qmi)) == 0);
    }
    CHECK(qrtr_flow_pending(q, 0u, 70u) == QRTR_TX_FLOW_HIGH - 1u);
    for (uint32_t i = 0u; i < 3u; i++) {
        dummy_qmi[7] = (uint8_t)(0xb0u + i);
        CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4020u, 0u, 70u, dummy_qmi, sizeof(dummy_qmi)) == QCOM_SDX70_TXQ_OK);
    }
    lc.count = 0u;
    pr23_flush_txq(&txq, q, scratch);
    /* Exactly packet 0xb0 sent (hitting pending=10); 0xb1 and 0xb2 remain queued in exact FIFO order */
    CHECK(lc.count == 1u && lc.pkts[0].dst_port_arg == 70u && lc.pkts[0].raw[QRTR_HDR_LEN + 7u] == 0xb0u);
    CHECK(qrtr_flow_blocked(q, 0u, 70u) == 1);
    CHECK(qcom_sdx70_txq_runnable_count(&txq, q) == 0u);

    /* GLINK link busy stops flush pass immediately, preserves runnable entry, and sets tx_pending = 1 */
    uint8_t dms_busy[8] = { 0, 0x33, 0, 0x2d, 0, 1, 0, 0x77 };
    CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4011u, 0u, 42u, dms_busy, sizeof(dms_busy)) == QCOM_SDX70_TXQ_OK);
    lc.busy = 1;
    lc.count = 0u;
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == 0u && qcom_sdx70_txq_runnable_count(&txq, q) == 1u);
    ws.tx_pending = 1u;
    CHECK(qcom_sdx70_worker_timeout_ms(&ws) == QCOM_SDX70_WAIT_PENDING_MS);
    lc.busy = 0;
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == 1u && lc.pkts[0].dst_port_arg == 42u && lc.pkts[0].raw[QRTR_HDR_LEN + 7u] == 0x77u);
    CHECK(qcom_sdx70_txq_runnable_count(&txq, q) == 0u);

    /* Wire QRTR_TYPE_RESUME_TX for (0, 65) unblocks and flushes all 8 queued packets in exact FIFO order */
    uint8_t resume_pkt[QRTR_HDR_LEN + QRTR_CTRL_LEN];
    memset(resume_pkt, 0, sizeof(resume_pkt));
    pr23_wr32(resume_pkt + 0, QRTR_PROTO_VER_1);
    pr23_wr32(resume_pkt + 4, QRTR_TYPE_RESUME_TX);
    pr23_wr32(resume_pkt + 8, 0u);
    pr23_wr32(resume_pkt + 12, 65u);
    pr23_wr32(resume_pkt + 20, QRTR_CTRL_LEN);
    pr23_wr32(resume_pkt + 24, QRTR_LOCAL_NODE);
    pr23_wr32(resume_pkt + 28, 0x4010u);
    pr23_wr32(resume_pkt + 32, QRTR_TYPE_RESUME_TX);
    pr23_wr32(resume_pkt + 36, 0u);
    pr23_wr32(resume_pkt + 40, 65u);
    const uint32_t res_before = q->resumes_received;
    qrtr_receive(q, resume_pkt, sizeof(resume_pkt));
    CHECK(q->resumes_received == res_before + 1u);
    CHECK(qrtr_flow_blocked(q, 0u, 65u) == 0);
    CHECK(qcom_sdx70_txq_runnable_count(&txq, q) == QCOM_SDX70_TX_PER_DEST_MAX);

    lc.count = 0u;
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == QCOM_SDX70_TX_PER_DEST_MAX);
    for (uint32_t i = 0u; i < QCOM_SDX70_TX_PER_DEST_MAX; i++) {
        CHECK(lc.pkts[i].dst_port_arg == 65u);
        CHECK(lc.pkts[i].raw[QRTR_HDR_LEN + 7u] == (uint8_t)(0xa0u + i));
    }
    /* Port 70's 2 packets (0xb1, 0xb2) remain undisturbed; resume port 70 and verify exact FIFO */
    CHECK(txq.count == 2u && qcom_sdx70_txq_runnable_count(&txq, q) == 0u);
    pr23_wr32(resume_pkt + 40, 70u);
    qrtr_receive(q, resume_pkt, sizeof(resume_pkt));
    lc.count = 0u;
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == 2u && lc.pkts[0].raw[QRTR_HDR_LEN + 7u] == 0xb1u && lc.pkts[1].raw[QRTR_HDR_LEN + 7u] == 0xb2u);
    CHECK(txq.count == 0u && txq.used_mask == 0ull && q->dropped == 0u);

    free(scratch);
    free(pool);
    free(q);
    if (!failures) printf("PASS QRTR DEL_CLIENT Wire Format, Guaranteed Release & Non-HoL Flow-Aware TX Queue\n");
}

#ifdef __cplusplus
/* ------------------------------------------------------------------ 20. PR #23 C++17: Poll Non-Starvation + WDS 0x00c8 Attach Profile */
namespace pr23_commcenter_harness {

struct FakeService {
    unsigned stage;
    bool in_reset;
    unsigned messages[8];
    unsigned msg_count;
};

struct PushedFrame {
    uint32_t channel, len;
    uint8_t data[256];
};

struct BbTxItem {
    uint32_t local_port, node, port, len;
    uint8_t data[128];
    uint32_t generation;
};

static struct cbq_bridge bb_qmux;
static struct cbs_device bb_sahara;
static struct cbc_state bb_control;
static struct { uint32_t count; } bb_ch[CBH_PUBLISHED];
static constexpr uint32_t BB_QUEUE = 1024u;
static XiguaBasebandControlContext bb_native_control;
static XiguaBootstageSync bb_bootstage_sync;
static unsigned bb_pci_bootstage;
static FakeService gBasebandSvc, gPciControlSvc;
static FakeService *bb_baseband_service = &gBasebandSvc;
static FakeService *bb_pci_control = &gPciControlSvc;
struct FakePdpClient { uint32_t handle; uint8_t active, start_pending, stop_pending; };
static FakePdpClient bb_pdp_clients[CBQ_MAX_CLIENTS];
static uint8_t bb_out[4096];
static uint32_t gNowMs = 10000u;
static volatile uint32_t native_xigua_abp[24];
static volatile int32_t native_xigua_wds[32];
static volatile uint32_t native_xigua_refresh[16];
static uint32_t bb_sahara_images[1] = { 0x15u };
static bool bb_boot_image_sent;
static PushedFrame gPushed[32];
static unsigned gPushedCount;
static BbTxItem bb_txq[32];
static uint32_t bb_tx_head, bb_tx_count;
static constexpr uint32_t kBbTxCap = 32u;
static constexpr unsigned CBP_MTU = 1500u;
static constexpr unsigned kWdsStopLeadMs = 10000u, kWdsSetupLeadMs = 80000u;

static inline uint32_t bb_now_ms() { return gNowMs; }
static inline uint64_t bb_now_ms64() { return uint64_t(gNowMs); }
static inline void bb_flush(uint32_t) {}
static inline void bb_trace_frame(const char *, uint32_t, const uint8_t *, uint32_t) {}
static inline void *IOMallocData(size_t sz) { return calloc(1u, sz); }
namespace { bool bb_native_power_blocks_bootstate() { return false; } }
static inline bool bb_cellular_has_time(uint32_t, unsigned) { return true; }
static inline bool marbleCanStart() { return true; }
static inline bool marbleDataLive(unsigned) { return true; }
static inline unsigned mdTarget(unsigned) { return 1u; }
static inline uint64_t mdCookie(unsigned) { return 0x100000101ull; }
static inline uint16_t mwdsFirstTxn() { return 0x7900u; }
static inline void marbleMonitor(QmWdsSession &, unsigned) {}
static inline bool marbleMonitorReply(QmWdsSession &, const uint8_t *, unsigned) { return false; }
static uint64_t mwdsCookie;

static void bb_push(uint32_t channel, const uint8_t *data, uint32_t len)
{
    if (gPushedCount < 32u) {
        auto &f = gPushed[gPushedCount++];
        f.channel = channel;
        f.len = len <= sizeof(f.data) ? len : (uint32_t)sizeof(f.data);
        if (f.len) memcpy(f.data, data, f.len);
    }
}

static void bb_enqueue_owned(uint32_t channel, uint8_t *copy, uint32_t len)
{
    bb_push(channel, copy, len);
    free(copy);
}

static bool bb_queue_tx(uint32_t local_port, uint32_t node, uint32_t port, const uint8_t *data, uint32_t len)
{
    if (bb_tx_count >= kBbTxCap || !data || len > sizeof(bb_txq[0].data)) return false;
    const uint32_t slot = local_port - CBQ_PORT_BASE;
    if (slot >= CBQ_MAX_CLIENTS || !bb_qmux.client[slot].used) return false;
    auto &e = bb_txq[(bb_tx_head + bb_tx_count++) % kBbTxCap];
    e.local_port = local_port;
    e.node = node;
    e.port = port;
    e.len = len;
    e.generation = bb_qmux.generation[slot];
    memcpy(e.data, data, len);
    return true;
}

static void bb_txq_remove_at(uint32_t off)
{
    if (off == 0u) {
        bb_tx_head = (bb_tx_head + 1u) % kBbTxCap;
    } else {
        for (uint32_t i = off; i + 1u < bb_tx_count; i++)
            bb_txq[(bb_tx_head + i) % kBbTxCap] = bb_txq[(bb_tx_head + i + 1u) % kBbTxCap];
    }
    bb_tx_count--;
}

static int apply_bootstage(void *svc, unsigned stage)
{
    auto *s = static_cast<FakeService *>(svc);
    s->in_reset = (stage == 0u);
    s->stage = stage;
    return 1;
}

static void bb_xigua_publish_bootstage(unsigned stage)
{
    if (stage == bb_pci_bootstage) return;
    const unsigned updated = xigua_bootstage_sync_publish(&bb_bootstage_sync, stage, apply_bootstage);
    if (updated && bb_bootstage_sync.published == stage)
        bb_pci_bootstage = stage;
}

#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#include "../commcenter/MarbleAbpOwner.inc"
#include "../commcenter/CommCenterBootState.inc"
#include "../commcenter/MarbleEmbedded.inc"
#include "../commcenter/CommCenterAttachProfile.inc"
#pragma clang diagnostic pop

static void bb_carrier_reset() {}

/* Non-HoL bb_txq drain mirroring coachz_baseband_poll() */
static void drain_bb_txq(int (*send_fn)(uint32_t, uint32_t, uint32_t, const void *, uint32_t))
{
    struct { uint32_t node, port; } blocked[16];
    uint32_t blocked_n = 0u;
    for (uint32_t step = 0u; step < 16u; step++) {
        BbTxItem cand = {};
        uint32_t cand_off = 0u;
        bool found = false;
        for (uint32_t off = 0u; off < bb_tx_count; ) {
            const BbTxItem &queued = bb_txq[(bb_tx_head + off) % kBbTxCap];
            const uint32_t slot = queued.local_port - CBQ_PORT_BASE;
            if (!(slot < bb_qmux.modem_slots && bb_qmux.client[slot].used &&
                  bb_qmux.generation[slot] == queued.generation)) {
                bb_txq_remove_at(off);
                continue;
            }
            bool dst_blocked = false;
            for (uint32_t b = 0u; b < blocked_n; b++) {
                if (blocked[b].node == queued.node && blocked[b].port == queued.port) {
                    dst_blocked = true;
                    break;
                }
            }
            if (dst_blocked) { off++; continue; }
            cand = queued;
            cand_off = off;
            found = true;
            break;
        }
        if (!found) break;
        const int rc = send_fn(cand.local_port, cand.node, cand.port, cand.data, cand.len);
        if (rc == 0) {
            bb_txq_remove_at(cand_off);
        } else if (rc == -EAGAIN) {
            if (blocked_n < 16u) {
                blocked[blocked_n].node = cand.node;
                blocked[blocked_n].port = cand.port;
                blocked_n++;
            } else {
                break;
            }
        } else {
            bb_txq_remove_at(cand_off);
        }
    }
}

static QcomSdx70TxQueue *gBridgeTxq;
static int bridge_send_to_txq(uint32_t local, uint32_t node, uint32_t port, const void *data, uint32_t len)
{
    const int qrc = qcom_sdx70_txq_enqueue(gBridgeTxq, QRTR_TYPE_DATA, local, node, port,
                                           static_cast<const uint8_t *>(data), len);
    return qrc == QCOM_SDX70_TXQ_OK ? 0 : -EAGAIN;
}

static void reset_env()
{
    cbq_init(&bb_qmux);
    cbs_init(&bb_sahara, bb_sahara_images, 1u, 0x10000u);
    bb_sahara.state = CBS_FINISHED;
    cbc_init(&bb_control);
    bb_control.powered = 1u;
    memset(bb_ch, 0, sizeof(bb_ch));
    bb_native_control = { 1ull, 0ull, 1u };
    memset(&bb_bootstage_sync, 0, sizeof(bb_bootstage_sync));
    gBasebandSvc = { 0u, true, {}, 0u };
    gPciControlSvc = { 0u, true, {}, 0u };
    bb_pci_bootstage = 0u;
    xigua_bootstage_sync_register(&bb_bootstage_sync, XIGUA_CTRL_PCI_MAV, &gPciControlSvc, apply_bootstage);
    memset(bb_pdp_clients, 0, sizeof(bb_pdp_clients));
    memset((void *)native_xigua_abp, 0, sizeof(native_xigua_abp));
    memset((void *)native_xigua_wds, 0, sizeof(native_xigua_wds));
    memset((void *)native_xigua_refresh, 0, sizeof(native_xigua_refresh));
    native_xigua_abp[0] = 1u;
    native_xigua_wds[0] = 1;
    bb_abp_reset = {};
    maOwner = {};
    bb_native_boot = {};
    bb_native_boot_seen_epoch = 1ull;
    bb_native_boot_ready_seen = false;
    bb_native_boot_power_gated = 0u;
    bb_embedded = {};
    bb_embedded.epoch = 1ull;
    bb_embedded.admitted = true;
    memset(bb_attach_pending, 0, sizeof(bb_attach_pending));
    bb_attach_applied = {};
    bb_attach_reply_bytes = 0u;
    bb_attach_permitted_epoch = 0ull;
    bb_attach_permitted_since = 0u;
    gPushedCount = 0u;
    bb_tx_head = bb_tx_count = 0u;
    gNowMs = 10000u;
    cbq_server_new(&bb_qmux, 2u, 1u, 0u, 42u);       /* DMS at node 0 port 42 */
    cbq_server_new(&bb_qmux, CBD_SVC_WDS, 1u, 0u, 44u); /* WDS at node 0 port 44 */
    cbq_server_new(&bb_qmux, 5u, 1u, 0u, 65u);       /* Stalled peer service at node 0 port 65 */
}

static void run()
{
    /* ---- Part A (Fix 3): ABP reset + bootstage 0 -> 3 completes while (0, 65) is flow-blocked ---- */
    reset_env();
    struct Pr23LinkCtx lc = {};
    struct qrtr_state *q = (struct qrtr_state *)calloc(1u, sizeof(*q));
    QcomSdx70TxEntry *pool = (QcomSdx70TxEntry *)calloc(QCOM_SDX70_TX_QUEUE_SLOTS, sizeof(*pool));
    QcomSdx70TxEntry *scratch = (QcomSdx70TxEntry *)calloc(1u, sizeof(*scratch));
    CHECK(q && pool && scratch);
    qrtr_init(q, QRTR_LOCAL_NODE, pr23_fake_link_send, nullptr, &lc);
    uint8_t hello[QRTR_CTRL_LEN] = { QRTR_TYPE_HELLO, 0, 0, 0, QRTR_LOCAL_NODE };
    CHECK(qrtr_send(q, QRTR_NODE_BCAST, QRTR_PORT_CTRL, QRTR_TYPE_HELLO, hello, sizeof(hello)) == 0);
    q->remote_node = 0u;
    q->remote_node_known = 1u;

    /* Saturate (0, 65) flow and fill its 8-slot per-destination cap in gTxQueue */
    uint8_t stall_sdu[8] = { 0, 1, 0, 0x20, 0, 1, 0, 0 };
    for (uint32_t i = 0u; i < QRTR_TX_FLOW_HIGH; i++)
        CHECK(qrtr_send_data(q, 0x4010u, 0u, 65u, stall_sdu, sizeof(stall_sdu)) == 0);
    QcomSdx70TxQueue txq;
    qcom_sdx70_txq_init(&txq, pool);
    gBridgeTxq = &txq;
    for (uint32_t i = 0u; i < QCOM_SDX70_TX_PER_DEST_MAX; i++)
        CHECK(qcom_sdx70_txq_enqueue(&txq, QRTR_TYPE_DATA, 0x4010u, 0u, 65u, stall_sdu, sizeof(stall_sdu)) == QCOM_SDX70_TXQ_OK);
    CHECK(txq.count == QCOM_SDX70_TX_PER_DEST_MAX && qcom_sdx70_txq_runnable_count(&txq, q) == 0u);

    /* Also put 3 packets for saturated (0, 65) at the HEAD of bb_txq (simulating backlog ahead of DMS) */
    const int stall_slot = cbq_client_alloc(&bb_qmux, CBQ_INTERNAL, 5u);
    CHECK(stall_slot >= 0);
    for (uint32_t i = 0u; i < 3u; i++) {
        stall_sdu[7] = uint8_t(0xc0u + i);
        CHECK(bb_queue_tx(CBQ_PORT_BASE + unsigned(stall_slot), 0u, 65u, stall_sdu, sizeof(stall_sdu)));
    }

    /* Start bootstage at 3, then trigger ABP reset -> drops bootstage 3 -> 0, BasebandInReset = true */
    bb_xigua_publish_bootstage(3u);
    CHECK(bb_pci_bootstage == 3u && gPciControlSvc.stage == 3u && !gPciControlSvc.in_reset);
    maReset();
    CHECK(bb_abp_reset.pending && bb_pci_bootstage == 0u && gPciControlSvc.stage == 0u && gPciControlSvc.in_reset);

    /* Tick 1: un-gated poll emits kAbpResetDetected even though txq.count == 8 */
    const unsigned msg1 = maPoll();
    CHECK(msg1 == kAbpResetDetected);
    /* Simulate Sahara reload completion after reset notification */
    bb_sahara.state = CBS_FINISHED;

    /* Tick 2: maPoll() queues DMS GetOperatingMode BEHIND the 3 saturated (0, 65) packets in bb_txq.
     * Non-HoL bb_txq drain skips (0, 65) without dropping them and delivers DMS into txq;
     * non-HoL flushTxQueue transmits DMS immediately past the 8 blocked (0, 65) packets! */
    lc.count = 0u;
    CHECK(maPoll() == 0u && bb_abp_reset.dms_slot >= 0);
    drain_bb_txq(bridge_send_to_txq);
    CHECK(bb_tx_count == 3u); /* all 3 saturated (0, 65) packets preserved in bb_txq */
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == 1u && lc.pkts[0].dst_port_arg == 42u);
    const uint16_t reset_dms_txn = cbd_rd16(lc.pkts[0].raw + QRTR_HDR_LEN + 1u);
    CHECK(reset_dms_txn == bb_abp_reset.transaction);

    /* Deliver MPSS DMS operating_mode = 0 reply -> maReply + maPoll completes reset transaction */
    uint8_t dms_rsp[18] = {
        2, (uint8_t)reset_dms_txn, (uint8_t)(reset_dms_txn >> 8), 0x2d, 0, 11, 0,
        0x02, 4, 0, 0, 0, 0, 0,
        0x01, 1, 0, 0 /* operating_mode = 0 (ONLINE) */
    };
    if (bb_abp_reset.dms_slot >= 0) {
        const cbq_result r_reset = {
            CBQ_TO_HOST, sizeof(dms_rsp), 0u, 42u, CBQ_PORT_BASE + unsigned(bb_abp_reset.dms_slot),
            CBQ_INTERNAL, 2u, bb_qmux.client[bb_abp_reset.dms_slot].cid
        };
        CHECK(maReply(r_reset, dms_rsp, sizeof(dms_rsp)));
    }
    CHECK(maPoll() == 0u && !bb_abp_reset.pending);

    /* Native boot client now polls DMS, gets reply -> bootstage 0 -> 3, BasebandInReset 1 -> 0, kAbpAliveDetected! */
    lc.count = 0u;
    bb_native_boot_poll();
    drain_bb_txq(bridge_send_to_txq);
    pr23_flush_txq(&txq, q, scratch);
    CHECK(lc.count == 1u && lc.pkts[0].dst_port_arg == 42u);
    const uint16_t boot_dms_txn = cbd_rd16(lc.pkts[0].raw + QRTR_HDR_LEN + 1u);
    dms_rsp[1] = (uint8_t)boot_dms_txn;
    dms_rsp[2] = (uint8_t)(boot_dms_txn >> 8);
    CHECK(bb_native_boot.slot >= 0);
    if (bb_native_boot.slot >= 0) {
        const cbq_result r_boot = {
            CBQ_TO_HOST, sizeof(dms_rsp), 0u, 42u, CBQ_PORT_BASE + unsigned(bb_native_boot.slot),
            CBQ_INTERNAL, 2u, bb_qmux.client[bb_native_boot.slot].cid
        };
        CHECK(bb_native_boot_reply(r_boot, 0u, 42u, dms_rsp, sizeof(dms_rsp)));
    }
    const unsigned alive = maBootEvent(bb_native_boot_event());
    CHECK(alive == kAbpAliveDetected);
    CHECK(bb_pci_bootstage == 3u && gPciControlSvc.stage == 3u && !gPciControlSvc.in_reset);
    /* Meanwhile (0, 65) is STILL flow-blocked in txq with zero drops and exact FIFO preserved */
    CHECK(txq.count == QCOM_SDX70_TX_PER_DEST_MAX && bb_tx_count == 3u && q->dropped == 0u);
    CHECK(bb_txq[bb_tx_head % kBbTxCap].data[7] == 0xc0u);
    CHECK(bb_txq[(bb_tx_head + 1u) % kBbTxCap].data[7] == 0xc1u);
    CHECK(bb_txq[(bb_tx_head + 2u) % kBbTxCap].data[7] == 0xc2u);

    free(scratch);
    free(pool);
    free(q);

    /* ---- Part B (Fix 4): FIPS 180-4 SHA-256 + WDS 0x00c8 Allowed + CommCenterAttachProfile ---- */
    reset_env();
    /* Verify NIST FIPS 180-4 SHA-256 vectors */
    {
        uint8_t d[32];
        const uint8_t exp_empty[32] = {
            0xe3,0xb0,0xc4,0x42,0x98,0xfc,0x1c,0x14,0x9a,0xfb,0xf4,0xc8,0x99,0x6f,0xb9,0x24,
            0x27,0xae,0x41,0xe4,0x64,0x9b,0x93,0x4c,0xa4,0x95,0x99,0x1b,0x78,0x52,0xb8,0x55
        };
        bb_carrier_sha256(reinterpret_cast<const uint8_t *>(""), 0u, d);
        CHECK(memcmp(d, exp_empty, 32u) == 0);

        const uint8_t exp_abc[32] = {
            0xba,0x78,0x16,0xbf,0x8f,0x01,0xcf,0xea,0x41,0x41,0x40,0xde,0x5d,0xae,0x22,0x23,
            0xb0,0x03,0x61,0xa3,0x96,0x17,0x7a,0x9c,0xb4,0x10,0xff,0x61,0xf2,0x00,0x15,0xad
        };
        bb_carrier_sha256(reinterpret_cast<const uint8_t *>("abc"), 3u, d);
        CHECK(memcmp(d, exp_abc, 32u) == 0);

        const char *vec2 = "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        const uint8_t exp_vec2[32] = {
            0xcf,0x5b,0x16,0xa7,0x78,0xaf,0x83,0x80,0x03,0x6c,0xe5,0x9e,0x7b,0x04,0x92,0x37,
            0x0b,0x24,0x9b,0x11,0xe8,0xf0,0x7a,0x51,0xaf,0xac,0x45,0x03,0x7a,0xfe,0xe9,0xd1
        };
        bb_carrier_sha256(reinterpret_cast<const uint8_t *>(vec2), 112u, d);
        CHECK(memcmp(d, exp_vec2, 32u) == 0);
    }

    /* Check bb_embedded_host_allowed(): 0x00c8 MUST be allowed; Start(0x20)/Stop(0x21) stay blocked */
    uint8_t attach_req[15] = {
        CBQ_QMI_REQUEST, 0x01, 0x00, 0xc8, 0x00, 8, 0,
        0x10, 5, 0, 'c', 'm', 'n', 'e', 't'
    };
    uint8_t start_req[7] = { CBQ_QMI_REQUEST, 0x02, 0x00, 0x20, 0x00, 0, 0 };
    uint8_t stop_req[7]  = { CBQ_QMI_REQUEST, 0x03, 0x00, 0x21, 0x00, 0, 0 };
    CHECK(bb_embedded_host_allowed(CBD_SVC_WDS, attach_req, sizeof(attach_req)) == true);
    CHECK(bb_embedded_host_allowed(CBD_SVC_WDS, start_req, sizeof(start_req)) == false);
    CHECK(bb_embedded_host_allowed(CBD_SVC_WDS, stop_req, sizeof(stop_req)) == false);

    /* Allocate host WDS client */
    const int wds_slot = cbq_client_alloc(&bb_qmux, 0u, CBD_SVC_WDS);
    CHECK(wds_slot >= 0);
    const uint32_t wds_local = CBQ_PORT_BASE + unsigned(wds_slot);
    const cbq_result r_wds_req = {
        CBQ_TO_MODEM, sizeof(attach_req), 0u, 44u, wds_local, 0u, CBD_SVC_WDS, bb_qmux.client[wds_slot].cid
    };

    /* First 0x00c8 must forward to MPSS (not answered from cache) and hold bearer start while pending */
    CHECK(!bb_attach_answer(r_wds_req, attach_req));
    bb_attach_record_request(r_wds_req, attach_req);
    CHECK(!bb_attach_before_bearer(gNowMs));

    /* If MPSS returns QMI ERROR (0x5e), MUST NOT cache reply */
    uint8_t attach_err_rsp[14] = {
        CBQ_QMI_RESPONSE, 0x01, 0x00, 0xc8, 0x00, 7, 0,
        0x02, 4, 0, 1, 0, 0x5e, 0
    };
    const cbq_result r_wds_rsp = {
        CBQ_TO_HOST, sizeof(attach_err_rsp), 0u, 0u, wds_local, 0u, CBD_SVC_WDS, bb_qmux.client[wds_slot].cid
    };
    bb_attach_observe(r_wds_rsp, 44u, attach_err_rsp, sizeof(attach_err_rsp));
    CHECK(bb_attach_reply_bytes == 0u);

    /* Second 0x00c8 forwarded to MPSS, MPSS returns QMI SUCCESS -> cached, bb_attach_before_bearer == true */
    attach_req[1] = 0x02u;
    CHECK(!bb_attach_answer(r_wds_req, attach_req));
    bb_attach_record_request(r_wds_req, attach_req);
    CHECK(!bb_attach_before_bearer(gNowMs));
    uint8_t attach_ok_rsp[14] = {
        CBQ_QMI_RESPONSE, 0x02, 0x00, 0xc8, 0x00, 7, 0,
        0x02, 4, 0, 0, 0, 0, 0
    };
    bb_attach_observe(r_wds_rsp, 44u, attach_ok_rsp, sizeof(attach_ok_rsp));
    CHECK(bb_attach_reply_bytes == sizeof(attach_ok_rsp));
    CHECK(bb_attach_before_bearer(gNowMs));

    /* Simulate virtual Apple reset while physical embedded bearer stays active */
    bb_embedded.session.epoch = 1ull;
    bb_embedded.admitted = true;
    bb_embedded.closed = false;
    gPushedCount = 0u;
    attach_req[1] = 0x21u; attach_req[2] = 0x43u; /* txn = 0x4321 */
    CHECK(bb_attach_answer(r_wds_req, attach_req));
    CHECK(gPushedCount == 1u && gPushed[0].channel == CBH_QMUX1);
    CHECK(gPushed[0].len == CBQ_HDR + sizeof(attach_ok_rsp));
    CHECK(gPushed[0].data[CBQ_HDR] == CBQ_QMI_RESPONSE);
    CHECK(cbd_rd16(gPushed[0].data + CBQ_HDR + 1u) == 0x4321u);
    CHECK(cbd_rd16(gPushed[0].data + CBQ_HDR + 3u) == kWdsSetAttachProfile);
    CHECK(cbd_error(gPushed[0].data + CBQ_HDR, sizeof(attach_ok_rsp)) == 0u);

    /* Different TLV payload MUST NOT hit cache; recording it clears previous proof until MPSS confirms */
    uint8_t attach_req2[15] = {
        CBQ_QMI_REQUEST, 0x22, 0x43, 0xc8, 0x00, 8, 0,
        0x10, 5, 0, 'c', 'm', 'w', 'a', 'p'
    };
    CHECK(!bb_attach_answer(r_wds_req, attach_req2));
    bb_attach_record_request(r_wds_req, attach_req2);
    CHECK(bb_attach_reply_bytes == 0u);

    /* Overlapping concurrent 0x00c8 request marks both overlapped -> MUST NOT cache even on success */
    uint8_t attach_req3[15];
    memcpy(attach_req3, attach_req2, sizeof(attach_req3));
    attach_req3[1] = 0x23u;
    bb_attach_record_request(r_wds_req, attach_req3);
    attach_ok_rsp[1] = 0x22u; attach_ok_rsp[2] = 0x43u;
    bb_attach_observe(r_wds_rsp, 44u, attach_ok_rsp, sizeof(attach_ok_rsp));
    attach_ok_rsp[1] = 0x23u; attach_ok_rsp[2] = 0x43u;
    bb_attach_observe(r_wds_rsp, 44u, attach_ok_rsp, sizeof(attach_ok_rsp));
    CHECK(bb_attach_reply_bytes == 0u);

    /* Confirm clean write, then verify DEL_SERVER invalidates cached reply */
    attach_req2[1] = 0x24u; attach_req2[2] = 0x43u;
    bb_attach_record_request(r_wds_req, attach_req2);
    attach_ok_rsp[1] = 0x24u; attach_ok_rsp[2] = 0x43u;
    bb_attach_observe(r_wds_rsp, 44u, attach_ok_rsp, sizeof(attach_ok_rsp));
    CHECK(bb_attach_reply_bytes == sizeof(attach_ok_rsp));
    bb_attach_peer_removed(0u, 44u);
    CHECK(bb_attach_reply_bytes == 0u);
    CHECK(!bb_attach_answer(r_wds_req, attach_req2));
}

} // namespace pr23_commcenter_harness

static void test_poll_non_starvation_and_wds_attach_profile(void)
{
    pr23_commcenter_harness::run();
    if (!failures) printf("PASS Poll Non-Starvation (ABP Reset + Bootstage 0->3) & WDS 0x00c8 CommCenterAttachProfile\n");
}
#endif

static void test_qrtr_flow_leak_and_err_eviction(void)
{
    struct Pr23LinkCtx lc;
    memset(&lc, 0, sizeof(lc));
    struct qrtr_state *q = (struct qrtr_state *)calloc(1, sizeof(*q));
    CHECK(q != NULL);
    if (!q) return;
    qrtr_init(q, QRTR_LOCAL_NODE, pr23_fake_link_send, NULL, &lc);
    q->hello_sent = 1;
    q->remote_node = 0u;
    q->remote_node_known = 1;

    /* 1. Send 1 packet (< QRTR_TX_FLOW_LOW=5, so no RESUME_TX ever arrives) to 100 distinct ports:
     *    previously QRTR_MAX_FLOWS=48 overflowed on port 49 with "table full" -> QRTR_SEND_ERR! */
    uint8_t dummy[8] = { 0, 1, 0, 2, 0, 0, 0, 0 };
    for (uint32_t port = 1000u; port < 1100u; port++) {
        CHECK(qrtr_send_data(q, 0x4001u, 0u, port, dummy, sizeof(dummy)) == 0);
        CHECK(qrtr_flow_pending(q, 0u, port) == 1u);
    }
    CHECK(q->dropped == 0u);

    /* 2. DEL_CLIENT frees the exact (node, port) flow slot (Linux net/qrtr/af_qrtr.c) */
    uint8_t pkt[QRTR_HDR_LEN + QRTR_CTRL_LEN];
    memset(pkt, 0, sizeof(pkt));
    pr23_wr32(pkt + 0, QRTR_PROTO_VER_1);
    pr23_wr32(pkt + 4, QRTR_TYPE_DEL_CLIENT);
    pr23_wr32(pkt + 8, 0u);
    pr23_wr32(pkt + 12, QRTR_PORT_CTRL);
    pr23_wr32(pkt + 20, QRTR_CTRL_LEN);
    pr23_wr32(pkt + 24, QRTR_LOCAL_NODE);
    pr23_wr32(pkt + 28, QRTR_PORT_CTRL);
    pr23_wr32(pkt + QRTR_HDR_LEN + 0, QRTR_TYPE_DEL_CLIENT);
    pr23_wr32(pkt + QRTR_HDR_LEN + 4, 0u);
    pr23_wr32(pkt + QRTR_HDR_LEN + 8, 1050u);
    qrtr_receive(q, pkt, sizeof(pkt));
    CHECK(qrtr_flow_pending(q, 0u, 1050u) == 0xffffffffu);
    CHECK(qrtr_flow_pending(q, 0u, 1051u) == 1u);

    /* 3. DEL_SERVER frees the (node, port) flow slot */
    memset(pkt, 0, sizeof(pkt));
    pr23_wr32(pkt + 0, QRTR_PROTO_VER_1);
    pr23_wr32(pkt + 4, QRTR_TYPE_DEL_SERVER);
    pr23_wr32(pkt + 8, 0u);
    pr23_wr32(pkt + 12, QRTR_PORT_CTRL);
    pr23_wr32(pkt + 20, QRTR_CTRL_LEN);
    pr23_wr32(pkt + 24, QRTR_LOCAL_NODE);
    pr23_wr32(pkt + 28, QRTR_PORT_CTRL);
    pr23_wr32(pkt + QRTR_HDR_LEN + 0, QRTR_TYPE_DEL_SERVER);
    pr23_wr32(pkt + QRTR_HDR_LEN + 4, 42u);
    pr23_wr32(pkt + QRTR_HDR_LEN + 8, 0u);
    pr23_wr32(pkt + QRTR_HDR_LEN + 12, 0u);
    pr23_wr32(pkt + QRTR_HDR_LEN + 16, 1051u);
    qrtr_receive(q, pkt, sizeof(pkt));
    CHECK(qrtr_flow_pending(q, 0u, 1051u) == 0xffffffffu);
    CHECK(qrtr_flow_pending(q, 0u, 1052u) == 1u);

    /* 4. BYE frees all flows for src_node without touching other nodes */
    CHECK(qrtr_send_data(q, 0x4001u, 3u, 77u, dummy, sizeof(dummy)) == 0);
    CHECK(qrtr_flow_pending(q, 3u, 77u) == 1u);
    memset(pkt, 0, sizeof(pkt));
    pr23_wr32(pkt + 0, QRTR_PROTO_VER_1);
    pr23_wr32(pkt + 4, QRTR_TYPE_BYE);
    pr23_wr32(pkt + 8, 0u);
    pr23_wr32(pkt + 12, QRTR_PORT_CTRL);
    pr23_wr32(pkt + 20, QRTR_CTRL_LEN);
    pr23_wr32(pkt + 24, QRTR_LOCAL_NODE);
    pr23_wr32(pkt + 28, QRTR_PORT_CTRL);
    pr23_wr32(pkt + QRTR_HDR_LEN + 0, QRTR_TYPE_BYE);
    qrtr_receive(q, pkt, sizeof(pkt));
    CHECK(qrtr_flow_pending(q, 0u, 1000u) == 0xffffffffu);
    CHECK(qrtr_flow_pending(q, 0u, 1099u) == 0xffffffffu);
    CHECK(qrtr_flow_pending(q, 3u, 77u) == 1u);

    free(q);
    if (!failures) printf("PASS QRTR Flow Table Capacity (256), DEL_CLIENT/DEL_SERVER/BYE Cleanup\n");
}

int main(void)
{
    test_control_context_64bit();
    test_queue_and_dual_sim();
    test_ipa_v55();
    test_ipa_tables_wan_and_handshake();
    test_smem_497_mpss_alloc();
    test_bootstage_and_radio_peers();
    test_smmu_4k_sid_0x4a0();
    test_qmap_mux_split();
    test_sm8550_transport();
    test_nas_plmn_and_ims_pref();
    test_no_sim_absent_and_cellular_settings();
    test_real_sim_online_and_abp_recovery();
    test_sahara_chip_and_pk_hash();
    test_mpss_proxy_votes_and_irq_wait();
    test_sdx70_diag_snapshot();
    test_tftp_rfs_protocol_compliance();
    test_uim_coldboot_provisioning_and_recovery();
    test_iccid_validation_and_carrier_nas_resume();
    test_qrtr_del_client_and_non_hol_txq();
    test_qrtr_flow_leak_and_err_eviction();
#ifdef __cplusplus
    test_wan_open_and_second_filter_rule();
    test_ims_verify_stop_and_dsds_and_voice();
    test_poll_non_starvation_and_wds_attach_profile();
#endif
    return failures ? 1 : 0;
}
