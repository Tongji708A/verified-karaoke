# Verified Karaoke Optimistic-Noise Low-Latency Mixnet in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-karaoke/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-karaoke/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Karaoke: Distributed Private Messaging Immune to Passive Traffic Analysis* by David Lazar, Yossi Gilad, and Nickolai Zeldovich (13th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2018, pp. 711–725), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Karaoke** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Optimistic Happy-Path Speedup (`OptimisticNoiseVerification.lean`)**: Proves `optimisticRoundLatency hopCrypt < zkShuffleLatency hopZK` (`14×` lower latency by replacing in-path ZK shuffle proofs with post-mix noise-presence checks)!
- **Abort-Before-Exchange Safety (`NoisePresenceAuditHalt.lean`)**: Proves that if honest server `h` injected `N_h` noise tokens and ANY token is missing at the exit (`presentCount < N_h`), `allowDeadDropRelease = false`—blocking access-pattern observation completely on tampered rounds!
- **Bounded Eviction Leakage Cap (`PrivacyBudgetLeakageCap.lean`)**: Proves that because identifying and evicting a faulty link removes ≥ 1 corrupt server per fault, at most `c` faults can ever occur across the entire lifetime of a `c`-corrupt network!
- **Release-Before-Audit Vulnerability & Karaoke Barrier (`KaraokeSoundnessExtractor.lean`)**: Exhibits how swapping dead drops **before** checking noise presence lets an attacker strip all cover noise and read the noiseless `N - C_real` collision histogram on `1` sacrificial round, and proves `0` histogram release under Karaoke's barrier!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Karaoke's optimistic execution: skipping heavy per-hop ZK shuffle proofs in happy rounds while checking signed noise commitments at exit | `karaoke_strictly_lower_latency_than_zk_shuffle`, `concrete_14_hop_karaoke_speedup`, `happy_path_audit_passes_when_all_noise_intact`, `dropped_single_noise_triggers_audit_failure`, `multi_server_noise_sum_preserved` | [`OptimisticNoiseVerification.lean`](VerifiedKaraoke/OptimisticNoiseVerification.lean) |
| Deterministic abort-before-delivery invariant: if ANY honest server's committed noise message is missing at the exit, honest servers halt before revealing dead-drop swaps! | `failed_audit_releases_nothing`, `passed_audit_releases_histogram`, `single_honest_veto_blocks_release`, `missing_noise_token_forces_honest_veto`, `intact_batch_satisfies_every_honest_subset` | [`NoisePresenceAuditHalt.lean`](VerifiedKaraoke/NoisePresenceAuditHalt.lean) |
| Bounding cumulative differential-privacy leakage across `F ≤ c` aborted attack rounds (`c` corrupt servers get at most `1` abort per server before eviction!) | `quarantine_budget_at_most_pred`, `each_quarantine_strictly_reduces_corrupt_budget`, `after_c_faults_zero_corrupt_remain`, `lifetime_aborts_bounded_by_initial_corrupt_count`, `total_privacy_budget_normal_plus_aborts`, `zero_corrupt_nodes_zero_aborts` | [`PrivacyBudgetLeakageCap.lean`](VerifiedKaraoke/PrivacyBudgetLeakageCap.lean) |
| Silent dummy-noise stripping attack (`corrupt mix drops all cover traffic` leaving `0` noise!) if exit exchanges dead drops BEFORE verifying noise presence, plus halt-before-release safety | `releasing_dead_drops_before_noise_audit_leaks_noiseless_graph`, `karaoke_barrier_suppresses_stripped_noise_round`, `unpunished_faults_grow_unboundedly`, `bloom_filter_noise_check_zero_false_negative` | [`KaraokeSoundnessExtractor.lean`](VerifiedKaraoke/KaraokeSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Catastrophic One-Shot Deanonymization If Dead-Drop Histogram Is Released Before Noise Audit Completes ([`KaraokeSoundnessExtractor.lean`](VerifiedKaraoke/KaraokeSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Replacing upfront ZK shuffle proofs with optimistic verification is ONLY safe if exit servers hold encrypted messages in a barrier until every mix confirms its dummy noise survived intact; releasing dead drops first lets a corrupt mix drop `100%` of noise and learn the exact noiseless conversation graph before getting caught!
   - **Our Solution**: We formalize both the premature-release noiseless leak witness and Karaoke's 2-phase `verifyAllNoiseSurvival → releaseDeadDrops` barrier.
2. **Unbounded Repeated Fault Probing Without Link Bisection/Quarantine ([`PrivacyBudgetLeakageCap.lean`](VerifiedKaraoke/PrivacyBudgetLeakageCap.lean))**:
   - **Open Problem During Verification**: Even an aborted round can leak `1` bit if a corrupt server drops Alice's message to see whether an honest noise token was dropped; allowing infinite unpunished aborts leaks `∞` bits!
   - **Our Solution**: We prove total lifetime aborts `≤ c` when each fault permanently quarantines a corrupt edge/node!

## Scope

This repository mechanizes optimistic noise-survival verification, barrier-before-release dead-drop gating, `≤ c` lifetime fault bounds, and noise-stripping defenses of Karaoke.

## Axiom Audit

[`VerifiedKaraoke/Audit/Axioms.lean`](VerifiedKaraoke/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedKaraoke/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_karaoke,
  author       = {Xu, Hao},
  title        = {{Verified Karaoke}: A {Lean~4} Formalization of Optimistic Dummy-Noise Verification, Bloom-Filter Noise-Presence Audits, Fault-Detection Topology Isolation, and Noise-Drop Exploitation Defenses},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-karaoke}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Karaoke: Distributed Private Messaging Immune to Passive Traffic Analysis* by David Lazar, Yossi Gilad, and Nickolai Zeldovich (13th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2018, pp. 711–725). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
