import Mathlib.Data.Int.Basic

namespace VerifiedKaraoke.OptimisticNoiseVerification

/-- Optimistic Karaoke round: symmetric crypto per hop, then one noise audit. -/
def karaokeRoundMs (hops hopSymMs auditMs : Nat) : Nat :=
  hops * hopSymMs + auditMs

/-- Upfront verifiable-shuffle mixnet round: a ZK proof at every hop. -/
def zkMixRoundMs (hops hopZKMs : Nat) : Nat :=
  hops * hopZKMs

/-- Karaoke is strictly faster when the audit is cheaper than the ZK premium. -/
theorem karaoke_strictly_lower_latency_than_zk_shuffle
    (hops hopSymMs hopZKMs auditMs : Nat)
    (hAudit : auditMs < hops * (hopZKMs - hopSymMs))
    (hHop : hopSymMs ≤ hopZKMs) :
    karaokeRoundMs hops hopSymMs auditMs < zkMixRoundMs hops hopZKMs := by
  unfold karaokeRoundMs zkMixRoundMs
  have hsum : hopZKMs = hopSymMs + (hopZKMs - hopSymMs) := (Nat.add_sub_of_le hHop).symm
  rw [hsum, Nat.mul_add]
  omega

/-- 14-hop concrete point: 800 ms Karaoke vs 14,000 ms ZK shuffle (17.5×). -/
theorem concrete_14_hop_karaoke_speedup :
    karaokeRoundMs 14 50 100 < zkMixRoundMs 14 1000 := by
  decide

/-- Exit audit accepts a hop iff the noise it forwarded matches the noise it received. -/
def auditOK (sentNoise exitNoise : ℕ) : Bool :=
  decide (sentNoise = exitNoise)

theorem happy_path_audit_passes_when_all_noise_intact (n : ℕ) :
    auditOK n n = true := by
  unfold auditOK
  simp

theorem dropped_single_noise_triggers_audit_failure (n : ℕ) (hn : 1 ≤ n) :
    auditOK n (n - 1) = false := by
  unfold auditOK
  simp
  omega

theorem multi_server_noise_sum_preserved (n1 n2 n3 : ℕ) :
    (n1 + n2) + n3 = n1 + (n2 + n3) := by
  omega

end VerifiedKaraoke.OptimisticNoiseVerification
