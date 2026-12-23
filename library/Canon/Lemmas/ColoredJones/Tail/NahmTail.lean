/-
The tail series of an adequate alternating code as a centred state sum.
-/
import Canon.Lemmas.ColoredJones.Tail.NahmPositive
import Canon.Lemmas.ColoredJones.Tail.VertexStable

/-!
# The tail series of an alternating code

For a centred turning of an `A`-adequate alternating code the series
`Diagram.PD.vertexTail`, the vertex sum divided by its leading unit, is the centred state sum
(`Diagram.PD.vertexTail_eq_centredSum`).  It is therefore `k`-stable for every `k`
(`Diagram.PD.isKStable_vertexTail`), and without components free of crossings it agrees modulo `q ^ (n + 1)`
with `(q)_∞ ^ c` times a series whose coefficients are finite sums over the centred states
(`Diagram.PD.exists_vertexTail_limit`).
-/

open Finset PowerSeries
open ColoredJones.Tail

namespace ColoredJones.Tail

/-- Powers of `1 + q + ... + q ^ n` are `k`-stable. -/
theorem isKStable_geometric_pow (k l : ℕ) :
    IsKStable k fun n : ℕ =>
      HahnSeries.ofPowerSeries ℤ ℤ ((∑ i ∈ range (n + 1), X ^ i) ^ l) := by
  induction l with
  | zero =>
    exact (hasExpansion_const (t := 0) (C := 0) (vanishBelow_one (le_refl _))).isKStable.congr
      (Filter.Eventually.of_forall fun n => by simp)
  | succ l ih =>
    have hsum := ((hasExpansion_partialSum (k := k) (c := 1) le_rfl
      (hasExpansion_const (t := 0) (C := 0) (vanishBelow_one (le_refl _)))).shift_add 1).isKStable
    refine (ih.mul (hsum.congr (g := fun n : ℕ =>
      HahnSeries.ofPowerSeries ℤ ℤ (∑ i ∈ range (n + 1), X ^ i))
      (Filter.Eventually.of_forall fun n => ?_)) fun n => vanishBelow_ofPowerSeries _).congr
        (Filter.Eventually.of_forall fun n => by rw [pow_succ, map_mul])
    rw [map_sum]
    exact sum_congr rfl fun i _ => by
      simp [qPow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]

end ColoredJones.Tail

namespace Diagram

namespace PD

variable {D : PD} {τ : D.Dart → ℤ} (h : D.IsAlternating) (hτ : D.IsCentredTurning τ)
  (hA : D.IsAAdequate)
include h hτ hA

/-- **The tail series is the centred state sum**, times the series of the free components. -/
theorem vertexTail_eq_centredSum (N : ℕ) :
    vertexTail τ N = (∑ u ∈ Centred.box (centredSucc h) N, C (D.centredSign τ u) *
        (X ^ (D.centredWeight h τ u).toNat * Centred.weightPowerSeries N u)) *
      (∑ i ∈ range (N + 1), X ^ i) ^ D.loops := by
  rw [vertexTail, sum_vertexStates h]
  refine congrArg₂ _ (sum_congr rfl fun u hu => ?_) rfl
  have hle := le_of_mem_box hu
  obtain ⟨w, hw⟩ := (weight_dvd_and_load_le h hτ hA (Centred.mem_box.1 hu).1).1
  have hE : vertexExcess τ N (D.centredDarts N u) = (D.centredWeight h τ u).toNat := by
    rw [vertexExcess, vertexDrop_centredDarts h hτ hle, four_mul_groundCircles h hτ hA,
      centredWeight, hw]
    refine congrArg Int.toNat ?_
    rw [add_sub_cancel_left, sub_self, mul_zero, zero_add]
    omega
  obtain ⟨k, hk⟩ : ∃ k, D.centredLinear τ u = 2 * k :=
    ⟨2 * w - (Centred.pairing (centredSucc h) u : ℤ), by omega⟩
  have hs : ((-1 : PowerSeries ℤ) ^ Centred.pairing (centredSucc h) u) =
      C (D.centredSign τ u) := by
    rw [centredSign, hk, Int.mul_ediv_cancel_left _ two_ne_zero,
      show k = 2 * w - (Centred.pairing (centredSucc h) u : ℤ) by omega, zpow_sub, zpow_mul]
    rcases Nat.even_or_odd (Centred.pairing (centredSucc h) u) with he | he <;>
      simp [he.neg_one_pow]
  rw [vertexTerm, cornerForm_centredDarts h hle, Int.natAbs_natCast, vertexSeries_centredDarts h hu,
    hE, hs, mul_assoc]

/-- **The tail series is `k`-stable.** -/
theorem isKStable_vertexTail (k : ℕ) :
    IsKStable k fun n => HahnSeries.ofPowerSeries ℤ ℤ (vertexTail τ n) := by
  refine IsKStable.congr ((isKStable_vertexCentredSum h hτ hA k).mul
    (isKStable_geometric_pow k D.loops) fun n => vanishBelow_ofPowerSeries _)
    (Filter.Eventually.of_forall fun n => ?_)
  rw [vertexTail_eq_centredSum h hτ hA, map_mul, map_sum]
  refine congrArg₂ _ (sum_congr rfl fun u hu => ?_) rfl
  rw [map_mul, map_mul, Centred.ofPowerSeries_weightPowerSeries, map_pow,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, mul_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)
  · exact map_intCast ((HahnSeries.ofPowerSeries ℤ ℤ).comp C) _
  · rw [qPow, nsmul_one,
      Int.toNat_of_nonneg (centredWeight_nonneg h hτ hA (Centred.mem_box.1 hu).1)]

/-- **The limit of the tail series.** -/
theorem exists_vertexTail_limit (hl : D.loops = 0) {Q : PowerSeries ℤ}
    (hQ : ∀ a, X ^ (a + 1) ∣ Q - qPochhammerSelf X a) :
    ∃ S : PowerSeries ℤ,
      (∀ d n, d ≤ n → coeff d S = ∑ u ∈ Centred.box (centredSucc h) n,
        coeff d (Centred.limitTerm (D.centredSign τ) (D.centredWeight h τ) u)) ∧
      ∀ n, X ^ (n + 1) ∣ vertexTail τ n - Q ^ D.numCrossings * S := by
  obtain ⟨S, hS, hdvd⟩ := Centred.exists_zeroLimit hQ (D.centredSign τ)
    (ω := D.centredWeight h τ) fun u hu => (weight_dvd_and_load_le h hτ hA hu).2
  refine ⟨S, hS, fun n => ?_⟩
  have hc : Fintype.card D.Crossing = D.numCrossings := Fintype.card_fin _
  rw [vertexTail_eq_centredSum h hτ hA, hl, pow_zero, mul_one]
  have h1 := hdvd n
  rw [hc] at h1
  exact h1

end PD

end Diagram
