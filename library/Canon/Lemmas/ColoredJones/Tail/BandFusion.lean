/-
Splitting a band into strands of single colours.
-/
import Canon.Lemmas.ColoredJones.Tail.BandMap
import Mathlib.Data.Matrix.Block

/-!
# Fusion of bands

The fusion matrices are band maps, and together they are invertible.  Hence every band of strands
of colour `1` splits, compatibly with all crossings, into single strands, with the multiplicities
of the expansion of the powers of the variable in Chebyshev polynomials.

## Main definitions

* `Diagram.PD.plusMap`, `Diagram.PD.minusMap`: the fusion matrices between bands.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

variable (η A φ) in
/-- The fusion of colours `j` and `1` to `j + 1`, between bands. -/
noncomputable def plusMap (j : ℕ) (u : BandState [j, 1]) (w : BandState [j + 1]) : R :=
  fusionPlus η A φ j u.1 u.2.1 w.1

variable (η A) in
/-- The fusion of colours `i + 1` and `1` to `i`, between bands. -/
def minusMap (i : ℕ) (u : BandState [i + 1, 1]) (w : BandState [i]) : R :=
  fusionMinus η A (i + 1) u.1 u.2.1 w.1

/-- The crossing of a pair under a strand. -/
theorem bandKernel_pair_under (pos : Bool) (j l : ℕ) (u x : BandState [j, 1])
    (v y : BandState [l]) :
    bandKernel η A φ pos [j, 1] [l] u v x y =
      pairUnder η A φ pos j l u.1 u.2.1 v.1 x.1 x.2.1 y.1 := by
  rw [bandKernel_cons, sum_bandState_singleton]
  simp only [bandKernel_singleton, pairUnder]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The crossing of a pair over a strand. -/
theorem bandKernel_pair_over (pos : Bool) (j l : ℕ) (u x : BandState [l])
    (v y : BandState [j, 1]) :
    bandKernel η A φ pos [l] [j, 1] u v x y =
      pairOver η A φ pos j l u.1 v.1 v.2.1 x.1 y.1 y.2.1 := by
  rw [bandKernel_cons_right pos j [1] [l], sum_bandState_singleton]
  simp only [bandKernel_singleton, pairOver]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The fusion to the colour above is a band map. -/
theorem isBandMap_plusMap (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (j : ℕ) :
    IsBandMap η A φ [j, 1] [j + 1] (plusMap η A φ j) := by
  refine isBandMap_of_single (fun pos l u v t y => ?_) (fun pos l u v x t => ?_) fun u t h => ?_
  · have h := pairUnder_fusionPlus (η := η) hφ pos j l u.1 u.2.1 v.1 t.1 y.1
      (Nat.le_of_lt_succ u.1.2) (Nat.le_of_lt_succ u.2.1.2) (Nat.le_of_lt_succ t.1.2)
    rw [sum_bandState_pair, sum_bandState_singleton]
    simp only [plusMap, bandKernel_pair_under, bandKernel_singleton,
      ← Fin.sum_univ_eq_sum_range] at h ⊢
    exact h
  · have h := pairOver_fusionPlus (η := η) hφ pos j l u.1 v.1 v.2.1 x.1 t.1
      (Nat.le_of_lt_succ v.1.2) (Nat.le_of_lt_succ v.2.1.2) (Nat.le_of_lt_succ x.1.2)
      (Nat.le_of_lt_succ t.1.2)
    rw [sum_bandState_pair, sum_bandState_singleton]
    simp only [plusMap, bandKernel_pair_over, bandKernel_singleton,
      ← Fin.sum_univ_eq_sum_range] at h ⊢
    exact h
  · rw [plusMap, fusionPlus, if_neg fun h' => h ?_]
    simp only [bandCharge, ← h']
    push_cast
    ring

/-- The fusion to the colour below is a band map. -/
theorem isBandMap_minusMap (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (i : ℕ) :
    IsBandMap η A φ [i + 1, 1] [i] (minusMap η A i) := by
  refine isBandMap_of_single (fun pos l u v t y => ?_) (fun pos l u v x t => ?_) fun u t h => ?_
  · have h := pairUnder_fusionMinus (η := η) hφ pos (i + 1) l u.1 u.2.1 v.1 t.1 y.1
      (Nat.le_of_lt_succ u.1.2) (Nat.le_of_lt_succ u.2.1.2) t.1.2
    rw [Nat.add_sub_cancel] at h
    rw [sum_bandState_pair, sum_bandState_singleton]
    simp only [minusMap, bandKernel_pair_under, bandKernel_singleton,
      ← Fin.sum_univ_eq_sum_range] at h ⊢
    exact h
  · have h := pairOver_fusionMinus (η := η) hφ pos (i + 1) l u.1 v.1 v.2.1 x.1 t.1
      (Nat.le_of_lt_succ v.1.2) (Nat.le_of_lt_succ v.2.1.2) (Nat.le_of_lt_succ x.1.2) t.1.2
    rw [Nat.add_sub_cancel] at h
    rw [sum_bandState_pair, sum_bandState_singleton]
    simp only [minusMap, bandKernel_pair_over, bandKernel_singleton,
      ← Fin.sum_univ_eq_sum_range] at h ⊢
    exact h
  · rw [minusMap, fusionMinus, if_neg fun h' => h ?_]
    simp only [bandCharge]
    push_cast
    omega

variable (η A φ) in
/-- The inverse of `fusionPlus`, up to the factor `1 - q ^ (j + 1)`. -/
def fusionPlusInv (j M a b : ℕ) : R :=
  if a + b = M then (if b = 0 then 1 else monomialAt η A (-2 * ((j : ℤ) + 1 - M)) 0) else 0

variable (η A φ) in
/-- The inverse of `fusionMinus`, up to the factor `1 - q ^ (j + 1)`. -/
noncomputable def fusionMinusInv (j M a b : ℕ) : R :=
  if a + b = M + 1 then
    (if b = 0 then -(monomialAt η A (-2 * ((j : ℤ) - M)) 0 * qBracket φ (M + 1))
    else qBracket φ (j - M))
  else 0

/-- `1 - q ^ (j + 1)` split at a total `M`. -/
theorem qBracket_split (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {j M : ℕ} (hM : M ≤ j + 1) :
    qBracket φ (j + 1 - M) + monomialAt η A (-2 * ((j : ℤ) + 1 - M)) 0 *
      (monomialAt η A (-2 * ((j : ℤ) + 1 - M)) 0 * qBracket φ M) = qBracket φ (j + 1) := by
  conv_rhs => rw [show j + 1 = j + 1 - M + M by omega, qBracket_add (η := η) hφ]
  rw [monomialAt_mul_assoc, Nat.cast_sub hM]
  push_cast
  ring_nf

/-- The fusion to the colour above has its inverse up to a bracket. -/
theorem sum_fusionPlusInv_fusionPlus (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (j M M' : ℕ)
    (hM' : M' ≤ j + 1) :
    ∑ a ∈ range (j + 1), ∑ b ∈ range 2,
      fusionPlusInv η A j M a b * fusionPlus η A φ j a b M' =
        if M = M' then qBracket φ (j + 1) else 0 := by
  rw [sum_fusionPlus j M' hM']
  simp only [fusionPlusInv, Nat.add_zero, if_true, one_ne_zero, if_false]
  split_ifs with h1 h2 h3 <;> try omega
  · subst h1
    rw [one_mul, qBracket_split hφ hM']
  · subst h1
    rw [show M' = 0 by omega, one_mul, qBracket_zero, mul_zero, mul_zero, add_zero, Nat.sub_zero]
  · rw [show M' = 0 by omega, qBracket_zero, mul_zero, mul_zero, zero_mul, add_zero]
  · ring

/-- The fusion to the colour below has its inverse up to a bracket. -/
theorem sum_fusionMinusInv_fusionMinus (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (j M M' : ℕ)
    (hM' : M' < j) :
    ∑ a ∈ range (j + 1), ∑ b ∈ range 2,
      fusionMinusInv η A φ j M a b * fusionMinus η A j a b M' =
        if M = M' then qBracket φ (j + 1) else 0 := by
  rw [sum_fusionMinus j M' hM']
  simp only [fusionMinusInv, Nat.add_zero, if_true, one_ne_zero, if_false]
  split_ifs with h1 h2 h3 <;> try omega
  · obtain rfl : M = M' := by omega
    conv_rhs => rw [show j + 1 = j - M + (M + 1) by omega, qBracket_add (η := η) hφ]
    rw [neg_mul, neg_neg, mul_comm (monomialAt η A _ 0) (qBracket φ (M + 1)), mul_assoc,
      monomialAt_mul, Nat.cast_sub hM'.le]
    ring_nf
  · ring

/-- The inverse below kills the fusion above. -/
theorem sum_fusionMinusInv_fusionPlus (j M M' : ℕ) (hM' : M' ≤ j + 1) :
    ∑ a ∈ range (j + 1), ∑ b ∈ range 2,
      fusionMinusInv η A φ j M a b * fusionPlus η A φ j a b M' = 0 := by
  rw [sum_fusionPlus j M' hM']
  simp only [fusionMinusInv, Nat.add_zero, if_true, one_ne_zero, if_false]
  split_ifs with h1 h2 h3 <;> try omega
  · obtain rfl : M' = M + 1 := h1
    rw [show j + 1 - (M + 1) = j - M by omega]
    push_cast
    ring_nf
  · rw [show M' = 0 by omega, qBracket_zero, mul_zero, mul_zero, zero_mul, add_zero]
  · ring

/-- The inverse above kills the fusion below. -/
theorem sum_fusionPlusInv_fusionMinus (j M M' : ℕ) (hM' : M' < j) :
    ∑ a ∈ range (j + 1), ∑ b ∈ range 2,
      fusionPlusInv η A j M a b * fusionMinus η A j a b M' = 0 := by
  rw [sum_fusionMinus j M' hM']
  simp only [fusionPlusInv, Nat.add_zero, if_true, one_ne_zero, if_false]
  split_ifs with h1 <;> try omega
  · obtain rfl : M = M' + 1 := h1.symm
    push_cast
    ring_nf
  · ring

/-- The two fusions together are complete. -/
theorem sum_fusion_completeness (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (j a b a' b' : ℕ)
    (ha : a ≤ j) (hb : b ≤ 1) (ha' : a' ≤ j) (hb' : b' ≤ 1) :
    ∑ M ∈ range (j + 2), fusionPlus η A φ j a b M * fusionPlusInv η A j M a' b' +
      ∑ M ∈ range j, fusionMinus η A j a b M * fusionMinusInv η A φ j M a' b' =
        if a = a' ∧ b = b' then qBracket φ (j + 1) else 0 := by
  rw [sum_fusionPlus_apply j a b ha hb, sum_fusionMinus_apply j a b]
  simp only [fusionPlus, fusionPlusInv, fusionMinus, fusionMinusInv, if_true]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb' with rfl | rfl <;>
      simp only [if_true, one_ne_zero, if_false, Nat.add_zero, and_true, zero_ne_one, and_false]
  · by_cases h : a = a'
    · subst h
      rw [if_pos rfl, if_pos rfl, mul_one]
      rcases a with _ | a
      · simp
      · rw [if_pos (by omega), Nat.add_sub_cancel, if_pos rfl, if_pos rfl,
          ← qBracket_split (η := η) hφ (show a + 1 ≤ j + 1 by omega)]
        push_cast
        ring_nf
    · rw [if_neg fun h' => h h'.symm, if_neg h, mul_zero, zero_add]
      split_ifs <;> first | omega | ring
  · by_cases h : a' + 1 = a
    · subst h
      rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel, if_pos rfl, if_pos rfl,
        show j + 1 - (a' + 1) = j - a' by omega]
      push_cast
      ring_nf
    · rw [if_neg h, mul_zero, zero_add]
      split_ifs <;> first | omega | ring
  · by_cases h : a' = a + 1
    · subst h
      rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel, if_pos rfl, if_pos rfl]
      push_cast
      ring_nf
    · rw [if_neg h, mul_zero, zero_add]
      split_ifs <;> first | omega | ring
  · by_cases h : a = a'
    · subst h
      rw [if_pos rfl, if_pos rfl]
      by_cases hj : a + 1 ≤ j
      · rw [if_pos (by omega), Nat.add_sub_cancel, if_pos rfl, if_pos rfl, one_mul,
          ← qBracket_split (η := η) hφ (show a + 1 ≤ j + 1 by omega),
          show j + 1 - (a + 1) = j - a by omega]
        ring
      · obtain rfl : a = j := by omega
        rw [if_neg (by omega)]
        simp [monomialAt_zero]
    · rw [if_neg (by omega), if_neg h, mul_zero, zero_add]
      split_ifs <;> first | omega | ring

end PD

end Diagram
