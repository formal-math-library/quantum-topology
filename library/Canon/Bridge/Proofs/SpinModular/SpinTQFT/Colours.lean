/-
The colours of quantum sl₂ at a level k ≡ 2 mod 4.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.QuantumRep.Colour
import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight
import Canon.TuraevViro.Admissible
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The colours of quantum `sl₂` at a level `k ≡ 2 (mod 4)`

For a root of unity `A` of order `4 (k + 2)` the values of the colours `0, …, k` are nonzero, the
last colour has the value `1` and, for `k ≡ 2 (mod 4)`, the twist `-1`; it pairs a colour `i` with
`k - i` alone.

## Main results

* `Canon.sl2_colours_of_mod_four_eq_two`: all four facts together.
-/

namespace Canon

variable {r : ℕ} {A : ℂˣ}

/-- A root of unity of order `4 r` has `-1` as its power `2 r`. -/
theorem unitsVal_pow_two_mul_of_orderOf (hr : 0 < r) (hA : orderOf A = 4 * r) :
    (A : ℂ) ^ (2 * r) = -1 := by
  have hne : A ^ (2 * r) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  have hsq : ((A : ℂ) ^ (2 * r)) * ((A : ℂ) ^ (2 * r)) = 1 := by
    rw [← pow_add, ← Units.val_pow_eq_pow_val, show 2 * r + 2 * r = orderOf A by omega,
      pow_orderOf_eq_one, Units.val_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact absurd (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])) hne
  · exact h

/-- The quantum integers `[1], …, [r - 1]` at `A²` are nonzero. -/
theorem qInt_sq_ne_zero (hA : orderOf A = 4 * r) {n : ℕ} (hn : 0 < n) (hnr : n < r) :
    qInt (A ^ 2) n ≠ 0 := by
  refine qInt_ne_zero _ fun h => ?_
  rw [Units.val_pow_eq_pow_val, ← pow_mul, ← Units.val_pow_eq_pow_val, Units.val_eq_one] at h
  exact pow_ne_one_of_lt_orderOf (x := A) (by omega) (by omega) h

theorem sq_sub_inv_ne_zero (hr : 2 ≤ r) (hA : orderOf A = 4 * r) :
    ((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) ≠ 0 := by
  intro h
  have h2 : ((A ^ 2 : ℂˣ) : ℂ) ^ 2 = 1 := by
    linear_combination ((A ^ 2 : ℂˣ) : ℂ) * h + (A ^ 2).mul_inv
  rw [Units.val_pow_eq_pow_val, ← pow_mul, ← Units.val_pow_eq_pow_val, Units.val_eq_one] at h2
  exact pow_ne_one_of_lt_orderOf (x := A) (by omega) (by omega) h2

/-- The weights of the colours are quantum integers at `A²`, up to a sign. -/
theorem colourWeight_sq (hr : 2 ≤ r) (hA : orderOf A = 4 * r) (i : ℕ) :
    TuraevViro.colourWeight ((A : ℂ) ^ 2) i = (-1) ^ i * qInt (A ^ 2) (i + 1 : ℕ) := by
  have e (n : ℕ) : qNat (A ^ 2) n = qInt (A ^ 2) n := by simp [qInt]
  have h := sub_mul_qNat (A ^ 2) (i + 1)
  rw [e] at h
  rw [TuraevViro.colourWeight, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, ← h,
    mul_div_cancel_left₀ _ (sq_sub_inv_ne_zero hr hA)]

/-- The quantum integer `[r - 1]` at `A²` is `1`. -/
theorem qInt_sq_pred (hr : 2 ≤ r) (hA : orderOf A = 4 * r) : qInt (A ^ 2) (r - 1 : ℕ) = 1 := by
  have hd := sq_sub_inv_ne_zero hr hA
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  set q : ℂˣ := A ^ 2 with hq
  have hqr : (q : ℂ) ^ (n + 1) = -1 := by
    rw [hq, Units.val_pow_eq_pow_val, ← pow_mul]
    exact unitsVal_pow_two_mul_of_orderOf (by omega) hA
  have hqq : (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) = 1 := q.mul_inv
  have h1 : (q : ℂ) ^ n = -((q⁻¹ : ℂˣ) : ℂ) := by
    have h := hqr
    rw [pow_succ] at h
    linear_combination ((q⁻¹ : ℂˣ) : ℂ) * h - (q : ℂ) ^ n * hqq
  have h2 : ((q⁻¹ : ℂˣ) : ℂ) ^ n = -(q : ℂ) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, h1, inv_neg, Units.val_inv_eq_inv_val, inv_inv]
  have h := sub_mul_qNat q n
  rw [show qNat q n = qInt q n by simp [qInt], h1, h2] at h
  refine mul_left_cancel₀ hd ?_
  simp only [Nat.add_sub_cancel]
  rw [h]
  ring

/-- **The colours at a level `k ≡ 2 (mod 4)`**: the values are nonzero, the last colour has the
value `1` and the twist `-1`, and it pairs `i` with `k - i` alone. -/
theorem sl2_colours_of_mod_four_eq_two (k : ℕ) (hk4 : k % 4 = 2) (A : ℂˣ)
    (hA : orderOf A = 4 * (k + 2)) :
    (∀ i ≤ k, TuraevViro.colourWeight ((A : ℂ) ^ 2) i ≠ 0) ∧
      TuraevViro.colourWeight ((A : ℂ) ^ 2) k = 1 ∧ QuantumRep.twistValue (A : ℂ) k = -1 ∧
      ∀ i ≤ k, ∀ j, TuraevViro.Admissible (k + 2) k i j ↔ j = k - i := by
  have hk1 : (-1 : ℂ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
  refine ⟨fun i hi => ?_, ?_, ?_, fun i hi j => ?_⟩
  · rw [colourWeight_sq (by omega) hA]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (qInt_sq_ne_zero hA (by omega) (by omega))
  · rw [colourWeight_sq (by omega) hA, hk1, one_mul]
    exact qInt_sq_pred (r := k + 2) (by omega) hA
  · rw [QuantumRep.twistValue, show k * (k + 2) = 2 * (k + 2) * (k / 2) by
      obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
      subst ht
      rw [Nat.mul_div_cancel_left t (by norm_num)]
      ring]
    rw [hk1, one_mul, pow_mul, unitsVal_pow_two_mul_of_orderOf (by omega) hA]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  · simp only [TuraevViro.Admissible, Nat.even_iff]
    omega

end Canon
