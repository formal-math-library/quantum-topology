/-
The difference of two `p`-th powers, divided by `p`.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The difference of two `p`-th powers, divided by `p`

For an element `z` of an ideal with divided powers, `((b + z) ^ p - b ^ p) / p` makes sense, also if
`p` is a zero divisor.

## Main results

All names are in `ComplementaryLemmas.DividedPowerLog`.

* `carry p x y`: the polynomial `((x + y) ^ p - x ^ p - y ^ p) / p`; `carry_add_carry`.
* `powerDifference h p b z`: the element `((b + z) ^ p - b ^ p) / p`; `powerDifference_add`.
-/

open Finset Ideal

noncomputable section

namespace ComplementaryLemmas.DividedPowerLog

section Carry

variable (p : ℕ) {A : Type*} [CommRing A]

/-- The polynomial `((x + y) ^ p - x ^ p - y ^ p) / p`. -/
def carry (x y : A) : A :=
  ∑ k ∈ Ioo 0 p, x ^ k * y ^ (p - k) * ↑(p.choose k / p)

theorem map_carry {B : Type*} [CommRing B] (f : A →+* B) (x y : A) :
    f (carry p x y) = carry p (f x) (f y) := by
  simp only [carry, map_sum, map_mul, map_pow, map_natCast]

variable {p}

/-- The cocycle identity for the polynomial `((x + y) ^ p - x ^ p - y ^ p) / p`. -/
theorem carry_add_carry (hp : p.Prime) (x y z : A) :
    carry p (x + y) z + carry p x y = carry p y (z + x) + carry p x z := by
  let R := MvPolynomial (Fin 3) ℤ
  let X (i : Fin 3) : R := MvPolynomial.X i
  have h : carry p (X 0 + X 1) (X 2) + carry p (X 0) (X 1) =
      carry p (X 1) (X 2 + X 0) + carry p (X 0) (X 2) := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
    have h1 := add_pow_prime_eq' hp (X 0 + X 1) (X 2)
    have h2 := add_pow_prime_eq' hp (X 0) (X 1)
    have h3 := add_pow_prime_eq' hp (X 1) (X 2 + X 0)
    have h4 := add_pow_prime_eq' hp (X 0) (X 2)
    have h5 : X 1 + (X 2 + X 0) = X 0 + X 1 + X 2 := by ring
    have h6 : X 2 + X 0 = X 0 + X 2 := by ring
    rw [h5] at h3
    simp only [carry]
    rw [h6] at h3 ⊢
    linear_combination h3 + h4 - h1 - h2
  have h7 := congrArg (MvPolynomial.aeval ![x, y, z]).toRingHom h
  simp only [map_add, map_carry] at h7
  simpa [X] using h7

end Carry

variable {A : Type*} [CommRing A] {I : Ideal A} (h : DividedPowers I) {p : ℕ} {w z : A}

/-- The divided power of order `p` of a sum. -/
theorem factorial_mul_dpow_add (hp : p.Prime) (hz : z ∈ I) (hw : w ∈ I) :
    ((p - 1).factorial : A) * h p (z + w) =
      carry p z w + ((p - 1).factorial : A) * h p z + ((p - 1).factorial : A) * h p w := by
  have h1 (k : ℕ) (hk : k ∈ Ioo 0 p) : ((p - 1).factorial : A) * (h k z * h (p - k) w) =
      z ^ k * w ^ (p - k) * ↑(p.choose k / p) := by
    obtain ⟨hk0, hkp⟩ := mem_Ioo.1 hk
    have h2 : (p - 1).factorial = p.choose k / p * k.factorial * (p - k).factorial := by
      refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
      rw [Nat.mul_factorial_pred hp.ne_zero, ← Nat.choose_mul_factorial_mul_factorial hkp.le,
        ← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (hp.dvd_choose_self hk0.ne' hkp)]
    rw [h2, ← h.factorial_mul_dpow_eq_pow hz, ← h.factorial_mul_dpow_eq_pow hw, Nat.cast_mul,
      Nat.cast_mul]
    ring
  rw [h.dpow_add' hz hw, ← Nat.Ico_zero_eq_range, Ico_add_one_right_eq_Icc,
    Icc_eq_cons_Ico (Nat.zero_le p), sum_cons, Ico_eq_cons_Ioo hp.pos, sum_cons, mul_add, mul_add,
    mul_sum, sum_congr rfl h1, Nat.sub_self, Nat.sub_zero, h.dpow_zero hz, h.dpow_zero hw, mul_one,
    one_mul, carry]
  ring

/-- The element `((b + z) ^ p - b ^ p) / p`, for `z` in the ideal. -/
def powerDifference (p : ℕ) (b z : A) : A :=
  carry p z b + ((p - 1).factorial : A) * h p z

/-- The cocycle identity for `((b + z) ^ p - b ^ p) / p`. -/
theorem powerDifference_add (hp : p.Prime) (b : A) (hz : z ∈ I) (hw : w ∈ I) :
    powerDifference h p b (z + w) = powerDifference h p (b + z) w + powerDifference h p b z := by
  rw [powerDifference, factorial_mul_dpow_add h hp hz hw, powerDifference, powerDifference]
  linear_combination carry_add_carry hp z w b

theorem powerDifference_zero (hp : p.Prime) (b : A) : powerDifference h p b 0 = 0 := by
  have h1 := powerDifference_add h hp b I.zero_mem I.zero_mem
  rwa [add_zero, add_zero, right_eq_add] at h1

/-- The value at an element with square zero. -/
theorem powerDifference_of_sq_eq_zero (hp : p.Prime) (b : A) (hz : z ^ 2 = 0) (hz' : h p z = 0) :
    powerDifference h p b z = b ^ (p - 1) * z := by
  rw [powerDifference, hz', mul_zero, add_zero, carry,
    sum_eq_single_of_mem 1 (mem_Ioo.2 ⟨one_pos, hp.one_lt⟩) fun k hk hk1 => ?_, pow_one,
    Nat.choose_one_right, Nat.div_self hp.pos, Nat.cast_one, mul_one, mul_comm]
  rw [pow_eq_zero_of_le (by have := (mem_Ioo.1 hk).1; omega) hz, zero_mul, zero_mul]

/-- Maps that keep the divided powers keep `((b + z) ^ p - b ^ p) / p`. -/
theorem map_powerDifference {B : Type*} [CommRing B] {J : Ideal B} {h' : DividedPowers J}
    {f : A →+* B} (hf : h.IsDPMorphism h' f) (b : A) (hz : z ∈ I) :
    f (powerDifference h p b z) = powerDifference h' p (f b) (f z) := by
  rw [powerDifference, map_add, map_carry, map_mul, map_natCast, ← hf.dpow_comp z hz,
    powerDifference]

end ComplementaryLemmas.DividedPowerLog
