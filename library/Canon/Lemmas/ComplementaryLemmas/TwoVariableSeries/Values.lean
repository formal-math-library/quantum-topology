/-
Values of two-variable series at the powers of `q`.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Tactic.LinearCombination

/-!
# Values of two-variable series at `x = q^n`

A series `∑ φ_k x^{k/2}` with finitely many terms, whose coefficients are series in rational powers
of `q`, has a value at `x = q^n` for every integer `n`.  Substituting `q x` for `x` shifts `n` by
one, and multiplying by `x` multiplies the value by `q^n`.

## Main results

* `ComplementaryLemmas.TwoVariableSeries.zpow_eq_single`: the powers of `q^{1/2}`.
* `ComplementaryLemmas.TwoVariableSeries.finsum_substitution`: the value after both operations.
-/

namespace ComplementaryLemmas.TwoVariableSeries

/-- The powers of `q^{1/2}` in the units of the series in rational powers of `q`. -/
theorem zpow_eq_single (t : (HahnSeries ℚ ℚ)ˣ)
    (ht : (t : HahnSeries ℚ ℚ) = HahnSeries.single (1 / 2) 1) (n : ℤ) :
    ((t ^ n : (HahnSeries ℚ ℚ)ˣ) : HahnSeries ℚ ℚ) = HahnSeries.single ((n : ℚ) / 2) 1 := by
  have hi : ((t⁻¹ : (HahnSeries ℚ ℚ)ˣ) : HahnSeries ℚ ℚ) = HahnSeries.single (-(1 / 2)) 1 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [ht, HahnSeries.single_mul_single]; simp)
  induction n using Int.induction_on with
  | zero => simp
  | succ n h =>
    rw [zpow_add_one, Units.val_mul, h, ht, HahnSeries.single_mul_single, mul_one]
    exact congrArg (HahnSeries.single · 1) (by push_cast; ring)
  | pred n h =>
    rw [zpow_sub_one, Units.val_mul, h, hi, HahnSeries.single_mul_single, mul_one]
    exact congrArg (HahnSeries.single · 1) (by push_cast; ring)

/-- If `q^j x` is substituted for `x` in `∑ φ_k x^{k/2}` and the result multiplied by `c x^i`, then
the value at `x = q^n` is `c q^{n i}` times the value of the series at `x = q^{n+j}`. -/
theorem finsum_substitution (φ : ℤ → HahnSeries ℚ ℚ) (c : HahnSeries ℚ ℚ) (i j n : ℤ) :
    ∑ᶠ k : ℤ, c * HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) * φ (k - 2 * i) *
        HahnSeries.single ((n : ℚ) * k / 2) (1 : ℚ) =
      c * HahnSeries.single ((n : ℚ) * i) (1 : ℚ) *
        ∑ᶠ k : ℤ, φ k * HahnSeries.single (((n : ℚ) + j) * k / 2) (1 : ℚ) := by
  rw [← finsum_comp_equiv (Equiv.addRight (2 * i)), mul_finsum]
  refine finsum_congr fun k => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have h {a b a' b' : ℚ} (h : a + b = a' + b') : HahnSeries.single a (1 : ℚ) *
      HahnSeries.single b 1 = HahnSeries.single a' 1 * HahnSeries.single b' 1 := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, h]
  linear_combination (c * φ k) * h (a := (j : ℚ) * (((k + 2 * i : ℤ) : ℚ) - 2 * i) / 2)
    (b := n * ((k + 2 * i : ℤ) : ℚ) / 2) (a' := n * i) (b' := (n + j) * k / 2)
    (by push_cast; ring)

end ComplementaryLemmas.TwoVariableSeries
