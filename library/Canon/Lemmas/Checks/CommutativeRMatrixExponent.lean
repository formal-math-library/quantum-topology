/-
The terms of the exponent of the commutative R-matrix at roots of unity.
-/
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix

/-!
# The exponent of the commutative R-matrix

The coefficient of `ζ^m` in the exponent of the commutative R-matrix of the quantum loop algebra
has the denominator `q^(ml) - q^(-ml)`. Off the unit circle no denominator with `m, l ≥ 1` vanishes;
where one does, the term of the exponent is `0`.

## Main results

* `zpow_ne_zpow_neg`: the denominators do not vanish off the unit circle.
* `logRMatrixCoeff_eq_zero`: the term is zero where the denominator vanishes.
-/

namespace Checks.CommutativeRMatrixExponent

open QuantumGroup QuantumGroup.QuantumAffine

/-- For `|q| ≠ 1` the powers `q^n` and `q^(-n)` with `n ≥ 1` are different. -/
theorem zpow_ne_zpow_neg {q : ℂˣ} (hq : ‖(q : ℂ)‖ ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    (q : ℂ) ^ (n : ℤ) ≠ (q : ℂ) ^ (-(n : ℤ)) := by
  intro h
  refine hq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_ne_zero two_ne_zero hn)).mp ?_)
  have h' : (q : ℂ) ^ (2 * n) = 1 := by
    rw [zpow_neg, zpow_natCast] at h
    rw [two_mul, pow_add]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ (pow_ne_zero _ q.ne_zero)
  rw [← norm_pow, h', norm_one]

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- Where `q^(ml) = q^(-ml)`, the term of degree `m` of the exponent is `0`. -/
theorem logRMatrixCoeff_eq_zero {l m : ℕ} (c : I → I → LaurentPolynomial ℤ)
    (h : (q : ℂ) ^ ((m * l : ℕ) : ℤ) = (q : ℂ) ^ (-((m * l : ℕ) : ℤ))) :
    logRMatrixCoeff C q V W l c m = 0 := by
  rw [logRMatrixCoeff]
  split_ifs with hm
  · rfl
  · simp only [h, sub_self, div_zero, zero_smul, Finset.sum_const_zero, neg_zero]

end Checks.CommutativeRMatrixExponent
