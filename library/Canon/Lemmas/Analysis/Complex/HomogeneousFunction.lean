/-
Holomorphic functions on the punctured plane that are homogeneous.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Homogeneous holomorphic functions

A holomorphic function with `z f'(z) = c f(z)` for `z ≠ 0` is homogeneous of degree `c`.  So it is a
multiple of `z ^ c` if `c` is an integer, and zero otherwise.

## Main results

* `Complex.eq_mul_zpow_of_mul_deriv`
* `Complex.eq_zero_of_mul_deriv`
-/

namespace Complex

variable {f : ℂ → ℂ} {c z : ℂ}

/-- A function with `z f'(z) = c f(z)` is homogeneous of degree `c`. -/
theorem apply_exp_mul_of_mul_deriv (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z)
    (h : ∀ z ≠ 0, z * deriv f z = c * f z) (t : ℂ) (hz : z ≠ 0) :
    f (exp t * z) = exp (c * t) * f z := by
  have h1 (t : ℂ) : HasDerivAt (fun t => exp (-(c * t)) * f (exp t * z)) 0 t := by
    have ht : exp t * z ≠ 0 := mul_ne_zero (exp_ne_zero t) hz
    refine (((hasDerivAt_id' t).const_mul c).fun_neg.cexp.fun_mul
      ((hf _ ht).hasDerivAt.comp t ((hasDerivAt_exp t).mul_const z))).congr_deriv ?_
    rw [Function.comp_apply]
    linear_combination exp (-(c * t)) * h _ ht
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  simp only [mul_zero, neg_zero, exp_zero, one_mul] at h2
  rw [← h2, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- A function with `z f'(z) = c f(z)` is zero if `c` is not an integer. -/
theorem eq_zero_of_mul_deriv (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z)
    (h : ∀ z ≠ 0, z * deriv f z = c * f z) (hc : ∀ m : ℤ, c ≠ m) (hz : z ≠ 0) : f z = 0 := by
  have h1 := apply_exp_mul_of_mul_deriv hf h (2 * Real.pi * I) hz
  rw [exp_two_pi_mul_I, one_mul] at h1
  by_contra h0
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm))
  exact hc m (mul_right_cancel₀ two_pi_I_ne_zero hm)

/-- A function with `z f'(z) = m f(z)` for an integer `m` is a multiple of `z ^ m`. -/
theorem eq_mul_zpow_of_mul_deriv {m : ℤ} (hf : ∀ z ≠ 0, DifferentiableAt ℂ f z)
    (h : ∀ z ≠ 0, z * deriv f z = m * f z) (hz : z ≠ 0) : f z = f 1 * z ^ m := by
  have h1 := apply_exp_mul_of_mul_deriv hf h (log z) one_ne_zero
  rwa [exp_log hz, mul_one, exp_int_mul, exp_log hz, mul_comm] at h1

end Complex
