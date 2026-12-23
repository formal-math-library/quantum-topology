/-
The differential equation of a Gaussian in several variables.
-/
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The differential equation of a Gaussian in several variables

A function on `ℂ^n` whose partial derivatives are `∂S/∂p_i = 2 (∑ T_ij p_j) S` is the Gaussian
`S 0 · exp (∑ p_i T_ij p_j)`.

## Main results

* `ComplementaryLemmas.eq_mul_exp_of_deriv_update`: the solution of the equation.
-/

open Complex

namespace ComplementaryLemmas

/-- A differentiable function with the partial derivatives of a Gaussian is a Gaussian. -/
theorem eq_mul_exp_of_deriv_update {n : Type*} [Fintype n] [DecidableEq n] {S : (n → ℂ) → ℂ}
    (hS : Differentiable ℂ S) {T : n → n → ℂ}
    (h : ∀ p i, deriv (fun t => S (Function.update p i t)) (p i) = 2 * (∑ j, T i j * p j) * S p)
    (p : n → ℂ) : S p = S 0 * cexp (∑ i, ∑ j, p i * T i j * p j) := by
  set Q : ℂ := ∑ i, ∑ j, p i * T i j * p j with hQ
  have h1 : ∀ q i, fderiv ℂ S q (Pi.single i 1) = 2 * (∑ j, T i j * q j) * S q := fun q i => by
    have h2 : HasDerivAt (fun t => S (Function.update q i t)) (fderiv ℂ S q (Pi.single i 1))
        (q i) := by
      refine HasFDerivAt.comp_hasDerivAt (q i) ?_ (hasDerivAt_update q i (q i))
      rw [Function.update_eq_self]
      exact (hS q).hasFDerivAt
    rw [← h q i, h2.deriv]
  have h2 : ∀ t : ℂ, HasDerivAt (fun t : ℂ => S (t • p)) (2 * t * Q * S (t • p)) t := fun t => by
    have h3 : HasDerivAt (fun t : ℂ => t • p) p t := by
      simpa using (hasDerivAt_id t).smul_const p
    refine ((hS (t • p)).hasFDerivAt.comp_hasDerivAt t h3).congr_deriv ?_
    have h4 : p = ∑ i, p i • Pi.single i (1 : ℂ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h4]
    rw [map_sum, hQ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← h4, h1, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  have h3 : ∀ t : ℂ, HasDerivAt (fun t : ℂ => S (t • p) * cexp (-(t ^ 2 * Q))) 0 t := fun t => by
    have h4 : HasDerivAt (fun t : ℂ => -(t ^ 2 * Q)) (-(2 * t * Q)) t := by
      simpa using ((hasDerivAt_pow 2 t).mul_const Q).fun_neg
    refine ((h2 t).mul h4.cexp).congr_deriv ?_
    ring
  have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) 1 0
  simp only [one_smul, one_pow, one_mul, zero_smul] at h4
  rw [show (-((0 : ℂ) ^ 2 * Q)) = 0 by ring, Complex.exp_zero, mul_one] at h4
  rw [← h4, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end ComplementaryLemmas
