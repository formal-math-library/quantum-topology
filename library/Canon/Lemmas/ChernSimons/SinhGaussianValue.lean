/-
The sinh-Gaussian eigenvalue integral as a product of powers of `1 - q^j`.
-/
import Canon.Lemmas.ChernSimons.PairProduct
import Canon.Lemmas.ChernSimons.SinhGaussianContinuation

/-!
# The sinh-Gaussian eigenvalue integral in terms of `q`

With `q = exp (-g)`, the integral of `SinhGaussian.integral_eq_closedForm` divided by `(2π)^N` is
`(g / 2π)^(N/2) N! exp (g N (N² - 1) / 6) ∏ (1 - q^j)^(N - j)`, the product over `1 ≤ j < N`.
-/

open Complex Finset MeasureTheory
open scoped Real

namespace SinhGaussian

/-- The sum of the differences `j - i` over the pairs `i < j` in `Fin N`. -/
theorem sum_pairs_sub (N : ℕ) :
    ∑ i : Fin N, ∑ j ∈ Ioi i, ((j : ℂ) - (i : ℂ)) = (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : ∑ j : Fin N, ((j : ℂ) + 1) = (N : ℂ) * (N + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℂ) + 1) N]
      clear ih
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih]
        push_cast
        ring
    rw [Fin.sum_univ_succ, Fin.sum_Ioi_zero]
    simp only [Fin.sum_Ioi_succ, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub]
    rw [ih, h]
    ring

/-- The closed form with `q = exp (-g)`. -/
theorem closedForm_eq_prod_pow (N : ℕ) (g : ℂ) :
    closedForm N g = (N.factorial : ℂ) * ((2 * π * g) ^ (1 / 2 : ℂ)) ^ N *
      exp (g * N * ((N : ℂ) ^ 2 - 1) / 6) *
        ∏ j ∈ Icc 1 (N - 1), (1 - exp (-g) ^ j) ^ (N - j) := by
  have h : ∀ x : ℂ, 2 * sinh (g * x / 2) = exp (g / 2 * x) * (1 - exp (x * -g)) := fun x => by
    rw [two_sinh, mul_one_sub, ← exp_add]
    congr 2 <;> ring
  have hp := ChernSimons.prod_pairs_eq_prod_pow (fun x : ℝ => 1 - exp ((x : ℂ) * -g)) N
  simp only [ofReal_sub, ofReal_natCast, exp_nat_mul] at hp
  simp only [closedForm, h, prod_mul_distrib, ← exp_sum, ← mul_sum, sum_pairs_sub, hp]
  rw [mul_assoc, mul_assoc, ← mul_assoc (exp _), ← exp_add, ← mul_assoc, ← mul_assoc]
  congr 3
  ring

/-- The square root of `2πg`. -/
theorem sqrt_two_pi_mul {g : ℂ} (hg : g ≠ 0) :
    (2 * π * g) ^ (1 / 2 : ℂ) = 2 * π * (g / (2 * π)) ^ (1 / 2 : ℂ) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h0 : g / (2 * π) ≠ 0 := div_ne_zero hg (by exact_mod_cast hπ.ne')
  rw [show 2 * π * g = ((2 * π) ^ 2 : ℝ) * (g / (2 * π)) by
      push_cast
      field_simp,
    cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast (pow_pos hπ 2).ne') h0),
    log_ofReal_mul (pow_pos hπ 2) h0, add_mul, exp_add, ← cpow_def_of_ne_zero h0, Real.log_pow]
  congr 1
  rw [show ((((2 : ℕ) : ℝ) * Real.log (2 * π) : ℝ) : ℂ) * (1 / 2) = (Real.log (2 * π) : ℝ) by
    push_cast
    ring, ← ofReal_exp, Real.exp_log hπ]
  push_cast
  rfl

/-- The eigenvalue integral divided by `(2π)^N`, as a product over `1 ≤ j < N`. -/
theorem integral_div_eq_prod_pow {N : ℕ} {g : ℂ} (hg : 0 < g.re) :
    ((2 * π : ℂ) ^ N)⁻¹ * ∫ v : Fin N → ℝ, integrand g 0 v =
      ((g / (2 * π)) ^ (1 / 2 : ℂ)) ^ N * N.factorial * exp (g * N * ((N : ℂ) ^ 2 - 1) / 6) *
        ∏ j ∈ Icc 1 (N - 1), (1 - exp (-g) ^ j) ^ (N - j) := by
  have hπ : ((2 * π : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
  rw [integral_eq_closedForm hg, closedForm_eq_prod_pow, sqrt_two_pi_mul fun h => by simp [h] at hg,
    inv_mul_eq_iff_eq_mul₀ hπ, mul_pow]
  ring

end SinhGaussian
