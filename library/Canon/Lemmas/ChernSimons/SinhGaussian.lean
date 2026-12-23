/-
Closed form of the Gaussian eigenvalue integral of squared hyperbolic sines.
-/
import Canon.Lemmas.ChernSimons.SinhVandermonde
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.GroupTheory.Perm.Fin

/-!
# The sinh-Gaussian eigenvalue integral

For `0 < Re g` and a linear shift `m`, the integral over `ℝ^N` of
`exp (-∑ vᵢ² / (2 g) + m ∑ vᵢ) ∏ i<j (2 sinh ((vᵢ - vⱼ) / 2))²` is
`exp (N g m² / 2)` times
`N! (2 π g)^(N/2) exp (g N (N² - 1) / 12) ∏ i<j 2 sinh (g (j - i) / 2)`.

* `SinhGaussian.integral_eq`: this evaluation.
* `SinhGaussian.integrable_integrand`: absolute convergence.
-/

open Complex Finset Matrix MeasureTheory
open scoped Real

namespace SinhGaussian

variable {N : ℕ}

/-- The value of the Gaussian integral of the squared Weyl denominator of `U(N)`, a holomorphic
function of `g` away from the cut of the square root. -/
noncomputable def closedForm (N : ℕ) (g : ℂ) : ℂ :=
  (N.factorial : ℂ) * ((2 * π * g) ^ (1 / 2 : ℂ)) ^ N *
    exp (g * ((N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12)) *
      ∏ i : Fin N, ∏ j ∈ Ioi i, 2 * sinh (g * ((j : ℂ) - (i : ℂ)) / 2)

/-- The integrand: a Gaussian with a linear shift times the squared Weyl denominator. -/
noncomputable def integrand (g m : ℂ) (v : Fin N → ℝ) : ℂ :=
  exp (-(∑ i, (v i : ℂ) ^ 2) / (2 * g) + m * ∑ i, (v i : ℂ)) *
    ∏ i, ∏ j ∈ Ioi i, (2 * sinh (((v i : ℂ) - (v j : ℂ)) / 2)) ^ 2

/-- A summand of the integrand, indexed by two permutations. -/
noncomputable def term (g m : ℂ) (σ τ : Equiv.Perm (Fin N)) (v : Fin N → ℝ) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
    exp (-(2 * g)⁻¹ * ∑ i, (v i : ℂ) ^ 2 +
      ∑ i, (centred (σ i) + centred (τ i) + m) * (v i : ℂ))

/-- The Weyl denominator is the alternating sum of exponentials over the permutations. -/
theorem prod_sinh_eq_sum (u : Fin N → ℂ) :
    ∏ i, ∏ j ∈ Ioi i, 2 * sinh ((u j - u i) / 2) =
      ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * exp (∑ i, centred (σ i) * u i) := by
  rw [← det_exp_centred_eq_prod, ← det_transpose, det_apply']
  simp [exp_sum]

/-- The integrand is the sum of its Gaussian summands. -/
theorem integrand_eq_sum (g m : ℂ) :
    (integrand g m : (Fin N → ℝ) → ℂ) = fun v => ∑ σ, ∑ τ, term g m σ τ v := by
  funext v
  have h : ∏ i, ∏ j ∈ Ioi i, (2 * sinh (((v i : ℂ) - (v j : ℂ)) / 2)) ^ 2 =
      (∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * exp (∑ i, centred (σ i) * (v i : ℂ))) ^ 2 := by
    rw [← prod_sinh_eq_sum]
    simp only [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← neg_sub (v j : ℂ) (v i : ℂ), neg_div, sinh_neg]
    ring
  rw [integrand, h, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have e : exp (-(2 * g)⁻¹ * ∑ i, (v i : ℂ) ^ 2 +
      ∑ i, (centred (σ i) + centred (τ i) + m) * (v i : ℂ)) =
      exp (-(∑ i, (v i : ℂ) ^ 2) / (2 * g) + m * ∑ i, (v i : ℂ)) *
        (exp (∑ i, centred (σ i) * (v i : ℂ)) * exp (∑ i, centred (τ i) * (v i : ℂ))) := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← exp_add]
    congr 1
    ring
  rw [term, e]
  ring

/-- The real part of `(2 g)⁻¹` is positive on the right half plane. -/
theorem re_inv_two_mul_pos {g : ℂ} (hg : 0 < g.re) : 0 < (2 * g)⁻¹.re := by
  have h : 0 < (2 * g).re := by simpa using hg
  rw [inv_re]
  exact div_pos h (normSq_pos.2 fun h0 => by simp [h0] at h)

/-- Each summand is integrable. -/
theorem integrable_term {g : ℂ} (hg : 0 < g.re) (m : ℂ) (σ τ : Equiv.Perm (Fin N)) :
    Integrable (term g m σ τ) :=
  (GaussianFourier.integrable_cexp_neg_mul_sum_add (re_inv_two_mul_pos hg) _).const_mul _

/-- The eigenvalue integral converges absolutely on the right half plane. -/
theorem integrable_integrand {g : ℂ} (hg : 0 < g.re) (m : ℂ) :
    Integrable (integrand g m : (Fin N → ℝ) → ℂ) := by
  rw [integrand_eq_sum]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    integrable_term hg m σ τ

/-- The double alternating sum of the Gaussian values is `N!` times a determinant. -/
theorem sum_perm_exp_eq (g m : ℂ) :
    ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          exp (g / 2 * ∑ i, (centred (σ i) + centred (τ i) + m) ^ 2) =
      exp ((N : ℂ) * g * m ^ 2 / 2) * ((N.factorial : ℂ) *
        exp (g * ∑ k : Fin N, centred k ^ 2) *
          ∏ i : Fin N, ∏ j ∈ Ioi i, 2 * sinh (g * ((j : ℂ) - (i : ℂ)) / 2)) := by
  have hdet : ∑ π' : Equiv.Perm (Fin N), ((Equiv.Perm.sign π' : ℤ) : ℂ) *
      exp (∑ k, centred (π' k) * (g * centred k)) =
      ∏ i : Fin N, ∏ j ∈ Ioi i, 2 * sinh (g * ((j : ℂ) - (i : ℂ)) / 2) := by
    rw [← prod_sinh_eq_sum]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    congr 3
    simp only [centred]
    ring
  have hσ : ∀ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        exp (g / 2 * ∑ i, (centred (σ i) + centred (τ i) + m) ^ 2) =
      exp ((N : ℂ) * g * m ^ 2 / 2) * exp (g * ∑ k : Fin N, centred k ^ 2) *
        ∑ π' : Equiv.Perm (Fin N), ((Equiv.Perm.sign π' : ℤ) : ℂ) *
          exp (∑ k, centred (π' k) * (g * centred k)) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulRight σ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun π' _ => ?_
    have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hc : ∑ i, (centred (σ i) + centred (π' (σ i)) + m) ^ 2 =
        2 * (∑ k : Fin N, centred k ^ 2) + 2 * (∑ k, centred (π' k) * centred k) +
          (N : ℂ) * m ^ 2 := by
      rw [Equiv.sum_comp σ fun k => (centred k + centred (π' k) + m) ^ 2]
      simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Equiv.sum_comp π', Equiv.sum_comp π' fun k => centred k ^ 2, sum_centred,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
        mul_assoc, mul_comm (centred (π' _))]
      ring
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, map_mul,
      Units.val_mul, Int.cast_mul]
    rw [hc, show g / 2 * (2 * (∑ k : Fin N, centred k ^ 2) +
        2 * (∑ k, centred (π' k) * centred k) + (N : ℂ) * m ^ 2) =
      (N : ℂ) * g * m ^ 2 / 2 + (g * ∑ k : Fin N, centred k ^ 2) +
        g * ∑ k, centred (π' k) * centred k by ring, exp_add, exp_add,
      Finset.mul_sum (a := g) (f := fun k => centred (π' k) * centred k)]
    simp only [← mul_left_comm g]
    linear_combination (((Equiv.Perm.sign π' : ℤ) : ℂ) * exp ((N : ℂ) * g * m ^ 2 / 2) *
      exp (g * ∑ k : Fin N, centred k ^ 2) *
        exp (∑ k, g * (centred (π' k) * centred k))) * hs
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, hdet, nsmul_eq_mul]
  ring

/-- **Evaluation of the sinh-Gaussian eigenvalue integral with a linear shift.** -/
theorem integral_eq {g : ℂ} (hg : 0 < g.re) (m : ℂ) :
    ∫ v : Fin N → ℝ, integrand g m v =
      exp ((N : ℂ) * g * m ^ 2 / 2) * closedForm N g := by
  have h : ∀ σ τ : Equiv.Perm (Fin N), ∫ v, term g m σ τ v =
      ((2 * π * g) ^ (1 / 2 : ℂ)) ^ N *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          exp (g / 2 * ∑ i, (centred (σ i) + centred (τ i) + m) ^ 2)) := fun σ τ => by
    simp only [term]
    rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sum_add
      (re_inv_two_mul_pos hg), Fintype.card_fin, ← cpow_nat_mul, div_inv_eq_mul,
      show (π : ℂ) * (2 * g) = 2 * π * g by ring, show ((N : ℂ) * (1 / 2)) = N / 2 by ring,
      show (∑ i, (centred (σ i) + centred (τ i) + m) ^ 2) / (4 * (2 * g)⁻¹) =
        g / 2 * ∑ i, (centred (σ i) + centred (τ i) + m) ^ 2 by field_simp; ring]
    ring
  rw [integrand_eq_sum, integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    integrable_term hg m σ τ]
  simp only [integral_finsetSum _ fun τ _ => integrable_term hg m _ τ, h, ← Finset.mul_sum,
    sum_perm_exp_eq, closedForm, sum_centred_sq]
  ring

end SinhGaussian
