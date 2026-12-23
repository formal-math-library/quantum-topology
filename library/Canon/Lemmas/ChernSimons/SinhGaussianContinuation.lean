/-
Continuation and special values of the sinh-Gaussian eigenvalue integral.
-/
import Canon.Lemmas.ChernSimons.SinhGaussian
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Continuation of the sinh-Gaussian eigenvalue integral

* `SinhGaussian.differentiableOn_closedForm`: the closed form is holomorphic on the slit plane.
* `SinhGaussian.eqOn_slitPlane`: it is the only holomorphic extension of the integral.
* `SinhGaussian.closedForm_coupling`: its value at `g = 2 π i / K`.
-/

open Complex Finset MeasureTheory
open scoped Real

namespace SinhGaussian

/-- The closed form is holomorphic on the complex plane without the closed negative half line. -/
theorem differentiableOn_closedForm (N : ℕ) : DifferentiableOn ℂ (closedForm N) slitPlane := by
  intro g hg
  have h : (2 * π * g : ℂ) ∈ slitPlane := by
    have e : (2 * π * g : ℂ) = ((2 * π : ℝ) : ℂ) * g := by push_cast; ring
    rw [mem_slitPlane_iff] at hg ⊢
    rw [e, re_ofReal_mul, im_ofReal_mul]
    rcases hg with h | h
    · exact Or.inl (mul_pos (by positivity) h)
    · exact Or.inr (mul_ne_zero (by positivity) h)
  refine DifferentiableAt.differentiableWithinAt ?_
  have hp : DifferentiableAt ℂ (fun g : ℂ => ((2 * π * g : ℂ)) ^ (1 / 2 : ℂ)) g :=
    DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) h
  unfold closedForm
  exact ((((differentiableAt_const _).mul (hp.pow N)).mul (by fun_prop)).mul (by fun_prop))

/-- The right half plane lies in the slit plane. -/
theorem halfPlane_subset_slitPlane : {g : ℂ | 0 < g.re} ⊆ slitPlane :=
  fun _ hg => mem_slitPlane_iff.2 (Or.inl hg)

/-- On the right half plane the closed form is the integral. -/
theorem integral_eq_closedForm {N : ℕ} {g : ℂ} (hg : 0 < g.re) :
    ∫ v : Fin N → ℝ, integrand g 0 v = closedForm N g := by
  simpa using integral_eq (N := N) hg 0

/-- The integral is holomorphic on the right half plane. -/
theorem differentiableOn_integral (N : ℕ) :
    DifferentiableOn ℂ (fun g => ∫ v : Fin N → ℝ, integrand g 0 v) {g : ℂ | 0 < g.re} :=
  ((differentiableOn_closedForm N).mono halfPlane_subset_slitPlane).congr
    fun _ hg => integral_eq_closedForm hg

/-- A holomorphic function on the slit plane that agrees with the integral on the right half plane
is the closed form. -/
theorem eqOn_slitPlane {N : ℕ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F slitPlane)
    (h : ∀ g : ℂ, 0 < g.re → F g = ∫ v : Fin N → ℝ, integrand g 0 v) :
    Set.EqOn F (closedForm N) slitPlane := by
  refine (hF.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_closedForm N).analyticOnNhd isOpen_slitPlane)
    ((starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected)
    one_mem_slitPlane ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (0 : ℝ) < (1 : ℂ).re by simp)] with g hg
  rw [h g hg, integral_eq_closedForm hg]

/-- The number of pairs `i < j` in `Fin N`, twice. -/
theorem two_mul_card_pairs (N : ℕ) :
    (2 : ℂ) * ∑ i : Fin N, ((Ioi i).card : ℂ) = (N : ℂ) * ((N : ℂ) - 1) := by
  have h := sum_pairs_add (N := N) fun _ => (1 : ℂ)
  simp only [one_add_one_eq_two, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at h
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => mul_comm (2 : ℂ) _, h]
  ring

/-- The square root of `2 π g` at `g = 2 π i / K`. -/
theorem sqrt_two_pi_coupling {K : ℝ} (hK : 0 < K) :
    (2 * π * (2 * π * I / K) : ℂ) ^ (1 / 2 : ℂ) =
      2 * π * (K : ℂ) ^ (-(1 / 2) : ℂ) * exp (I * π / 4) := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  have hr : 0 < 4 * π ^ 2 / K := by positivity
  rw [show (2 * π * (2 * π * I / K) : ℂ) = ((4 * π ^ 2 / K : ℝ) : ℂ) * I by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') I_ne_zero),
    log_ofReal_mul hr I_ne_zero, log_I, cpow_def_of_ne_zero hK',
    ← ofReal_log hK.le, Real.log_div (by positivity) hK.ne',
    show (2 * π : ℂ) = exp ((Real.log (2 * π) : ℝ) : ℂ) by
      rw [← ofReal_exp, Real.exp_log (by positivity)]; push_cast; rfl,
    ← exp_add, ← exp_add, show (4 * π ^ 2 : ℝ) = (2 * π) ^ 2 by ring, Real.log_pow]
  congr 1
  push_cast
  ring

/-- The value of the continuation at the coupling `g = 2 π i / K`, in terms of sines. -/
theorem closedForm_coupling (N : ℕ) {K : ℝ} (hK : 0 < K) :
    closedForm N (2 * π * I / K) =
      (N.factorial : ℂ) * (2 * π : ℂ) ^ N * exp (I * π * (N : ℂ) ^ 2 / 4) *
        exp (2 * π * I / K * ((N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12)) *
          ((K : ℂ) ^ (-((N : ℂ) / 2)) *
            ∏ i : Fin N, ∏ j ∈ Ioi i, ((2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / K) : ℝ) : ℂ)) := by
  have hsinh : ∀ i j : Fin N, (2 * sinh (2 * π * I / K * ((j : ℂ) - (i : ℂ)) / 2) : ℂ) =
      I * ((2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / K) : ℝ) : ℂ) := fun i j => by
    rw [show (2 * π * I / K * ((j : ℂ) - (i : ℂ)) / 2 : ℂ) =
      ((π * ((j : ℝ) - (i : ℝ)) / K : ℝ) : ℂ) * I by push_cast; ring, sinh_mul_I]
    push_cast
    ring
  have hI : ∏ i : Fin N, I ^ (Ioi i).card = exp (I * π * ((N : ℂ) * ((N : ℂ) - 1)) / 4) := by
    have h1 : ∀ n : ℕ, I ^ n = exp ((n : ℂ) * (π / 2 * I)) := fun n => by
      rw [exp_nat_mul, exp_pi_div_two_mul_I]
    simp only [h1, ← exp_sum, ← Finset.sum_mul, ← two_mul_card_pairs]
    congr 1
    ring
  simp only [closedForm, sqrt_two_pi_coupling hK, hsinh, Finset.prod_mul_distrib,
    Finset.prod_const, hI, mul_pow, ← cpow_nat_mul]
  rw [← exp_nat_mul, show ((N : ℂ) * -(1 / 2)) = -((N : ℂ) / 2) by ring,
    show I * π * (N : ℂ) ^ 2 / 4 = (N : ℂ) * (I * π / 4) +
      I * π * ((N : ℂ) * ((N : ℂ) - 1)) / 4 by ring, exp_add]
  ring

end SinhGaussian
