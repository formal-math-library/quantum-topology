/-
The sinh-Gaussian integral as the partition function of the Stieltjes–Wigert ensemble.
-/
import Canon.Lemmas.ChernSimons.SinhGaussian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The Stieltjes–Wigert ensemble

With `xᵢ = exp uᵢ` the log-normal ensemble with the squared Vandermonde product becomes the
sinh-Gaussian integral with the linear shift `N`.

* `SinhGaussian.integrableOn_logNormal`: the ensemble converges absolutely for `0 < Re g`.
* `SinhGaussian.integral_logNormal`: its partition function is `exp (N³ g / 2)` times the
  sinh-Gaussian integral.
-/

open Complex Finset MeasureTheory
open scoped Real

namespace SinhGaussian

variable {N : ℕ}

/-- The weight of the ensemble at a point of `ℝ^N`. -/
noncomputable def logNormal (g : ℂ) (x : Fin N → ℝ) : ℂ :=
  (∏ i, ∏ j ∈ Ioi i, ((x i : ℂ) - (x j : ℂ)) ^ 2) *
    ∏ i, exp (-((Real.log (x i) : ℝ) : ℂ) ^ 2 / (2 * g))

/-- The coordinatewise exponential. -/
noncomputable def expMap (u : Fin N → ℝ) : Fin N → ℝ := fun i => Real.exp (u i)

/-- The coordinatewise exponential maps `ℝ^N` onto the positive orthant. -/
theorem range_expMap : Set.range (expMap (N := N)) = {x | ∀ i, 0 < x i} := by
  ext x
  exact ⟨fun ⟨u, hu⟩ i => hu ▸ Real.exp_pos _,
    fun hx => ⟨fun i => Real.log (x i), funext fun i => Real.exp_log (hx i)⟩⟩

/-- The coordinatewise exponential is injective. -/
theorem expMap_injective : Function.Injective (expMap (N := N)) :=
  fun _ _ h => funext fun i => Real.exp_injective (congrFun h i)

/-- Its derivative. -/
noncomputable def expMapDeriv (u : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  .pi fun i => (Real.exp (u i) • ContinuousLinearMap.id ℝ ℝ).comp (.proj i)

/-- The derivative of the coordinatewise exponential. -/
theorem hasFDerivAt_expMap (u : Fin N → ℝ) : HasFDerivAt expMap (expMapDeriv u) u := by
  refine hasFDerivAt_pi.2 fun i => ?_
  exact ((Real.hasDerivAt_exp (u i)).hasFDerivAt.congr_fderiv (by ext; simp)).comp u
    (hasFDerivAt_apply i u)

/-- The Jacobian of the coordinatewise exponential. -/
theorem det_expMapDeriv (u : Fin N → ℝ) : (expMapDeriv u).det = ∏ i, Real.exp (u i) := by
  rw [expMapDeriv, ContinuousLinearMap.det_pi]
  simp [ContinuousLinearMap.det]

/-- The Jacobian times the weight is the integrand with the shift `N`. -/
theorem jacobian_smul_logNormal (g : ℂ) (u : Fin N → ℝ) :
    |(expMapDeriv u).det| • logNormal g (expMap u) = integrand g (N : ℂ) u := by
  have h : ∀ i j : Fin N, (exp (u i : ℂ) - exp (u j : ℂ)) ^ 2 =
      exp ((u i : ℂ) + u j) * (2 * sinh (((u i : ℂ) - u j) / 2)) ^ 2 := fun i j => by
    rw [exp_sub_exp_eq (u j : ℂ) (u i : ℂ), mul_pow, ← exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [det_expMapDeriv, abs_of_pos (prod_pos fun i _ => Real.exp_pos _), real_smul]
  simp only [logNormal, expMap, Real.log_exp, h, integrand, ofReal_exp,
    Finset.prod_mul_distrib, ← exp_sum, Complex.ofReal_sum, ← Real.exp_sum, sum_pairs_add]
  rw [← mul_assoc, ← mul_assoc, ← exp_add, mul_right_comm, ← exp_add]
  congr 2
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

/-- The ensemble converges absolutely on the right half plane. -/
theorem integrableOn_logNormal {g : ℂ} (hg : 0 < g.re) :
    IntegrableOn (logNormal g) {x : Fin N → ℝ | ∀ i, 0 < x i} := by
  rw [← range_expMap, ← Set.image_univ, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume MeasurableSet.univ (fun u _ => (hasFDerivAt_expMap u).hasFDerivWithinAt)
    expMap_injective.injOn]
  simp only [jacobian_smul_logNormal, integrableOn_univ]
  exact integrable_integrand hg _

/-- **The Stieltjes–Wigert partition function and the sinh-Gaussian integral.** -/
theorem integral_logNormal {g : ℂ} (hg : 0 < g.re) :
    ∫ x in {x : Fin N → ℝ | ∀ i, 0 < x i}, logNormal g x =
      exp ((N : ℂ) ^ 3 * g / 2) * ∫ v : Fin N → ℝ, integrand g 0 v := by
  rw [← range_expMap, ← Set.image_univ, integral_image_eq_integral_abs_det_fderiv_smul
    volume MeasurableSet.univ (fun u _ => (hasFDerivAt_expMap u).hasFDerivWithinAt)
    expMap_injective.injOn]
  simp only [jacobian_smul_logNormal, setIntegral_univ, integral_eq hg]
  rw [show (N : ℂ) * g * 0 ^ 2 / 2 = 0 by ring, exp_zero, one_mul]
  congr 2
  ring

end SinhGaussian
