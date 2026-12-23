import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Smoothing a continuous function by averages

A continuous function on a finite-dimensional normed space is approximated by smooth functions, its
averages over small balls.  An average inherits what holds for all values in the ball, or for all
differences of values at two points with a common difference, if it says that they lie in a closed
convex set.

## Main results

* `Continuous.exists_contDiff_average_mem`: the smooth averages.
* `Continuous.exists_contDiff_average`: the same for closed balls.
-/

open Set Metric MeasureTheory
open scoped ContDiff Convolution NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}

/-- **Smoothing by averages.**  For a continuous function `f` on a finite-dimensional space and a
radius `r > 0` there is a smooth function `g` of averages of `f` over the balls of radius `r`: a
combination of two values of `g` lies in each closed convex set that contains the combinations of
the values of `f` at the translates of the two points. -/
theorem Continuous.exists_contDiff_average_mem (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ (x y : E) (a b : ℝ) (S : Set F), Convex ℝ S → IsClosed S →
      (∀ t ∈ ball (0 : E) r, a • f (x - t) + b • f (y - t) ∈ S) → a • g x + b • g y ∈ S := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  have hφ : Continuous (φ.normed μ) := φ.continuous_normed
  have hint : ∀ h : E → F, Continuous h → Integrable (fun t => φ.normed μ t • h t) μ := fun h hh =>
    (hφ.smul hh).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right
  let p : E → ℝ≥0 := fun t => ⟨φ.normed μ t, φ.nonneg_normed t⟩
  have hp : Measurable p := (hφ.subtype_mk _).measurable
  have hν : IsProbabilityMeasure (μ.withDensity fun t => p t) := ⟨by
    have h1 := ofReal_integral_eq_lintegral_ofReal (μ := μ)
      (hφ.integrable_of_hasCompactSupport φ.hasCompactSupport_normed)
      (Filter.Eventually.of_forall fun t => φ.nonneg_normed t)
    rw [φ.integral_normed, ENNReal.ofReal_one] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]
    exact lintegral_congr fun t => (ENNReal.ofReal_coe_nnreal (p := p t)).symm⟩
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.locallyIntegrable,
    fun x y a b S hS hSc h => ?_⟩
  have hc : Continuous fun t => a • f (x - t) + b • f (y - t) := by fun_prop
  have h1 := hS.integral_mem (μ := μ.withDensity fun t => p t)
    (f := fun t => a • f (x - t) + b • f (y - t)) hSc ((ae_withDensity_iff hp.coe_nnreal_ennreal).2
      (Filter.Eventually.of_forall fun t ht => h t ?_))
    ((integrable_withDensity_iff_integrable_smul hp).2 (hint _ hc))
  · rw [integral_withDensity_eq_integral_smul hp] at h1
    have h2 : ∫ t, p t • (a • f (x - t) + b • f (y - t)) ∂μ =
        a • (∫ t, φ.normed μ t • f (x - t) ∂μ) + b • ∫ t, φ.normed μ t • f (y - t) ∂μ := by
      rw [← integral_smul, ← integral_smul, ← integral_add
        (by exact (hint (fun t => f (x - t)) (by fun_prop)).smul a)
        (by exact (hint (fun t => f (y - t)) (by fun_prop)).smul b)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      change φ.normed μ t • (a • f (x - t) + b • f (y - t)) = _
      rw [smul_add, smul_comm _ a, smul_comm _ b]
    exact h2 ▸ h1
  · rw [← φ.support_normed_eq (μ := μ)]
    exact fun h0 => ht (ENNReal.coe_eq_zero.2 (NNReal.eq h0))

/-- Smoothing by averages, with closed balls: if all values of `f` on the ball of radius `r` around
`x` are near a vector, then so is `g x`, and if all differences of the values at the translates of
`x` and `y` are near a vector, then so is `g x - g y`. -/
theorem Continuous.exists_contDiff_average (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ (x : E) (A : F) (δ : ℝ), (∀ t ∈ ball (0 : E) r, ‖f (x - t) - A‖ ≤ δ) → ‖g x - A‖ ≤ δ) ∧
      ∀ (x y : E) (A : F) (δ : ℝ), (∀ t ∈ ball (0 : E) r, ‖f (x - t) - f (y - t) - A‖ ≤ δ) →
        ‖g x - g y - A‖ ≤ δ := by
  obtain ⟨g, hg, h⟩ := hf.exists_contDiff_average_mem hr
  refine ⟨g, hg, fun x A δ hx => ?_, fun x y A δ hxy => ?_⟩
  · have := h x x 1 0 (closedBall A δ) (convex_closedBall A δ) isClosed_closedBall fun t ht => by
      rw [mem_closedBall_iff_norm, one_smul, zero_smul, add_zero]
      exact hx t ht
    rwa [mem_closedBall_iff_norm, one_smul, zero_smul, add_zero] at this
  · have := h x y 1 (-1) (closedBall A δ) (convex_closedBall A δ) isClosed_closedBall fun t ht => by
      rw [mem_closedBall_iff_norm, one_smul, neg_one_smul, ← sub_eq_add_neg]
      exact hxy t ht
    rwa [mem_closedBall_iff_norm, one_smul, neg_one_smul, ← sub_eq_add_neg] at this
