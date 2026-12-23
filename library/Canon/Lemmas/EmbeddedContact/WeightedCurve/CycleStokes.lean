/-
Stokes' theorem for holomorphic curves and forms with linear factors.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCurve
import Canon.Lemmas.MicrolocalSheaf.Geometry.Cutoff

/-!
# Stokes' theorem for holomorphic cycles

A holomorphic cycle is given by a measure on its tangent vectors. The integral of `df ∧ dg` over it
vanishes for functions with compact support. It is enough that one of the functions has compact
support, so `g` may be linear; and there are versions for a function times a one-form with linear
coefficients.

## Main results

* `EmbeddedContact.IsHolomorphicCycle.integrable_of_norm_le`: functions of the points and the
  tangent planes are integrable.
* `EmbeddedContact.IsHolomorphicCycle.integral_linear`: the exterior product with a linear form.
* `EmbeddedContact.IsHolomorphicCycle.integral_bilinear`: a form with linear coefficients.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace EmbeddedContact

variable {Ω : Type*} [MeasurableSpace Ω] {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}
  {U : Set (ℂ × ℂ)} {ν : Measure Ω} {y v : Ω → ℂ × ℂ}

namespace IsHolomorphicCycle

/-- Functions of the points and tangent planes of a cycle are measurable. -/
theorem aestronglyMeasurable (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : ContinuousOn J U) {E : Type*} [TopologicalSpace E] {F : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → E}
    (hF : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ => F p.1 p.2.1 p.2.2) :
    AEStronglyMeasurable (fun t => F (y t) (v t) (J (y t) (v t))) ν := by
  have hy := h.aemeasurable_point.aestronglyMeasurable
  have hv := h.aemeasurable_vector.aestronglyMeasurable
  have hJy : AEStronglyMeasurable (J ∘ y) ν := by
    refine AEStronglyMeasurable.comp_aemeasurable ?_ h.aemeasurable_point
    have h₁ := hJ.aestronglyMeasurable (μ := ν.map y) hU.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem] at h₁
    exact (ae_map_iff h.aemeasurable_point hU.measurableSet).2 h.ae_mem
  have hJv := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hJy.prodMk hv)
  exact hF.comp_aestronglyMeasurable (hy.prodMk (hv.prodMk hJv))

/-- A quadratic function of the tangent vectors is integrable. -/
theorem integrable_of_norm_le (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : ContinuousOn J U) {E : Type*} [NormedAddCommGroup E] {F : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → E}
    (hF : Continuous fun p : (ℂ × ℂ) × (ℂ × ℂ) × ℂ × ℂ => F p.1 p.2.1 p.2.2) {C : ℝ}
    (hC : ∀ x ∈ U, ∀ v, ‖F x v (J x v)‖ ≤ C * ‖v‖ ^ 2) :
    Integrable (fun t => F (y t) (v t) (J (y t) (v t))) ν :=
  (h.integrable.const_mul C).mono' (h.aestronglyMeasurable hU hJ hF)
    (h.ae_mem.mono fun _ ht => hC _ ht _)

/-- **Stokes' theorem** for the exterior product of the derivative of a function with a linear
form. -/
theorem integral_linear (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U) {f : ℂ × ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hfU : tsupport f ⊆ U) (b : ℂ × ℂ →L[ℝ] ℝ) :
    ∫ t, (fderiv ℝ f (y t) (v t) * b (J (y t) (v t)) -
      fderiv ℝ f (y t) (J (y t) (v t)) * b (v t)) ∂ν = 0 := by
  obtain ⟨χ, hχ, hχc, hχU, hχ1, -⟩ :=
    MicrolocalSheaf.exists_cutoff_eq_one_nhdsSet hc.isCompact hU hfU
  have h₁ := h.integral_eq_zero f (fun x => χ x * b x) hf (hχ.mul b.contDiff) hc hχc.mul_right hfU
    ((tsupport_mul_subset_left).trans hχU)
  rw [← h₁]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : y t ∈ tsupport f
  · have h₂ : (fun x => χ x * b x) =ᶠ[𝓝 (y t)] b :=
      (eventually_nhdsSet_iff_forall.1 hχ1 _ ht).mono fun x hx => by simp [hx]
    simp only [h₂.fderiv_eq, b.fderiv]
  · have h₂ : fderiv ℝ f (y t) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
      ht (tsupport_fderiv_subset ℝ h')
    simp [h₂]

/-- The integrand in Stokes' theorem is integrable. -/
theorem integrable_linear (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) {f : ℂ × ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (b : ℂ × ℂ →L[ℝ] ℝ) : Integrable (fun t => fderiv ℝ f (y t) (v t) * b (J (y t) (v t)) -
      fderiv ℝ f (y t) (J (y t) (v t)) * b (v t)) ν := by
  have hf' := hf.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hf'.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine h.integrable_of_norm_le hU hJ.continuousOn
    (F := fun x v w => fderiv ℝ f x v * b w - fderiv ℝ f x w * b v) (by fun_prop)
    (C := 9 / 4 * (M * ‖b‖)) fun x hx v => (norm_sub_le _ _).trans ?_
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have h₁ := (fderiv ℝ f x).le_of_opNorm_le (hM x) v
  have h₂ := (fderiv ℝ f x).le_of_opNorm_le (hM x) (J x v)
  have h₃ := hJ.norm_apply_le hx v
  rw [norm_mul, norm_mul]
  calc _ ≤ M * ‖v‖ * (‖b‖ * (9 / 8 * ‖v‖)) + M * (9 / 8 * ‖v‖) * (‖b‖ * ‖v‖) := by
        gcongr
        · exact (b.le_opNorm _).trans (by gcongr)
        · exact h₂.trans (by gcongr)
        · exact b.le_opNorm _
    _ = _ := by ring

/-- **Stokes' theorem** for a function times a one-form with linear coefficients. -/
theorem integral_bilinear (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hgU : tsupport g ⊆ U) (p : ℂ × ℂ) (B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) :
    Integrable (fun t => fderiv ℝ g (y t) (v t) * B (y t - p) (J (y t) (v t)) -
        fderiv ℝ g (y t) (J (y t) (v t)) * B (y t - p) (v t) +
          g (y t) * (B (v t) (J (y t) (v t)) - B (J (y t) (v t)) (v t))) ν ∧
      ∫ t, (fderiv ℝ g (y t) (v t) * B (y t - p) (J (y t) (v t)) -
        fderiv ℝ g (y t) (J (y t) (v t)) * B (y t - p) (v t) +
          g (y t) * (B (v t) (J (y t) (v t)) - B (J (y t) (v t)) (v t))) ∂ν = 0 := by
  let e := Module.finBasis ℝ (ℂ × ℂ)
  let b i : ℂ × ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (e.coord i)
  let f i : ℂ × ℂ → ℝ := fun x => g x * B (x - p) (e i)
  have hf i : ContDiff ℝ ∞ (f i) := hg.mul (by fun_prop)
  have hfc i : HasCompactSupport (f i) := hc.mul_right
  have hB (x w : ℂ × ℂ) : B x w = ∑ i, B x (e i) * b i w := by
    conv_lhs => rw [← e.sum_repr w, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [b, mul_comm]
  have hd i (x v : ℂ × ℂ) : fderiv ℝ (f i) x v = fderiv ℝ g x v * B (x - p) (e i) +
      g x * B v (e i) := by
    have h₁ : HasFDerivAt (fun x => B (x - p) (e i)) (B.flip (e i)) x :=
      (B.flip (e i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    have h₂ : fderiv ℝ (f i) x = _ := ((hg.differentiable (by simp) x).hasFDerivAt.mul h₁).fderiv
    rw [h₂]
    simp
    ring
  have key : (fun t => fderiv ℝ g (y t) (v t) * B (y t - p) (J (y t) (v t)) -
        fderiv ℝ g (y t) (J (y t) (v t)) * B (y t - p) (v t) +
          g (y t) * (B (v t) (J (y t) (v t)) - B (J (y t) (v t)) (v t))) =
      fun t => ∑ i, (fderiv ℝ (f i) (y t) (v t) * b i (J (y t) (v t)) -
        fderiv ℝ (f i) (y t) (J (y t) (v t)) * b i (v t)) := by
    funext t
    simp only [hd, hB _ (J (y t) (v t)), hB _ (v t)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hi i := h.integrable_linear hU hJ ((hf i).of_le (by norm_cast)) (hfc i) (b i)
  rw [key]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => h.integral_linear hU (hf i) (hfc i)
    ((tsupport_mul_subset_left).trans hgU) (b i)

end IsHolomorphicCycle

end EmbeddedContact
