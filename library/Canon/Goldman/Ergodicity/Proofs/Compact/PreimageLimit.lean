/-
Limits of measure preserving maps of a space with a finite measure.
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of measure preserving maps

Let maps `R k` preserve a finite measure of a metrisable space and tend almost everywhere to a
measurable map `R`.  Then `R` preserves the measure and `f ∘ R k` tends to `f ∘ R` in mean for every
integrable `f`.

## Main results

* `Goldman.CompactErgodicity.measurePreserving_of_tendsto`
* `Goldman.CompactErgodicity.tendsto_integral_abs_sub_comp`
-/

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Goldman.CompactErgodicity

variable {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {R : ℕ → X → X} {R₀ : X → X}

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- The integral of a bounded continuous function along an almost everywhere convergent sequence
of measurable maps converges. -/
theorem tendsto_integral_comp_of_tendsto (h : X →ᵇ ℝ) {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {S : ℕ → Y → X} {S₀ : Y → X}
    (hS : ∀ k, Measurable (S k)) (hlim : ∀ᵐ y ∂ν, Tendsto (fun k => S k y) atTop (𝓝 (S₀ y))) :
    Tendsto (fun k => ∫ y, h (S k y) ∂ν) atTop (𝓝 (∫ y, h (S₀ y) ∂ν)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
    (fun k => (h.continuous.measurable.comp (hS k)).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => h.norm_coe_le_norm _)
    (hlim.mono fun _ hy => (h.continuous.tendsto _).comp hy)

/-- **A limit of measure preserving maps preserves the measure.** -/
theorem measurePreserving_of_tendsto (hR : ∀ k, MeasurePreserving (R k) μ μ)
    (hR₀ : Measurable R₀) (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => R k x) atTop (𝓝 (R₀ x))) :
    MeasurePreserving R₀ μ μ := by
  refine ⟨hR₀, ext_of_forall_integral_eq_of_IsFiniteMeasure fun h => ?_⟩
  rw [integral_map hR₀.aemeasurable h.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique
    (tendsto_integral_comp_of_tendsto h (fun k => (hR k).measurable) hlim)
    (tendsto_const_nhds.congr fun k => ?_)
  rw [← integral_map (hR k).measurable.aemeasurable h.continuous.aestronglyMeasurable,
    (hR k).map_eq]

/-- **Convergence in mean.** For an integrable function `f`, the functions `f ∘ R k` tend to
`f ∘ R₀` in mean. -/
theorem tendsto_integral_abs_sub_comp (hR : ∀ k, MeasurePreserving (R k) μ μ)
    (hR₀ : Measurable R₀) (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => R k x) atTop (𝓝 (R₀ x)))
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k => ∫ x, |f (R k x) - f (R₀ x)| ∂μ) atTop (𝓝 0) := by
  have h₀ := measurePreserving_of_tendsto hR hR₀ hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h, hh, hhi⟩ := hf.exists_boundedContinuous_integral_sub_le (show 0 < ε / 4 by linarith)
  have happrox : ∀ S : X → X, MeasurePreserving S μ μ →
      ∫ x, |f (S x) - h (S x)| ∂μ ≤ ε / 4 := fun S hS => by
    have hm : AEStronglyMeasurable (fun x => |f x - h x|) (μ.map S) := by
      rw [hS.map_eq]
      exact (hf.sub hhi).abs.aestronglyMeasurable
    have h1 := integral_map hS.measurable.aemeasurable hm
    rw [hS.map_eq] at h1
    rw [← h1]
    simpa [Real.norm_eq_abs] using hh
  have hcont : Tendsto (fun k => ∫ x, |h (R k x) - h (R₀ x)| ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => |h (R k x) - h (R₀ x)|) (f := fun _ => 0) (fun _ => 2 * ‖h‖)
      (fun k => (continuous_abs.measurable.comp
        ((h.continuous.measurable.comp (hR k).measurable).sub
          (h.continuous.measurable.comp hR₀))).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, abs_abs]
        have h1 := h.norm_coe_le_norm (R k x)
        have h2 := h.norm_coe_le_norm (R₀ x)
        have h3 := abs_sub (h (R k x)) (h (R₀ x))
        simp only [Real.norm_eq_abs] at h1 h2
        linarith)
      (hlim.mono fun x hx => by
        simpa using (((h.continuous.tendsto _).comp hx).sub_const (h (R₀ x))).abs)
    simpa using this
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hcont (ε / 4) (by linarith)
  refine ⟨K, fun k hk => ?_⟩
  have hK' := hK k hk
  rw [dist_zero_right, Real.norm_eq_abs] at hK' ⊢
  rw [abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at hK' ⊢
  have i1 : ∀ S : X → X, MeasurePreserving S μ μ →
      Integrable (fun x => |f (S x) - h (S x)|) μ := fun S hS =>
    ((hS.integrable_comp hf.aestronglyMeasurable).2 hf |>.sub
      ((hS.integrable_comp hhi.aestronglyMeasurable).2 hhi)).abs
  have i2 : Integrable (fun x => |h (R k x) - h (R₀ x)|) μ :=
    (((hR k).integrable_comp hhi.aestronglyMeasurable).2 hhi |>.sub
      ((h₀.integrable_comp hhi.aestronglyMeasurable).2 hhi)).abs
  calc ∫ x, |f (R k x) - f (R₀ x)| ∂μ
      ≤ ∫ x, |f (R k x) - h (R k x)| + |h (R k x) - h (R₀ x)| +
          |f (R₀ x) - h (R₀ x)| ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (((i1 _ (hR k)).add i2).add (i1 _ h₀)) (Eventually.of_forall fun x => ?_)
        calc |f (R k x) - f (R₀ x)| = |(f (R k x) - h (R k x)) + (h (R k x) - h (R₀ x)) -
              (f (R₀ x) - h (R₀ x))| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by
        rw [integral_add ((i1 _ (hR k)).fun_add i2) (i1 _ h₀), integral_add (i1 _ (hR k)) i2]
        linarith [happrox _ (hR k), happrox _ h₀]

end Goldman.CompactErgodicity
