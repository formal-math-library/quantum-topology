/-
A uniformly continuous integrable function tends to zero at infinity.
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniformly continuous integrable functions

## Main results

* `UniformContinuous.tendsto_zero_of_integrable`: such a function tends to zero at infinity.
-/

open Filter MeasureTheory Metric
open scoped Topology

/-- **A uniformly continuous integrable function tends to zero at infinity.** -/
theorem UniformContinuous.tendsto_zero_of_integrable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : UniformContinuous f) (hi : Integrable f μ) : Tendsto f (cocompact E) (𝓝 0) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 hf (ε / 2) (half_pos hε)
  set m := μ.real (ball (0 : E) δ) with hm
  have hm0 : 0 < m := 
    ENNReal.toReal_pos (measure_ball_pos μ 0 hδ).ne' measure_ball_lt_top.ne
  obtain ⟨g, hgc, hg, hgcont, hgi⟩ :=
    hi.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 4 * m)
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (R + δ)] with x hx
  by_contra! hxε
  have h1 : ∀ y ∈ ball x δ, ε / 2 ≤ ‖f y - g y‖ := fun y hy => by
    have h2 : g y = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := mem_closedBall_zero_iff.1 (hR h)
      have := norm_sub_norm_le x y
      have := mem_ball_iff_norm'.1 hy
      linarith
    have h3 := hfδ hy
    rw [dist_eq_norm'] at h3
    rw [h2, sub_zero]
    linarith [norm_sub_norm_le (f x) (f y)]
  have h4 := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne h1
    (hi.sub hgi).norm.integrableOn
  have h5 := setIntegral_le_integral (s := ball x δ) (hi.sub hgi).norm
    (Eventually.of_forall fun _ => norm_nonneg _)
  rw [Measure.addHaar_real_ball_center, ← hm] at h4
  have h6 : ε / 2 * m ≤ ε / 4 * m := (h4.trans h5).trans hg
  linarith [mul_pos hε hm0]
