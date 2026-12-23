/-
A holomorphic function with little area does not leave the values of its boundary.
-/
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The image of a function that is holomorphic off a closed set of values

Let `f` be continuous on a compact set `Q` of the plane and holomorphic at the interior points
with values in the preconnected open set `U`, while no boundary value lies in `U`.  Then `f`
takes no value in `U` or all of them, and in the second case the integral of its Jacobian is at
least the area of `U`.

## Main results

* `FloerAnalysis.subset_image_of_boundary_notMem`: the alternative.
* `FloerAnalysis.notMem_of_lintegral_det_lt`: little area excludes the values.
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace FloerAnalysis

variable {f : ℂ → ℂ} {Q U : Set ℂ}

/-- A value in `U` of a function holomorphic where its value is in `U`, with no boundary value
there, is not constant near the point at which it is taken. -/
theorem not_eventually_const_of_boundary_notMem (hQ : IsCompact Q) (hf : ContinuousOn f Q)
    (hbd : ∀ w ∈ Q, w ∉ interior Q → f w ∉ U) {z : ℂ} (hz : z ∈ Q)
    (hzU : f z ∈ U)
    (hd : ∀ w ∈ interior Q, f w ∈ U → ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ f v) :
    ¬ ∀ᶠ v in 𝓝 z, f v = f z := by
  intro hev
  -- the interior of the level set would be open and closed
  set W : Set ℂ := interior {v | v ∈ Q ∧ f v = f z} with hW
  have hzi : z ∈ interior Q := by_contra fun h => hbd z hz h hzU
  have hzW : z ∈ W := mem_interior_iff_mem_nhds.2
    (inter_mem (mem_interior_iff_mem_nhds.1 hzi) hev)
  have hcl : IsClosed W := by
    refine isClosed_of_closure_subset fun b hb => ?_
    have hWs : W ⊆ {v | v ∈ Q ∧ f v = f z} := interior_subset
    have hbQ : b ∈ Q := hQ.isClosed.closure_subset (closure_mono (fun v hv => (hWs hv).1) hb)
    have hfb : f b = f z :=
      closure_minimal (by rintro _ ⟨w, hw, rfl⟩; exact (hWs hw).2) isClosed_singleton
        (((hf b hbQ).mono fun v hv => (hWs hv).1).mem_closure_image hb)
    have hbi : b ∈ interior Q := by_contra fun h => hbd b hbQ h (hfb ▸ hzU)
    obtain ⟨ρ, hρ, hρh⟩ := (Complex.analyticAt_iff_eventually_differentiableAt.2
      (hd b hbi (hfb ▸ hzU))).exists_ball_analyticOnNhd
    obtain ⟨w, hwb, hwW⟩ := mem_closure_iff.1 hb (ball b ρ) isOpen_ball (mem_ball_self hρ)
    have heq : EqOn f (fun _ => f z) (ball b ρ) :=
      hρh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball b ρ).isPreconnected hwb
        (eventually_of_mem (isOpen_interior.mem_nhds hwW) fun v hv => (hWs hv).2)
    exact mem_interior_iff_mem_nhds.2 (inter_mem (mem_interior_iff_mem_nhds.1 hbi)
      (eventually_of_mem (ball_mem_nhds b hρ) fun v hv => heq hv))
  have huniv : W = univ := IsClopen.eq_univ ⟨hcl, isOpen_interior⟩ ⟨z, hzW⟩
  exact noncompact_univ ℂ (hQ.of_isClosed_subset isClosed_univ
    (huniv ▸ fun v hv => (interior_subset hv).1))

/-- **The alternative.**  A function continuous on a compact set, holomorphic where it takes
values in a preconnected open set `U` that has no boundary value, takes all values of `U` in the
interior if it takes one. -/
theorem subset_image_of_boundary_notMem (hQ : IsCompact Q) (hf : ContinuousOn f Q)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hbd : ∀ w ∈ Q, w ∉ interior Q → f w ∉ U)
    (hd : ∀ w ∈ interior Q, f w ∈ U → ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ f v)
    {z : ℂ} (hz : z ∈ Q) (hzU : f z ∈ U) : U ⊆ f '' interior Q := by
  set A : Set ℂ := f '' interior Q ∩ U with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨⟨w, hw, rfl⟩, hwU⟩
    have han : AnalyticAt ℂ f w :=
      Complex.analyticAt_iff_eventually_differentiableAt.2 (hd w hw hwU)
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exact absurd h (not_eventually_const_of_boundary_notMem hQ hf hbd (interior_subset hw)
        hwU hd)
    · exact inter_mem (h (image_mem_map (isOpen_interior.mem_nhds hw))) (hU.mem_nhds hwU)
  have hcl : IsClosed (f '' Q) := (hQ.image_of_continuousOn hf).isClosed
  have hzA : f z ∈ A := ⟨⟨z, by_contra fun h => hbd z hz h hzU, rfl⟩, hzU⟩
  refine (hUc.subset_left_of_subset_union hAo hcl.isOpen_compl
    (Set.disjoint_left.2 fun y hy hy' => hy' (image_mono interior_subset hy.1))
    (fun y hy => ?_) ⟨_, hzU, hzA⟩).trans inter_subset_left
  by_cases h : y ∈ f '' Q
  · obtain ⟨w, hw, rfl⟩ := h
    exact Or.inl ⟨⟨w, by_contra fun h => hbd w hw h hy, rfl⟩, hy⟩
  · exact Or.inr h

/-- **Little area excludes the values.** -/
theorem notMem_of_lintegral_det_lt (hQ : IsCompact Q) (hf : ContinuousOn f Q) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hbd : ∀ w ∈ Q, w ∉ interior Q → f w ∉ U)
    (hd : ∀ w ∈ interior Q, f w ∈ U → ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ f v)
    (harea : ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ f w).det| < volume U)
    {z : ℂ} (hz : z ∈ Q) : f z ∉ U := by
  intro hzU
  set s : Set ℂ := interior Q ∩ f ⁻¹' U with hs
  have hso : IsOpen s := (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior hU
  have hder : ∀ w ∈ s, HasFDerivWithinAt f (fderiv ℝ f w) s w := fun w hw =>
    ((hd w hw.1 hw.2).self_of_nhds.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hsub : U ⊆ f '' s := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := subset_image_of_boundary_notMem hQ hf hU hUc hbd hd hz hzU hy
    exact ⟨w, ⟨hw, hy⟩, rfl⟩
  exact (((measure_mono hsub).trans
    (addHaar_image_le_lintegral_abs_det_fderiv volume hso.measurableSet hder)).trans
      (lintegral_mono_set inter_subset_left)).not_gt harea

end FloerAnalysis
