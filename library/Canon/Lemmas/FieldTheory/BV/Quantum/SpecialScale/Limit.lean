/-
The scales of a flat gauge fixing tend to zero with the radius.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Scale

/-!
# Small scales

The propagator of the scale of radius `r` of a flat gauge fixing is the form of the gauge fixing
operator after the potential of the coevaluation.  As the radius tends to zero, the scales tend to
zero and so do their propagators.

## Main results

* `BVTheory.GaugeFixing.IsFlat.propagator_scale`: the propagator.
* `BVTheory.GaugeFixing.IsFlat.tendsToZero_scale`,
  `BVTheory.GaugeFixing.IsFlat.propagatorsTendToZero_scale`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.GaugeFixing.IsFlat

variable {n : ℕ} {T : ClassicalTheory n (Rn n)} {G : GaugeFixing T} (h : G.IsFlat) {r : ℝ}
  (hr : 0 < r)
include h

/-- The scale on test kernels. -/
theorem scale_apply {t : Kernel T.bundle 2} (ht : IsTestKernel t) : (h.scale hr).1 t =
    opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle) t :=
  (isTestFunctional_opForm T.isSmoothPositiveDensity
    (h.isTransposePair_potential r).left).extendTest_apply_testKernel ht

/-- The scale is supported in the pairs of points at distance at most `r`. -/
theorem distSupport_scale_subset : distSupport (h.scale hr).1 ⊆ {x | dist (x 0) (x 1) ≤ r} := by
  have hF := isTestFunctional_opForm T.isSmoothPositiveDensity (h.isTransposePair_potential r).left
  refine hF.extendTest_spec.2.trans_subset ((distSupport_opForm_potential r).trans fun x hx => ?_)
  rwa [mem_ofPred_eq, abs_of_pos hr] at hx

/-- **The propagator of a scale** is the form of the gauge fixing operator after the potential. -/
theorem propagator_scale {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    propagator (h.scale hr) t =
      opForm T.density (G.op ∘ ballPotential r ∘ coevaluationMap T : FieldOp T.bundle) t := by
  have hμ := T.isSmoothPositiveDensity
  have hN := (h.isTransposePair_potential r).left
  have hB := G.isFieldOperator_transpose
  have hA := G.isFieldOperator.isTransposePair_transpose hμ
  have e : ∀ i, (h.scale hr).1 (applyAt 1 (formalTranspose G.exists_isTranspose_op).1 i t) =
      opForm T.density (ballPotential r ∘ coevaluationMap T : FieldOp T.bundle)
        (applyAt 1 (BVTheory.transpose T.density G.op) i t) := fun i =>
    h.scale_apply hr (hB.isTestKernel_applyAt 1 i ht)
  have e0 : applyAt 1 (BVTheory.transpose T.density G.op) 0 t =
      applyAt 0 (BVTheory.transpose T.density G.op) 0 t := by
    funext x α
    rw [applyAt_zero_two, applyAt_zero_two]
  rw [propagator, Fin.sum_univ_two, e, e, h.opForm_potential_op r ht, e0,
    opForm_applyAt_zero hμ hN hA.symm ht]
  ring

/-- **The scales tend to zero** with the radius. -/
theorem tendsToZero_scale {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (h0 : Tendsto r atTop (𝓝 0)) :
    TendsToZero fun j => h.scale (hr j) := by
  intro W K hW hK
  obtain ⟨δ, hδ, hsub⟩ := (hK.image (continuous_pi fun _ : Fin 2 => continuous_id))
    |>.exists_thickening_subset_open hW.1 (by rintro _ ⟨p, -, rfl⟩; exact hW.2 p)
  filter_upwards [h0.eventually (eventually_lt_nhds hδ)] with j hj x hx
  refine hsub (mem_thickening_iff.mpr ⟨fun _ => x 0, ⟨x 0, hx.2, rfl⟩, ?_⟩)
  refine (dist_pi_lt_iff hδ).mpr fun i => ?_
  fin_cases i
  · simpa using hδ
  · simpa [dist_comm] using (h.distSupport_scale_subset (hr j) hx.1).trans_lt hj

/-- **The propagators of the scales tend to zero** with the radius. -/
theorem propagatorsTendToZero_scale {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (h0 : Tendsto r atTop (𝓝 0)) : PropagatorsTendToZero fun j => h.scale (hr j) := by
  intro u hu huc
  have hC := isProperFieldMap_coevaluationMap (T := T)
  have hCu := hC.contMDiff_apply hu
  obtain ⟨d, hd⟩ := G.isFieldOperator.isDiffOp
  have hlim := (tendstoSmoothly_ballPotential (contMDiff_iff_contDiff.1 hCu) h0).diffOp_apply hd
  refine ⟨fun j => G.op (ballPotential (r j) (coevaluationMap T u)), hlim.1,
    fun j u' hu' huc' => ?_, fun m L hL K hK => ?_⟩
  · rw [h.propagator_scale (hr j) (isTestKernel_pairKernel hu' huc' hu huc), opForm_pairKernel
      (G.isFieldOperator.isProperFieldMap.comp (h.isTransposePair_potential (r j)).left) u' hu]
    rfl
  · have hL0 := hlim.2.2 m L hL K hK
    rwa [hd.map_zero, hL.map_zero] at hL0

end BVTheory.GaugeFixing.IsFlat
