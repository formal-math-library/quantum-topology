/-
The two-handle cobordism of the zero-framed unknot, from the 3-sphere to `S² × S¹`.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Trace

/-!
# The two-handle cobordism of the zero-framed unknot

The trace of the zero-framed great circle, with the vertical arc over the base point, is the
two-handle cobordism of the great circle with the standard tube, and the tube of the dual knot is
explicit.

## Main definition

* `FloerAnalysis.UnknotTrace.cobordism`: the cobordism, with the vertical arc.

## Main results

* `FloerAnalysis.UnknotTrace.isTwoHandle_cobordism`, `FloerAnalysis.UnknotTrace.isDualTube`.
-/

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The cobordism, with the vertical arc over the base point. -/
def cobordism : BasedCobordism sphereBased sideBased where
  bordism := traceBordism
  connectedSpace := connectedSpace_trace
  arc :=
    { toFun := fun t => cyl (basePoint, t)
      continuous_toFun := isClosedEmbedding_cyl.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (inEnd_eq_cyl basePoint).symm
      target' := by
        refine ((outEnd_eq_cyl (ofCoords_notMem_belt (0, 1)) ?_).trans ?_).symm
        · simp [topVec_basepoint]
        · rw [surgeryMap_basepoint] }

/-- The trace is the two-handle cobordism of the zero-framed great circle. -/
theorem isTwoHandle_cobordism :
    cobordism.IsTwoHandle (Knot.SphereTube.tube 0) cyl :=
  ⟨Knot.SphereTube.preservesOrientation_tube 0, basePoint_notMem_closedTube, frame, handle,
    cobordism.arc.toContinuousMap, fun u v _ h0 h1 => frame_eq_tube u v h0 h1, isTraceWith_frame,
    fun _ => rfl, ContinuousMap.HomotopicRel.refl _⟩

/-- The tube is that of the dual knot with the framing of the surgery triangle. -/
theorem isDualTube : cobordism.IsDualTube (Knot.SphereTube.tube 0) cyl dualTube :=
  outEnd_dualTube

end FloerAnalysis.UnknotTrace
