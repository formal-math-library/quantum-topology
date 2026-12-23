/-
Points of the model which read a path of connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.FlowLinePiece
import Canon.Lemmas.InstantonFloer.Closed.LoopPullbackNorm

/-!
# Readings of paths in the model

A point `(x, z)` of the model at `α` reads a path of connections `A` if the path of fields it
gives is `A t - α`, without function, and its weighted velocity tends to zero at both ends.  For a
trajectory the weighted velocity is then the weighted vector field and `x` is the early end.

## Main definitions

* `FarTopology.InstantonClosed.VelocityModel.Reads`: the relation.

## Main results

* `FarTopology.InstantonClosed.VelocityModel.Reads.green_eq`: the weighted velocity.
* `FarTopology.InstantonClosed.VelocityModel.Reads.fst_eq`: the early end.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {α : Form M} {hα : IsConnection α} {r : ℝ}

namespace VelocityModel

/-- The point reads the path of connections. -/
structure Reads (m : VelocityModel P hα r) (A : ℝ → Form M) (hA : ∀ t, IsConnection (A t))
    (w : Completion (PairFields e) × VelocityPaths e) : Prop where
  /-- Its path of fields is the path less the connection. -/
  point : ∀ t, w.1 + m.primitive (m.green w.2) t =
    (solvableOperator_extendedHessianEnd hα).embed 2
      (formField e (A t - α) ((hA t).sub hα))
  /-- The weighted velocity vanishes at the early end. -/
  tendsto_atBot : Tendsto (m.green w.2) atBot (𝓝 0)
  /-- The weighted velocity vanishes at the late end. -/
  tendsto_atTop : Tendsto (m.green w.2) atTop (𝓝 0)

namespace Reads

variable {m : VelocityModel P hα r} {A : ℝ → Form M} {q : P.Element} {α' β' : Form M}
  {w : Completion (PairFields e) × VelocityPaths e}

omit [ConnectedSpace M] in
/-- The path of fields moves with the weighted velocity. -/
theorem hasDerivAt {hA : ∀ t, IsConnection (A t)} (hw : m.Reads A hA w) (t : ℝ) :
    HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hα).embed 2
        (formField e (A s - α) ((hA s).sub hα)))
      (Real.exp (-weightLog r t) • m.green w.2 t) t :=
  ((m.hasDerivAt_primitive (m.green w.2) t).const_add w.1).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (hw.point s).symm)

omit [ConnectedSpace M] in
/-- **The weighted velocity of a trajectory** is its weighted vector field. -/
theorem green_eq (h : IsFlowLine P q α' β' A) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hw : m.Reads A h.1 w) (t : ℝ) :
    m.green w.2 t = Real.exp (weightLog r t) • (solvableOperator_extendedHessianEnd hα).embed 2
      (formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t))) := by
  rw [(hasDerivAt_flowLine h hα' hβ' hα 2 t).unique (hw.hasDerivAt t), smul_smul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_smul]

omit [ConnectedSpace M] in
/-- **The early end of a trajectory** is the start point. -/
theorem fst_eq (h : IsFlowLine P q α' β' A) (hα' : IsConnection α') (hβ' : IsConnection β')
    (hw : m.Reads A h.1 w) :
    w.1 = (solvableOperator_extendedHessianEnd hα).embed 2
      (formField e (α' - α) (hα'.sub hα)) := by
  obtain ⟨δ, hδ, hp⟩ := exists_isDecayingPiece_flowLine h hα' hβ' hα
    (hα'.sub hα) (hβ'.sub hα)
  obtain ⟨C, -, hm⟩ := hp 2
  refine tendsto_nhds_unique (f := fun s : ℝ => (solvableOperator_extendedHessianEnd hα).embed 2
    (formField e (A (-s) - α) ((h.1 (-s)).sub hα))) (l := atTop) ?_ ?_
  · simp only [← hw.point]
    simpa using ((m.tendsto_primitive_atBot (m.green w.2)).comp tendsto_neg_atTop_atBot).const_add w.1
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' (a := fun s => C * Real.exp (-δ * s)) ?_ ?_)
    · filter_upwards [eventually_ge_atTop 0] with s hs
      rw [norm_norm]
      exact hm.norm_sub_le s hs
    · simpa using ((Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hδ)).2 tendsto_id)).const_mul C)

end Reads

end VelocityModel

end FarTopology.InstantonClosed

end
