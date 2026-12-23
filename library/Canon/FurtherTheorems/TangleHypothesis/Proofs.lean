import Canon.FurtherTheorems.TangleHypothesis.Proofs.Constancy
import Canon.FurtherTheorems.TangleHypothesis.Proofs.EvalPoint
import Canon.FurtherTheorems.TangleHypothesis.Statements

/-!
# Proof of the tangle hypothesis for categories of functors

The proof of `isWeakEquivalence_evalPoint_and_isEssentiallyConstant_monoidalFun`.
-/

namespace FurtherTheorems.TangleHypothesis

open HigherCat HigherTangle

/-- **The tangle hypothesis as an equivalence of `(∞, k)`-categories.**

Route: departs from the source.  Lurie deduces Theorem 4.4.4 through Remark 4.4.6 from Theorem
4.4.7, and that from the cobordism hypothesis with singularities (Theorem 4.3.11) in higher
categories of correspondences; none of these is used.

* Evaluation at the point (`isWeakEquivalence_evalPoint`): functors which preserve the unit are
  compared with pointed maps of deloopings (`isWeakEquivalence_evalAt_one`), and the tangles are
  free among these
  (`TangleGeneral.isWeakEquivalence_evalAt_point_of_isTangleTarget`).
* The functors form an `∞`-groupoid (`isEssentiallyConstant_monoidalFun`).  For `k < n` the tangles
  have adjoints (`TangleGeneral.Free.hasAdjointsAt_map_labelDiagram`), a transformation between two
  functors is a functor to a category of cells, and the value of a cell with an adjoint there is
  invertible (`isInvertibleEdge_eval_of_hasAdjointsAt`).  So are therefore all values
  (`isInvertibleEdge_expAlong`), and with them the transformation.  For `k = n` the target has only
  invertible cells, hence so have the functors to it
  (`isEssentiallyConstant_monoidalFun_of_isEssentiallyConstant`). -/
theorem isWeakEquivalence_evalPoint_and_isEssentiallyConstant_monoidalFun_proved (m k : ℕ)
    (C : NUpleSimplicialSpace.{0} (m + k)) (hC : IsKMonoidal m 0 C) (hA : HasAdjoints C)
    (x : C.Obj) :
    IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram C x)) ∧
      (0 < m ∨ IsEssentiallyConstant C →
        IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram C x))) :=
  ⟨isWeakEquivalence_evalPoint m k C hC hA x, isEssentiallyConstant_monoidalFun hC hA x⟩

end FurtherTheorems.TangleHypothesis
