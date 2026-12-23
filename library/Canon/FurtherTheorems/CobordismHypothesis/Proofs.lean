import Canon.FurtherTheorems.CobordismHypothesis.Statements
import Canon.FurtherTheorems.TangleHypothesis.Proofs.Constancy
import Canon.FurtherTheorems.TangleHypothesis.Proofs.EvalPoint

/-!
# Proof of the tangle hypothesis for the category of monoidal functors

The proof of `isWeakEquivalence_evalPoint_and_isEssentiallyConstant`.
-/

namespace FurtherTheorems.CobordismHypothesis

open HigherCat HigherTangle

/-- **The monoidal functors out of the framed tangles form the `∞`-groupoid of objects of the
target.**

Route: departs from the source, which deduces Theorem 4.4.4 through Remark 4.4.6 from Theorem 4.4.7,
and that from the cobordism hypothesis with singularities (Theorem 4.3.11) in higher categories of
correspondences.  Neither Theorem 4.3.11 nor correspondences are used, and Remark 4.4.6 is built
into the statement, whose monoidal functors are pointed maps of deloopings.  That evaluation at the
point is an equivalence of spaces is `TangleHypothesis.isWeakEquivalence_evalPoint`, from the
freeness of the framed tangles among pointed targets (`TangleGeneral.Higher.evOriginEquivalence`).
The source treats the transformations together with the functors.  Here they are shown to be
invertible separately (`TangleHypothesis.isEssentiallyConstant_monoidalFun`): below codimension zero
their components at the tangles, which have adjoints, are invertible
(`TangleHypothesis.isInvertibleEdge_eval_of_hasAdjointsAt`), and in codimension zero the target is
an `∞`-groupoid by hypothesis.  The adjoints of the `m`-morphisms are used for `0 < k` only, where
they are among the adjoints below the top dimension. -/
theorem isWeakEquivalence_evalPoint_and_isEssentiallyConstant_proved (m k : ℕ)
    (X : NUpleSimplicialSpace.{0} (m + k)) (hX : IsKMonoidal m 0 X) (_hd : AdmitsAdjoints m X)
    (ha : HasAdjoints X) (x : X.Obj) :
    IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram X x)) ∧
      ((m = 0 → IsEssentiallyConstant X) →
        IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram X x))) :=
  ⟨TangleHypothesis.isWeakEquivalence_evalPoint m k X hX ha x, fun h =>
    TangleHypothesis.isEssentiallyConstant_monoidalFun hX ha x (m.eq_zero_or_pos.symm.imp_right h)⟩

end FurtherTheorems.CobordismHypothesis
