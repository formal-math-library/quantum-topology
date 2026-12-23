import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.SheafMapAlong
import Canon.Lemmas.DerivedGeometry.DG.BaseChangeEdgeEnds
import Canon.Lemmas.DerivedGeometry.SmoothDescent.PairEdgeInjective

/-!
# The module of a sheaf at a dg point

A semifree module is the value of a sheaf at a dg point exactly when its tuple is the tuple of
the value, and a map along a map of dg points is unique.

## Main results

* `DerivedGeometry.Prestack.underlyingEvaluation_eq_iff`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- A module is the value at a dg point exactly when its tuple is the tuple of the value. -/
theorem underlyingEvaluation_eq_iff (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj) :
    ((underlyingEvaluation Y v).app _ F).1.1 =
        (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v)) M).1.1 ↔
      valueTuple Y F v = oneTuple (algebraOf ((dgPoints.algebra Y).app _ v)) M := by
  refine ⟨fun h => (congrArg tupleOf h).trans rfl, fun h => ?_⟩
  exact (tupleVertex_tupleOf _).symm.trans (congrArg tupleVertex h)

end DerivedGeometry.Prestack
