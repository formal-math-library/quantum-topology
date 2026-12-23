import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.ZeroValues

/-!
# Zero pullbacks

The pullback of a quasi-coherent sheaf is a zero object exactly when the values of the sheaf at the
images of the dg points are.

## Main results

* `DerivedGeometry.Prestack.isZeroVertex_evaluation_pullback_iff`,
  `DerivedGeometry.Prestack.isZeroVertex_underlyingPullback_iff`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The value of a pullback at a dg point is zero when the value at its image is. -/
theorem isZeroVertex_evaluation_pullback_iff {X Y : Prestack k} (f : X ⟶ Y)
    (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (underlying (modProj ((dgPoints.algebra X).app _ y)) : SSet.{u + 1})
        ((underlyingEvaluation X y).app _ ((underlyingPullback f).app _ M)) ↔
      IsZeroVertex (underlying (modProj ((dgPoints.algebra Y).app _
          ((dgPointsMap f).app _ y))) : SSet.{u + 1})
        ((underlyingEvaluation Y ((dgPointsMap f).app _ y)).app _ M) :=
  iff_of_eq (congrArg (IsZeroVertex _) (Subtype.ext (Subtype.ext
    (congrArg (fun φ => φ.app (op ⦋0⦌) M.1) (pullback_evaluation_ι f y)))))

/-- A pullback is zero when the values at the images of the dg points are. -/
theorem isZeroVertex_underlyingPullback_iff {X Y : Prestack k} (f : X ⟶ Y)
    (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (QCoh X : SSet.{u + 1}) ((underlyingPullback f).app _ M) ↔
      ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌,
        IsZeroVertex (underlying (modProj ((dgPoints.algebra Y).app _
            ((dgPointsMap f).app _ y))) : SSet.{u + 1})
          ((underlyingEvaluation Y ((dgPointsMap f).app _ y)).app _ M) :=
  (isZeroVertex_qcoh_iff X _).trans (forall_congr' (isZeroVertex_evaluation_pullback_iff f M))

end DerivedGeometry.Prestack
