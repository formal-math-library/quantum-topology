/-
The value at the point of a theory over the boundary of an oriented theory.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ClassesTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedBoundary

/-!
# The value at the point over the boundary of an oriented theory

A theory which restricts on slices, up to a path, to the boundary of an oriented theory of
surfaces has at the point, up to a path, the value of the oriented theory at the point with the
positive sign, carried along the degeneracy in the last direction.

* `FusionFieldTheory.Extension.π₀_mk_evalAt_eq_of_boundary`: the values.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow (Opens.fieldBord objectIndex continuousPoint)
open CobordismGeneral.Slices (forgetLast slicedType slicedPoint appendLast appendLastAdjunction)
open CobordismGeneral.Assembly (framesIso framesPoint)

noncomputable section

namespace FusionFieldTheory.Extension

/-- The standard frame at the positive sign is the point of positive sign. -/
theorem frameAt_framesPoint :
    ((frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app (objectIndex 2)).app (op ⦋0⦌)
      (framesPoint 2) = signPoint :=
  congrArg (((pairingAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app (objectIndex 2)).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((framesIso 2).hom_inv_id_app (objectIndex 2)) (op ⦋0⦌)) (continuousPoint 2))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- Restriction to slices evaluates at the sliced point as at the point with its standard
frame. -/
theorem restrictSlices_evalAt :
    restrictSlices C ≫ coherentNat.evalAt (F := sliceSource) (G := Functor.uncurry.obj C)
        (objectIndex 3) (slicedPoint default) =
      coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 3) (framesPoint 3) :=
  (coherentNat.precomp_evalAt _ _ _).trans
    (congrArg (coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 3))
      (congrArg (((framesIso 3).hom.app (objectIndex 3)).app (op ⦋0⦌))
        CobordismGeneral.Slices.suspension_app_slicedPoint))

/-- The value at the point over the boundary of an oriented theory. -/
def boundaryValue :
    coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1)) ⟶
      (Functor.uncurry.obj C).obj (objectIndex 3) :=
  coherentNat.evalAt (G := appendLast 2 ⋙ Functor.uncurry.obj C) (objectIndex 2)
      (((frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app (objectIndex 2)).app (op ⦋0⦌)
        (framesPoint 2)) ≫
    (Functor.uncurry.obj C).map ((appendLastAdjunction 2).counit.app (objectIndex 3))

/-- The value of the boundary at the sliced point is the one of the oriented theory. -/
theorem orientedBoundary_evalAt_eq_boundaryValue :
    orientedBoundary C ≫ coherentNat.evalAt (F := sliceSource) (G := Functor.uncurry.obj C)
        (objectIndex 3) (slicedPoint default) = boundaryValue C := by
  rw [boundaryValue, frameAt_framesPoint]
  exact orientedBoundary_evalAt C

/-- **The value at the point over a boundary.** A theory restricting on slices, up to a path, to
the boundary of `W` has at the point the value of `W`, up to a path. -/
theorem π₀_mk_evalAt_eq_of_boundary
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (y : (fieldTheories C) _⦋0⦌)
    (hy : SSet.π₀.mk ((restrictSlices C).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((orientedBoundary C).app (op ⦋0⦌) W)) :
    SSet.π₀.mk ((coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 3)
        (framesPoint 3)).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((boundaryValue C).app (op ⦋0⦌) W) := by
  have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := sliceSource)
    (G := Functor.uncurry.obj C) (objectIndex 3) (slicedPoint default))) hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  rw [← restrictSlices_evalAt C, ← orientedBoundary_evalAt_eq_boundaryValue C]
  exact e

end FusionFieldTheory.Extension
