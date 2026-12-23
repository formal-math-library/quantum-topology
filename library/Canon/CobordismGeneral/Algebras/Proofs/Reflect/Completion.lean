import Canon.CobordismGeneral.Algebras.Proofs.HomTransfer
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints

/-!
# Adjoints between images in a completion

A completion of a 2-fold Segal space with complete spaces of arrows is a levelwise weak
equivalence on them, so a 1-morphism of it has a left or a right adjoint as soon as its image in
the completion has one.

## Main results

* `CobordismGeneral.Algebras.exists_isAdjointPair_left_of_isCompletion`,
  `exists_isAdjointPair_right_of_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.AdmitsAdjoints CobordismLow.DimensionTwo.DualPart

namespace CobordismGeneral.Algebras

variable {X Y : NUpleSimplicialSpace.{u} 2} {i : X ⟶ Y} (hi : IsCompletion i)
  (hc : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y)) {g : levelPoint (X.cells 1) 1}

include hi hc

/-- A 1-morphism has a left adjoint when its image in the completion has one, and that one is
then in the component of an image. -/
theorem exists_isAdjointPair_left_of_isCompletion {l : levelPoint (Y.cells 1) 1}
    (h : IsAdjointPair (Y.cells 1) l (mapPoint (cellsMap 1 i) g)) :
    ∃ l₀, IsAdjointPair (X.cells 1) l₀ g ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 i) l₀) = SSet.π₀.mk l :=
  exists_isAdjointPair_left_of_map i hi.1 hi.2.1
    (fun x y => isWeakEquivalence_homSpaceMap_app_of_isCompletion hi (hc x y)) g h

/-- A 1-morphism has a right adjoint when its image in the completion has one, and that one is
then in the component of an image. -/
theorem exists_isAdjointPair_right_of_isCompletion {r : levelPoint (Y.cells 1) 1}
    (h : IsAdjointPair (Y.cells 1) (mapPoint (cellsMap 1 i) g) r) :
    ∃ r₀, IsAdjointPair (X.cells 1) g r₀ ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 i) r₀) = SSet.π₀.mk r :=
  exists_isAdjointPair_right_of_map i hi.1 hi.2.1
    (fun x y => isWeakEquivalence_homSpaceMap_app_of_isCompletion hi (hc x y)) g h

end CobordismGeneral.Algebras
