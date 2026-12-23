/-
The dual pair underlying fully dual data.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Presentation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse

/-!
# The dual pair of fully dual data

Fully dual data contain a dual pair and a Serre datum on their object, so that the object is fully
dualizable.

## Main definitions

* `CobordismLow.FullyDualData.serreData`: the dual pair with the right adjoint of the evaluation.

## Main results

* `CobordismLow.FullyDualData.isFullyDualizableObject`: the object is fully dualizable.
* `CobordismLow.FreeFramed.isFullyDualizableObject_plus`: so is the generator of the presentation.
-/

universe w v u

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData

namespace FullyDualData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  (D : FullyDualData M)

/-- The dual pair of fully dual data, the coevaluation turned to have the dual first. -/
abbrev dualData : DualData D.plus where
  dual := D.minus
  ev := D.ev
  coev := D.coev ≫ braiding D.plus D.minus
  zigzag := ⟨D.cuspPlus⟩
  zigzag' := ⟨D.cuspMinus⟩

/-- The dual pair of fully dual data with the chosen right adjoint of its evaluation. -/
abbrev serreData : SerreData D.plus where
  toDualData := D.dualData
  evRight := D.evRight
  adj := D.adjRight

end FullyDualData

/-- The object of fully dual data is fully dualizable. -/
theorem FullyDualData.isFullyDualizableObject {M : Type u} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategory M] (D : FullyDualData M) : IsFullyDualizableObject D.plus :=
  D.dualData.isFullyDualizableObject_of_adjoints (IsRightAdjoint.mk D.adjLeft)
    (IsLeftAdjoint.mk D.adjRight)

/-- The positive point of the presented bicategory is fully dualizable. -/
theorem FreeFramed.isFullyDualizableObject_plus :
    IsFullyDualizableObject
      (SymmetricMonoidalPresentation.Free.mk (P := FreeFramed.presentation)
        (.of Canon.Bord2.Oriented.Point.plus)) :=
  FreeFramed.universalData.isFullyDualizableObject

end CobordismLow
