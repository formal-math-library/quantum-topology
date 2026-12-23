/-
The free symmetric monoidal bicategory on a fully dual pair classifies fully dualizable objects.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Generic
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Existence
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Modification
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Transformation

/-!
# The free fully dual pair classifies fully dualizable objects

Evaluation at the positive point identifies the homomorphisms out of the free symmetric monoidal
bicategory on a fully dual pair with the core of the fully dualizable objects of the target.

## Main results

* `CobordismLow.FreeFramed.classifiesFullyDualizable`
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLow.FreeFramed

open Canon.SymmetricMonoidalPresentation

/-- Evaluation at the positive point of the presented bicategory satisfies the three conditions
for every target. -/
theorem classifiesFullyDualizable (C : Type u) [Bicategory.{w, v} C]
    [Canon.SymmetricMonoidalBicategory C] :
    ClassifiesFullyDualizable
      (Free.mk (P := presentation) (.of Canon.Bord2.Oriented.Point.plus)) C where
  exists_value y hy := exists_value y hy
  exists_component _ _ _ hf :=
    (exists_transformation hf).imp fun _ h => ⟨eqToIso h⟩
  existsUnique_modification α := existsUnique_modification α

end CobordismLow.FreeFramed
