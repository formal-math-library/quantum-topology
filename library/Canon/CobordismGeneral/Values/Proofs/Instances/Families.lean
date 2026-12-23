import Canon.CobordismGeneral.Values.Proofs.Instances.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachPath
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Steps

/-!
# The chosen components on the standard families

Old data with the boundary of the cube carry a unit when the cube times the old data does. So on
a family of such old data every theory has units on all members as soon as it has one on the
standard member and, in the top index, the member with one reversed vector is the standard one
followed by an endomorphism of the bordisms.

## Main results

* `CobordismGeneral.Values.mk_mem_classesOver_sideUnitClasses_of_lt`, and `_of_reflection`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Generation (framingSimplices)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
  {O Y : Local.Diagram (j + 2)} {σ : cubePart j Local.pairOld ⟶ O}

variable {k n : ℕ}

/-- **Units on every member from the standard one**, below the top index. -/
theorem mk_mem_classesOver_sideUnitClasses_of_lt (hC : IsSymmetricMonoidalComplete C) (hk : k < n)
    (w : O ⋙ tensorRight (framingSimplices k n) ⟶ Y)
    (h₀ : Local.classesOver (σ ≫ Local.insertParam O (coordinateFraming hk.le) ≫ w)
      (unitClasses hC) = Set.univ)
    (y : (mapSpace Y (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ Local.classesOver w
      (Local.pointClasses (Local.classesOver σ (unitClasses hC)) (framingSimplices k n)) := by
  rw [classesOver_pointClasses_framing_eq_univ_of_lt _ hk w (by rwa [← Local.classesOver_comp])]
  trivial

/-- **Units on every member from the standard one**, in the top index. -/
theorem mk_mem_classesOver_sideUnitClasses_of_reflection (hC : IsSymmetricMonoidalComplete C)
    (i₀ : Fin n) (w : O ⋙ tensorRight (framingSimplices n n) ⟶ Y) (φ : Y ⟶ Y)
    (hφ : σ ≫ Local.insertParam O (reflectedFraming i₀) ≫ w =
      (σ ≫ Local.insertParam O (coordinateFraming le_rfl) ≫ w) ≫ φ)
    (h₀ : Local.classesOver (σ ≫ Local.insertParam O (coordinateFraming le_rfl) ≫ w)
      (unitClasses hC) = Set.univ)
    (y : (mapSpace Y (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ Local.classesOver w
      (Local.pointClasses (Local.classesOver σ (unitClasses hC)) (framingSimplices n n)) := by
  have e : ∀ t, Local.insertParam (cubePart j Local.pairOld) t ≫
      Functor.whiskerRight σ (tensorRight (framingSimplices n n)) ≫ w =
        σ ≫ Local.insertParam O t ≫ w := fun t ↦ by
    rw [← Category.assoc, ← Local.insertParam_naturality, Category.assoc]
  rw [← Local.classesOver_whiskerRight_pointClasses, ← Local.classesOver_comp,
    classesOver_pointClasses_framing_eq_univ_of_reflection
    _ i₀ _ φ (by rw [e, e]; exact hφ) (by rw [e]; exact h₀)]
  trivial

end CobordismGeneral.Values
