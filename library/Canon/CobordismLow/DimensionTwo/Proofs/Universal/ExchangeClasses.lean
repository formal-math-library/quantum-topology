import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses

/-!
# Families of pairs with a universal cap in every corner

When the regular boxes of all members of a family of pairs are invertible and the corner of each
member carries the unit of an adjunction, every map lies over families of chosen members.

## Main results

* `CobordismLow.Local.mk_mem_classesOver_pointClasses_of_isUnitCorner`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart (IsUnitCorner oldCorner)
open Canon (mapSpace)

namespace CobordismLow.Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {Y : Diagram 2} {L : SSet.{0}}

/-- **A universal cap in every corner gives chosen families.** -/
theorem mk_mem_classesOver_pointClasses_of_isUnitCorner (hC : IsSymmetricMonoidalComplete C)
    (w : (part pairOld).toDiagram ⋙ tensorRight L ⟶ Y)
    (hreg : ∀ s, classesOver (insertParam (part pairOld).toDiagram s ≫ w) (regularClasses C) =
      Set.univ)
    (y : (mapSpace Y (model C)) _⦋0⦌)
    (hy : ∀ s, IsUnitCorner (oldCorner ((mapSpace.precomp
        (insertParam (part pairOld).toDiagram s ≫ w) (model C)).app (op ⦋0⦌) y))
      (isSymmetricMonoidalComplete_curry_model hC)) :
    SSet.π₀.mk y ∈ classesOver w (pointClasses (adjunctionClasses hC) L) := by
  rw [classesOver_pointClasses, Set.mem_iInter]
  intro s
  have hr := (hreg s).symm.subset (Set.mem_univ (SSet.π₀.mk y))
  rw [mk_mem_classesOver] at hr ⊢
  exact ((adjunctionClasses_inter_regularClasses hC).symm.subset
    ⟨mk_mem_classesOver.2 ⟨_, rfl, hy s⟩, hr⟩).1

end CobordismLow.Local
