import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MiddleScalars
import Canon.CobordismProgram.Noncompact.Proofs.Values.Forced

/-!
# The births of indices zero and one force units in every target

Every map out of the bordisms with minima, saddles and births of indices zero and one lies over
families of unit configurations on these births.  The target is any symmetric monoidal complete
2-fold Segal space; it needs no duals.

## Main results

* `CobordismProgram.Noncompact.mk_mem_classesOver_birthZeroOne`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow CobordismLow.Local CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub_le saddleSub
  saddleSub_le birthSub)
open CobordismLow.Sites (birthZeroOneOld birthZeroOnePair rotatedFrames stdReading)
open CobordismLow.Slices (directionSimplices)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Every map lies over families of unit configurations on the first births**, in any symmetric
monoidal complete target. -/
theorem mk_mem_classesOver_birthZeroOne (hC : IsSymmetricMonoidalComplete C)
    (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌) :
    SSet.π₀.mk y ∈ classesOver (birthZeroOneOld ≫
        Sub.homOfLE (minimumSub_le.trans saddleSub_le))
      (pointClasses (adjunctionClasses hC) directionSimplices) := by
  have hZ := isSymmetricMonoidalComplete_curry_model hC
  let g := Sub.homOfLE (noCriticalSub_le.trans (minimumSub_le.trans saddleSub_le))
  let w := birthZeroOnePair ≫ Sub.homOfLE saddleSub_le
  obtain ⟨⟨gl, hl⟩, gr, hr⟩ := exists_pairFace_regularBoxes
  rw [classesOver_pointClasses, Set.mem_iInter]
  intro t
  obtain ⟨x₂, hx₂⟩ := exists_π₀_mk_cellValue_idle w t y _ (𝟙 birthSub.toDiagram)
    (pairFace_mem (α := SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (by decide) (by decide))
    ⟨_, saddleSub_le _ ((birthZeroOnePair.app _).app _
      (⟨_, pairFace_mem (by decide) (by decide)⟩, t)).2⟩ rfl
    (rotatedFrames.surjects_pairMap_top (stdReading _) _
      (fun j ↦ show (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).toOrderHom j ≤ (2 : Fin 4)
        by revert j; decide) fun _ ↦ rfl)
  obtain ⟨x₁, hx₁⟩ := exists_π₀_mk_birthZeroOnePair_bottom y t
  obtain ⟨z, hz⟩ := exists_π₀_mk_birthZeroOnePair_long t
  refine mk_mem_classesOver.2 ⟨_, ?_, isUnitConfiguration_of_scalars
    ((mapSpace.precomp (insertParam (part pairRegion).toDiagram t ≫ w) (model C)).app (op ⦋0⦌) y)
    (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)) hZ
    (isIso_ofEdge_cellValue_member w t y hZ g
      (z := ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_lowerLeft (stdReading _) gl _ hl⟩) rfl)
    (isIso_ofEdge_cellValue_member w t y hZ g
      (z := ⟨_, rotatedFrames.pairMap_mem_noCriticalSub_upperRight (stdReading _) gr _ hr⟩) rfl)
    (isIso_ofEdge_cellValue_member_of_π₀_eq w t y hZ g hz) hx₁ hx₂
    (hasScalars_cellValue_middle hC y t)⟩
  rw [show birthZeroOneOld ≫ Sub.homOfLE (minimumSub_le.trans saddleSub_le) =
      Functor.whiskerRight (Sub.homOfLE (part_mono (pairOld_le.trans pairCell_le)))
        (tensorRight directionSimplices) ≫ w from rfl,
    ← Category.assoc (insertParam (part pairOld).toDiagram t), ← insertParam_naturality,
    Category.assoc]
  simp only [Canon.mapSpace.precomp_comp]
  rfl

end CobordismProgram.Noncompact
