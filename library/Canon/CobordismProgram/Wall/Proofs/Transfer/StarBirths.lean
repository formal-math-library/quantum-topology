import Canon.CobordismProgram.DomainWall.Proofs.Configuration
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairStep
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarAxisLinks
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarOldLeg
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPairLeg
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarShrinkSweep

/-!
# The steps by pairs along the wall

The collared stars with their fold on the wall straighten, which gives the old leg and the leg of
the pairs of a step by pairs along the wall, so the configurations on the wall make such a step.
Pulled back along the arctangent the configurations of the level models make the same step of
the filtration of the collared bordisms.

## Main results

* `CobordismProgram.Transfer.exists_isFoldStraightening`: the straightening.
* `CobordismProgram.Transfer.isPairAttached_wallPairOldMap`: the step on the wall.
* `CobordismProgram.Transfer.isPairAttached_toCollar_pairOldMap`: the step by the level models.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.Local (Index Sub part part_mono IsPairAttached)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (StraightData cubeOld cubeOld_le_long cubeLong_le oldInclusion
  pairFamilies framingSimplices)
open CobordismProgram.Collar (collarSub collarFiltration monotone_collarFiltration bandFiltration
  toCollar wallSimplices wallPairOldMap)
open CobordismProgram.Relative (wallOld_le_wallOld_succ)

noncomputable section

namespace CobordismProgram.Transfer

variable {j k : ℕ}

/-- **The collared stars with their fold on the wall straighten**: the squeeze and the shrink
across the wall, then the stages along the axis and across it. -/
theorem exists_isFoldStraightening (p : Fin (j + 2)) (d : Index (j + 2)) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
      (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
        StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)),
      IsFoldStraightening H T :=
  exists_isFoldStraightening_of_isAxisStage isAxisStage_starCollarShrinkEnd
    (fun _ x ↦ isWallAxis_starCollarShrinkEnd x) transGen_collarShrunk

variable (hk : k + 1 ≤ j + 1)

/-- **The step by pairs on the wall.** -/
theorem isPairAttached_wallPairOldMap :
    IsPairAttached (wallPairOldMap j hk)
      (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeOld_le_long j)))
        (tensorRight (wallSimplices j k)))
      (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeLong_le j))) (tensorRight _))
      (Sub.homOfLE (wallOld_le_wallOld_succ (p := (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)))
        (C := collarSub (j + 1)))) :=
  Collar.isPairAttached_wallPairOldMap hk
    (fun d ↦ by
      obtain ⟨n, H, T, h⟩ := exists_isFoldStraightening ⟨k, hk.trans (Nat.le_succ _)⟩ d
      exact h.isWeakEquivalence_inf_filtration_zero)
    fun d ↦ by
      obtain ⟨n, H, T, h⟩ := exists_isFoldStraightening ⟨k, hk.trans (Nat.le_succ _)⟩ d
      exact h.isWeakEquivalence_fromPreimage_wallPairPart

/-- **The step of the filtration of the collared bordisms**: the old data of the level models,
lifted to the band and pulled back along the arctangent, make it. -/
theorem isPairAttached_toCollar_pairOldMap
    (v : (part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (k + 1) (j + 1)) ⟶
      (bandFiltration (j + 1) (k + 1)).toDiagram)
    (hv : v ≫ (bandFiltration (j + 1) (k + 1)).ι =
      Host.levelOld j k ≫ oldInclusion j k ≫ pairFamilies j k (hk.trans (Nat.le_succ _))) :
    IsPairAttached (v ≫ toCollar (j + 1) (k + 1))
      (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeOld_le_long j)))
        (tensorRight (framingSimplices (k + 1) (j + 1))))
      (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeLong_le j)))
        (tensorRight (framingSimplices (k + 1) (j + 1))))
      (Sub.homOfLE (monotone_collarFiltration (n := j + 1) (k + 1).le_succ)) :=
  Wall.isPairAttached_toCollar hk v hv (isPairAttached_wallPairOldMap hk)

end CobordismProgram.Transfer
