import Canon.CobordismProgram.Wall.Proofs.Models.WallPairClasses
import Canon.CobordismProgram.Wall.Proofs.Models.WallUpperLeft
import Canon.CobordismProgram.Wall.Proofs.Relative.PairStep

/-!
# The step by pairs of standard cubics on the wall

The configurations on the wall and their moving long boxes are the data of a step by pairs along
the wall among collared bordisms: their upper left boxes attach the middle of the step and off the
boundary the moving boxes are stars with all centres on the wall.  So their old data make the step,
given the two legs of the star families.

## Main results

* `CobordismProgram.Collar.isPairAttached_wallPairOldMap`: the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow
open CobordismLow.Local (Index Sub part IsPairAttached)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismGeneral.Generation (cubeOld_le_long cubeLong_le)
open CobordismProgram.Relative (wallStarPart wallPairPart wallOld_le_wallOld_succ
  isPairAttached_wallOld)

noncomputable section

namespace CobordismProgram.Collar

variable {j k : ℕ} (hk : k + 1 ≤ j + 1)

/-- **The step by pairs of standard cubics on the wall.** -/
theorem isPairAttached_wallPairOldMap
    (hold : ∀ d : Index (j + 2), Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show wallStarPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) d ⊓
          (CobordismGeneral.Generation.filtration (j + 1) 0).set d ≤
        wallStarPart ⟨k, hk.trans (Nat.le_succ _)⟩ (collarSub (j + 1)) d from inf_le_left)))
    (hpair : ∀ d : Index (j + 2), Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage
      (wallPairPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) d)
      ((start _ ≫ wallBendFamilies j hk).app d))) :
    IsPairAttached (wallPairOldMap j hk)
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono (cubeOld_le_long j)))
        (tensorRight (wallSimplices j k)))
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono (cubeLong_le j))) (tensorRight _))
      (Sub.homOfLE (wallOld_le_wallOld_succ (p := (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)))
        (C := collarSub (j + 1)))) :=
  isPairAttached_wallOld (p := (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)))
    (C := collarSub (j + 1)) (isLocal_wallBirthStep_le_wallOld _) (wallPairMap j hk)
    (whiskerRight_wallPairMap j hk)
        (exists_attached_wallUpperLeft hk _ (by rw [Category.assoc, wallPairMap_ι j hk]))
    (wallBendFamilies j hk)
    (by rw [start_wallBendFamilies, wallPairMap_ι j hk])
    (fun u t ↦ wallBendFamilies_mem_wallBirthStep hk u t)
    (fun z hz ↦ wallBendFamilies_boundary hk z hz) (fun u ↦ finish_wallBendFamilies_mem hk _)
    (fun z s hz hs ↦ wallBendFamilies_middle hk z s hz hs)
    (fun z hz ↦ mem_boundary_of_start_wallBendFamilies hk z hz)
    (fun _ _ z hz ↦ wallBendFamilies_mem_wallStarPart hk z hz) hold hpair

end CobordismProgram.Collar
