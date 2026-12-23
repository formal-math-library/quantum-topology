import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismGeneral.Values.Proofs.Configuration.Boundary
import Canon.CobordismGeneral.Values.Proofs.FrameChange.Framings
import Canon.CobordismGeneral.Values.Proofs.FrameChange.Standard

/-!
# The top family at a reflected framing

The pair configurations are equivariant in the framing, with intervals and profile independent of
it. So in the top index the member of their old data at the framing with one vector reversed is
the standard one followed by the reflection of labelled bordisms.

## Main results

* `CobordismGeneral.Values.exists_reflection_of_pairFamilies`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (filtration framingSimplices cubeRegion cubeOld cubeOld_le_long
  cubeLong_le pairFamilies pairFraming pairCubeGrid_eq isBirthModel_pairFamilies)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

/-- **The top family at a reflected framing is the standard member reflected.** -/
theorem exists_reflection_of_pairFamilies
    (w : (Local.part (cubeOld j)).toDiagram ⋙ tensorRight (framingSimplices (j + 2) (j + 2)) ⟶
      (filtration (j + 1) (j + 2)).toDiagram)
    (hw : w ≫ (filtration (j + 1) (j + 2)).ι = Functor.whiskerRight
      (Local.Sub.homOfLE (Local.part_mono ((cubeOld_le_long j).trans (cubeLong_le j))))
        (tensorRight _) ≫ pairFamilies j (j + 1) le_rfl) :
    ∃ (i₀ : Fin (j + 2)) (φ : (filtration (j + 1) (j + 2)).toDiagram ⟶
        (filtration (j + 1) (j + 2)).toDiagram),
      cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (reflectedFraming i₀) ≫ w =
        (cubeSide (Local.pairOld_le_long.trans Local.pairLong_le) j ≫
          Local.insertParam _ (coordinateFraming le_rfl) ≫ w) ≫ φ := by
  have hle : cubeOld j ≤ cubeRegion j := (cubeOld_le_long j).trans (cubeLong_le j)
  refine ⟨0, criticalReflection (isReflectionStable_isInFiltration (n := j + 1 + 1) (j + 2))
    ((0 : Fin (j + 2)) + 1) (0 : Fin (j + 2)), ?_⟩
  have h := insertParam_flippedFraming (d := j + 1) (k := j + 2) (pairFraming j (j + 1))
    (Local.part (cubeOld j)).ι
    (fun x ↦ (isBirthModel_pairFamilies j (j + 1) (l := _)
      ⟨x.1, hle x.2⟩).isProfileModel_standardFrame _ (j + 1).succ_pos le_rfl)
    le_rfl 0 (fun p ↦ orthLast_flipFraming _ p)
    (fun r x p p' ↦ (pairCubeGrid_eq p p' j r x).1) (fun r x p p' ↦ (pairCubeGrid_eq p p' j r x).2)
    (fun _ _ _ ↦ rfl) (isReflectionStable_isInFiltration (j + 2)) (w := w) hw
  rw [flippedFraming_self] at h
  exact (congrArg (cubeSide _ j ≫ ·) h).trans (Category.assoc _ _ _).symm

end CobordismGeneral.Values
