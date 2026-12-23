import Canon.CobordismProgram.Wall.Proofs.Relative.MorseAttached
import Canon.CobordismProgram.Wall.Proofs.Relative.StarPart

/-!
# The steps along the wall include locally in what they reach

In a class the bordisms which are one allowed part of a step along the wall include locally in
those with the data of the step on the wall; when these include locally in those without the slope,
the step includes locally in the middle, respectively in the class after the births.

## Main results

* `CobordismProgram.Relative.isLocal_wallMorseStep_le_wallMiddle`.
* `CobordismProgram.Relative.isLocal_wallBirthStep_le_wallOld`.
-/

open CategoryTheory Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (Sub IsLocal)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (CriticalData labelType)
open CobordismGeneral.Generation (isOpenCondition_morseStep isOpenCondition_birthStep
  isOpenCondition_isBeforeBirths)

noncomputable section

namespace CobordismProgram.Relative

variable {n : ℕ} {C : Sub (fieldBord (labelType (n + 1)))}

/-- One allowed part of the step of Morse points has the data of the step. -/
theorem wallMorseStep_le (k : ℕ) :
    wallMorseStep n k C ≤ Sub.inter (wallCriticalSub (isOpenCondition_morseStep k)) C :=
  fun _ _ z h ↦ ⟨wallMorseSub_le z h.1, h.2⟩

/-- The data of the step are those of its middle. -/
theorem wallMorseData_le (k : ℕ) :
    Sub.inter (wallCriticalSub (isOpenCondition_morseStep (n := n) k)) C ≤ wallMiddle n k C :=
  fun _ _ z h ↦ ⟨wallCriticalSub_mono _ _ (fun _ hJ ↦ hJ.1) z h.1, h.2⟩

/-- **The step of Morse points includes locally in its middle** when one allowed part includes
locally in the data of the step and these in the data of the middle. -/
theorem isLocal_wallMorseStep_le_wallMiddle {k : ℕ}
    (hparts : IsLocal (Sub.homOfLE (wallMorseStep_le (C := C) k)))
    (hslope : IsLocal (Sub.homOfLE (wallMorseData_le (C := C) k))) :
    IsLocal (Sub.homOfLE (wallMorseStep_le_wallMiddle (n := n) (k := k) (C := C))) := by
  have h := hparts.comp hslope
  rwa [Sub.homOfLE_comp] at h

variable {j : ℕ} {p : Fin (j + 2)} {C : Sub (fieldBord (labelType (j + 2)))}

/-- One allowed part of the step of births has the data of the step. -/
theorem wallBirthSub_inter_le :
    Sub.inter (wallBirthSub p) C ≤
      Sub.inter (wallCriticalSub (n := j + 1) (isOpenCondition_birthStep (p : ℕ))) C :=
  fun _ _ z h ↦ ⟨wallBirthSub_le p z h.1, h.2⟩

/-- The data of the step are in the class after it. -/
theorem wallBirthData_le :
    Sub.inter (wallCriticalSub (n := j + 1) (isOpenCondition_birthStep (p : ℕ))) C ≤
      wallOld (j + 1) ((p : ℕ) + 2) C :=
  fun _ _ z h ↦ ⟨wallCriticalSub_mono _ _
    (fun J hJ ↦ (CriticalData.isInFiltration_succ J).2 hJ.1) z h.1, h.2⟩

/-- **The step of births includes locally in the class after it** in a class which keeps centres
on the wall, when one allowed part includes locally in the data of the step and these in the data
of the class. -/
theorem isLocal_wallBirthStep_le_wallOld (hCh : Stage.IsHereditary C 0)
    (hC : KeepsCentresOnWall C) (hparts : IsLocal (Sub.homOfLE (wallBirthSub_inter_le (p := p)
      (C := C)))) (hslope : IsLocal (Sub.homOfLE (wallBirthData_le (p := p) (C := C)))) :
    IsLocal (Sub.homOfLE (wallBirthStep_le_wallOld p (C := C))) := by
  have h := ((isLocal_wallBirthStep p hCh hC).comp hparts).comp hslope
  rwa [Sub.homOfLE_comp, Sub.homOfLE_comp] at h

end CobordismProgram.Relative
