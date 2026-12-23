import Canon.CobordismProgram.Wall.Proofs.Collar.Excision
import Canon.CobordismProgram.Wall.Proofs.Relative.StepLocal

/-!
# Allowed parts of the steps along the wall among collared bordisms

Among the collared bordisms the bordisms which are one allowed part of a step along the wall
include locally in those with the data of the step on the wall, since each point of these has an
allowed neighbourhood.

## Main results

* `CobordismProgram.Collar.isLocal_wallMorseStep_le`.
* `CobordismProgram.Collar.isLocal_wallBirthSub_inter_le`.
-/

open CategoryTheory Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (Sub IsLocal)
open CobordismGeneral (labelType isPointProperty_isCriticalIn)
open CobordismGeneral.Generation (isOpenCondition_morseStep isOpenCondition_birthStep)

noncomputable section

namespace CobordismProgram.Collar

/-- Among collared bordisms one allowed part of the step of Morse points includes locally in the
data of the step on the wall. -/
theorem isLocal_wallMorseStep_le (n k : ℕ) :
    IsLocal (Sub.homOfLE (Relative.wallMorseStep_le (C := collarSub n) k)) :=
  isLocal_singleSub_le_pointSub_collarSub (Relative.isPartProperty_wallMorsePart n k)
    (Relative.isPointProperty_atWall
      (isPointProperty_isCriticalIn (isOpenCondition_morseStep (n := n) k)))
    (fun _ _ _ hW p hp ↦ hW.1 p hp)
    (fun y hy e he ↦ Relative.exists_wallMorsePart_nhds y hy e he) _

/-- Among collared bordisms one allowed part of the step of births includes locally in the data
of the step on the wall. -/
theorem isLocal_wallBirthSub_inter_le {j : ℕ} (p : Fin (j + 2)) :
    IsLocal (Sub.homOfLE (Relative.wallBirthSub_inter_le (p := p) (C := collarSub (j + 1)))) :=
  isLocal_singleSub_le_pointSub_collarSub (Relative.isPartProperty_wallBirthPart p)
    (Relative.isPointProperty_atWall
      (isPointProperty_isCriticalIn (isOpenCondition_birthStep (n := j + 1) (p : ℕ))))
    (fun _ _ _ hW q hq ↦ hW.1 q hq)
    (fun y hy e he ↦ Relative.exists_wallBirthPart_nhds p y hy e he) _

end CobordismProgram.Collar
