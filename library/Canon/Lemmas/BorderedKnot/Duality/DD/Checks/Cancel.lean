/-
The checks of the cancellation of two crossings.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.NearCheck

/-!
# The cancellation of crossings in a window

The listed tables of two crossings of opposite kinds pass the checks for all directions.
-/

namespace BorderedKnot.DDWindow

theorem cancelEquationsPos : ∀ up ∈ allBits 2,
    checkEquations 2 up (cancelWord true) []
      cancelMapPos cancelHomotopyPos [] cancelBackPos [] = true := by
  decide +kernel

theorem cancelGradingsPos : ∀ up ∈ allBits 2,
    checkGradings 2 up (cancelWord true) []
      cancelMapPos cancelHomotopyPos [] cancelBackPos [] = true := by
  decide +kernel

theorem cancelCommutesPos : ∀ up ∈ allBits 2,
    checkAllCommute 2 up (cancelWord true) []
      cancelMapPos cancelHomotopyPos [] cancelBackPos [] = true := by
  decide +kernel

theorem cancelEquationsNeg : ∀ up ∈ allBits 2,
    checkEquations 2 up (cancelWord false) []
      cancelMapNeg cancelHomotopyNeg [] cancelBackNeg [] = true := by
  decide +kernel

theorem cancelGradingsNeg : ∀ up ∈ allBits 2,
    checkGradings 2 up (cancelWord false) []
      cancelMapNeg cancelHomotopyNeg [] cancelBackNeg [] = true := by
  decide +kernel

theorem cancelCommutesNeg : ∀ up ∈ allBits 2,
    checkAllCommute 2 up (cancelWord false) []
      cancelMapNeg cancelHomotopyNeg [] cancelBackNeg [] = true := by
  decide +kernel

end BorderedKnot.DDWindow
