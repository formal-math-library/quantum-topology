/-
The checks of the braid relation with two directions given.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.NearCheck

/-!
# The braid relation in a window

The listed tables of the braid relation pass the checks when the first two strands run up and
down.
-/

namespace BorderedKnot.DDWindow

theorem braidEquations_upDownDown :
    checkEquations 3 [true, false, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_upDownDown :
    checkGradings 3 [true, false, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_upDownDown :
    checkAllCommute 3 [true, false, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidEquations_upDownUp :
    checkEquations 3 [true, false, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_upDownUp :
    checkGradings 3 [true, false, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_upDownUp :
    checkAllCommute 3 [true, false, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

end BorderedKnot.DDWindow
