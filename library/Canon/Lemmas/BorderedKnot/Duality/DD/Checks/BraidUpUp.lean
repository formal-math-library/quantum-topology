/-
The checks of the braid relation with two directions given.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.NearCheck

/-!
# The braid relation in a window

The listed tables of the braid relation pass the checks when the first two strands run up and
up.
-/

namespace BorderedKnot.DDWindow

theorem braidEquations_upUpDown :
    checkEquations 3 [true, true, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_upUpDown :
    checkGradings 3 [true, true, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_upUpDown :
    checkAllCommute 3 [true, true, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidEquations_upUpUp :
    checkEquations 3 [true, true, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_upUpUp :
    checkGradings 3 [true, true, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_upUpUp :
    checkAllCommute 3 [true, true, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

end BorderedKnot.DDWindow
