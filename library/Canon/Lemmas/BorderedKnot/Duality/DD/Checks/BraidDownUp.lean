/-
The checks of the braid relation with two directions given.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.NearCheck

/-!
# The braid relation in a window

The listed tables of the braid relation pass the checks when the first two strands run down and
up.
-/

namespace BorderedKnot.DDWindow

theorem braidEquations_downUpDown :
    checkEquations 3 [false, true, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_downUpDown :
    checkGradings 3 [false, true, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_downUpDown :
    checkAllCommute 3 [false, true, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidEquations_downUpUp :
    checkEquations 3 [false, true, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_downUpUp :
    checkGradings 3 [false, true, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_downUpUp :
    checkAllCommute 3 [false, true, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

end BorderedKnot.DDWindow
