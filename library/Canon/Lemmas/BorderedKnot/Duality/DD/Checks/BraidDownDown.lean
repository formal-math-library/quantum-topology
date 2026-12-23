/-
The checks of the braid relation with two directions given.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.NearCheck

/-!
# The braid relation in a window

The listed tables of the braid relation pass the checks when the first two strands run down and
down.
-/

namespace BorderedKnot.DDWindow

theorem braidEquations_downDownDown :
    checkEquations 3 [false, false, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_downDownDown :
    checkGradings 3 [false, false, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_downDownDown :
    checkAllCommute 3 [false, false, false] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidEquations_downDownUp :
    checkEquations 3 [false, false, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidGradings_downDownUp :
    checkGradings 3 [false, false, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

theorem braidCommutes_downDownUp :
    checkAllCommute 3 [false, false, true] braidWord braidWord'
      braidMap braidHomotopy [] braidBack braidHomotopy' = true := by
  decide +kernel

end BorderedKnot.DDWindow
