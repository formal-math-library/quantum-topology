/-
Bottom tangles with a given number of components, as sliced words.
-/
import Canon.Diagram.BottomTangle

/-!
# Bottom tangles with `n` components

An `n`-component bottom tangle `T = T₁ ∪ … ∪ Tₙ` is a framed tangle in a cube which consists of
`n` arcs and has no closed component; its `2n` end points lie on a line in the bottom face, and
the arc `Tᵢ` runs from the end point `2i` to the end point `2i - 1`, the end points being numbered
from the left.  This file names the sliced words that draw such tangles.

## Main definitions

* `Diagram.Sliced.IsBottomTangleWord w n`: the sliced word `w` draws an `n`-component bottom
  tangle.
-/

namespace Diagram

namespace Sliced

/-- The sliced word `w` draws an `n`-component bottom tangle `T = T₁ ∪ … ∪ Tₙ`: a tangle made of
`n` arcs and of no closed component, with all of its `2n` end points on the bottom line and none
at the top, in which every arc joins two neighbouring end points, the first with the second, the
third with the fourth, and so on from the left.  The arc `Tᵢ` is read as directed from the
end point `2i` to the end point `2i - 1`, and the tangle as framed by the blackboard framing of
the drawing.

See more: habiro-le-unified-simple-lie p.18
See more: habiro-unified-wrt p.4
See more: habiro-le-unified-simple-lie p.18
Convention: the tangle in the cube is given by a sliced drawing, a word in the elementary pieces, which is undirected and carries its blackboard framing; the code counts end points and arcs from `0`, so the arc `Tᵢ` is the arc `i - 1` there, between the ends `2i - 2` and `2i - 1`. -/
def IsBottomTangleWord (w : List (List Elementary)) (n : ℕ) : Prop :=
  IsBottomTangle w n

instance IsBottomTangleWord.instDecidable (w : List (List Elementary)) (n : ℕ) :
    Decidable (IsBottomTangleWord w n) := by
  unfold IsBottomTangleWord
  infer_instance

end Sliced

end Diagram
