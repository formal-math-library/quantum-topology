/-
The four types of crossings are determined by the directions of the strands and the sign.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# The four types of crossings of an oriented tangle diagram

Cautis and Kamnitzer number the crossings from one to four.  In the types one and two the two
strands point the same way, and the types one and four are the positive crossings.  This fixes the
type of every crossing.  The types one and three have the same picture without directions, and so
do the types two and four.

## Main results

* `CautisKamnitzer.crossingType_eq_iff`, `CautisKamnitzer.crossingType_picture`
-/

namespace CautisKamnitzer

open Diagram Diagram.Layered Piece TangleDiagram

/-- **The type of a crossing** is determined by whether its strands point the same way and by its
sign. -/
theorem crossingType_eq_iff (x y o : Bool) (D : TangleDiagram [x, y] [y, x])
    (hD : D.1 = [([], cross x y o, [])]) (l : Fin 4) :
    crossingType x y o = l ↔ ((l = 0 ∨ l = 1) ↔ x = y) ∧
      ((l = 0 ∨ l = 3) ↔ Sliced.signs D.toSliced D.lineDirections = [1]) := by
  have h : Sliced.signs D.toSliced D.lineDirections = [if (x == y) == o then 1 else -1] := by
    obtain ⟨ls, h⟩ := D
    subst hD
    cases x <;> cases y <;> cases o <;> rfl
  rw [h]
  revert l
  cases x <;> cases y <;> cases o <;> decide

/-- The types one and three are the crossings in which the strand from the lower left passes
over. -/
theorem crossingType_picture (x y o : Bool) :
    (crossingType x y o = 0 ∨ crossingType x y o = 2) ↔ o = true := by
  cases x <;> cases y <;> cases o <;> decide

end CautisKamnitzer
