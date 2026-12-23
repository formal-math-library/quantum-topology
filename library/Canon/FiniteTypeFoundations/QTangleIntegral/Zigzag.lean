import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram

/-!
# The strand with one minimum and one maximum

The q-tangle diagram whose integral is the inverse of the series `ν` of the unknot.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.zigzag`: the strand with one minimum and one maximum.
-/

namespace FiniteTypeFoundations

open Kontsevich

namespace QTangleDecomposition

/-- The strand with one minimum on the left and one maximum on the right, directed downwards at
both of its ends: from the top, a maximum is born to the right of the strand, one move takes
`x (x x)` to `(x x) x`, and the two left points meet in a minimum. -/
def zigzag : QTangleDecomposition (Fin 1) where
  levels :=
    let p : NonAssocWord Bool := .of false
    let q : NonAssocWord Bool := .of false * (.of true * .of false)
    let r : NonAssocWord Bool := .of false * .of true * .of false
    [⟨.cap (.of () * .of ()) 1 (hi := by decide), p, q, rfl, rfl, by decide⟩,
      ⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide), q, r, rfl, rfl,
        by decide⟩,
      ⟨.cup (.of () * .of ()) 0 (hi := by decide), r, p, rfl, rfl, by decide⟩]
  top := .of false
  bottom := .of false
  joins := rfl
  closed := fun _ => false
  walk := fun _ => [(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (1, 2), (2, 2), (3, 0)]
  walk_nodup := fun _ => ⟨by decide, by decide⟩
  covers := fun s hs => ⟨0, by revert s; decide, fun y _ => Subsingleton.elim _ _⟩
  walk_ne_nil := by decide
  walk_arc := fun _ _ => ⟨by decide, by decide⟩
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

end QTangleDecomposition

end FiniteTypeFoundations
