import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram

/-!
# The clasp of a top arc and a bottom arc

The bottom-top tangle `T₁` of type `(1, 1)`, which is inserted between two bottom-top tangles in
their composition, as a q-tangle diagram.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.tangleT`: this diagram.
-/

namespace FiniteTypeFoundations.QTangleDecomposition

/-- The bottom-top tangle `T₁` of type `(1, 1)` in the cube: one top arc and one bottom arc that
clasp, as a q-tangle diagram with the word `(+-)` on both boundary lines, so `p` is the left point
and `q` the right one.  The top arc, the component `0`, runs from `p` on the top line to `q` on the
top line and the bottom arc, the component `1`, from `q` on the bottom line to `p` on the bottom
line, as for every bottom-top tangle.  The clasp is the one with linking number `-1`: the strand
from the bottom left to the top right is over at both crossings, and for these directions both
crossings are negative.

See more: chm-functorial-lmo-invariant p.11
See more: chm-functorial-lmo-invariant p.25
See more: chm-functorial-lmo-invariant p.10
Convention: the figure for `g = 1`, ends directed as on p.10; the handedness of the clasp is that of p.25's minus strut `y₋ y₊`: linking number `-1`; decomposed with the maximum of the bottom arc born on the right of the top arc; blackboard framing; components `0` top, `1` bottom. -/
def tangleT : QTangleDecomposition (Fin 2) where
  levels :=
    let p : NonAssocWord Bool := .of false * .of true
    let q : NonAssocWord Bool := .of false * (.of true * (.of false * .of true))
    let r : NonAssocWord Bool := .of false * (.of true * .of false * .of true)
    let s : NonAssocWord Bool := .of false * (.of false * .of true * .of true)
    [⟨.cap (.of () * .of () * .of ()) 2 (hi := by decide), p, p * p, rfl, rfl, by decide⟩,
      ⟨.move true (.of ()) 0 (.of ()) (.of ()) (.of () * .of ()) (hi := by decide), p * p, q,
        rfl, rfl, by decide⟩,
      ⟨.move false (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide), q, r, rfl,
        rfl, by decide⟩,
      ⟨.crossing true (.of () * (.of () * .of ())) 1 (hi := by decide), r, s, rfl, rfl,
        by decide⟩,
      ⟨.crossing true (.of () * (.of () * .of ())) 1 (hi := by decide), s, r, rfl, rfl,
        by decide⟩,
      ⟨.move true (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide), r, q, rfl,
        rfl, by decide⟩,
      ⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of () * .of ()) (hi := by decide), q, p * p,
        rfl, rfl, by decide⟩,
      ⟨.cup (.of () * (.of () * .of ())) 0 (hi := by decide), p * p, p, rfl, rfl, by decide⟩]
  top := .of false * .of true
  bottom := .of false * .of true
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0),
      (7, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)],
    [(8, 1), (7, 3), (6, 3), (5, 3), (4, 3), (3, 3), (2, 3), (1, 3),
      (1, 2), (2, 2), (3, 2), (4, 1), (5, 2), (6, 2), (7, 2), (8, 0)]]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

end FiniteTypeFoundations.QTangleDecomposition
