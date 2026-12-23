import Canon.FiniteTypeFoundations.QTangleIntegral.Diagram

/-!
# Small q-tangle diagrams

The diagrams used as examples: vertical strands without a level, one crossing with each pair of
directions, one move of brackets on three rising strands, alone and above a crossing, the maximum and the
minimum alone, and the round circle.
-/

namespace FiniteTypeFoundations.QTangleExamples

/-- The strand directed downwards, without a level. -/
def straight : QTangleDecomposition (Fin 1) where
  levels := []
  top := .of false
  bottom := .of false
  joins := rfl
  closed := fun _ => false
  walk := fun _ => [(0, 0)]
  walk_nodup := fun _ => ⟨by decide, by decide⟩
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := fun _ _ => ⟨by decide, by decide⟩
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A crossing of two strands directed downwards, the strand from the bottom left to the top
right passing over when `pos` holds; the component `0` starts at the top left. -/
def crossingDown (pos : Bool) : QTangleDecomposition (Fin 2) where
  levels := [⟨.crossing pos (.of ()) 0 (hi := by decide), .of false * .of false,
    .of false * .of false, rfl, rfl, by cases pos <;> decide⟩]
  top := .of false * .of false
  bottom := .of false * .of false
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0), (1, 1)], [(0, 1), (1, 0)]]
  walk_nodup := fun x => ⟨by revert x; decide, by revert x; cases pos <;> decide⟩
  covers := by cases pos <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by decide
  walk_arc := by cases pos <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A crossing of a falling strand, the component `0`, with a rising one, the component `1`, the
strand from the bottom left to the top right passing over. -/
def crossingMixed : QTangleDecomposition (Fin 2) where
  levels := [⟨.crossing true (.of ()) 0 (hi := by decide), .of false * .of true,
    .of true * .of false, rfl, rfl, by decide⟩]
  top := .of false * .of true
  bottom := .of true * .of false
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0), (1, 1)], [(1, 0), (0, 1)]]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Three strands directed upwards, with the move of brackets from `(x x) x` below to `x (x x)`
above. -/
def moveUp : QTangleDecomposition (Fin 3) where
  levels := [⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide),
    .of true * (.of true * .of true), .of true * .of true * .of true, rfl, rfl, by decide⟩]
  top := .of true * (.of true * .of true)
  bottom := .of true * .of true * .of true
  joins := rfl
  closed := fun _ => false
  walk := fun i => [(1, i.val), (0, i.val)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Three strands directed upwards: the move of brackets of `moveUp` above a positive crossing of
the two left ones; the component `i` runs through the point `i` of the top line. -/
def moveCrossing : QTangleDecomposition (Fin 3) where
  levels := [⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of ()) (hi := by decide),
      .of true * (.of true * .of true), .of true * .of true * .of true, rfl, rfl, by decide⟩,
    ⟨.crossing true (.of () * .of ()) 0 (hi := by decide), .of true * .of true * .of true,
      .of true * .of true * .of true, rfl, rfl, by decide⟩]
  top := .of true * (.of true * .of true)
  bottom := .of true * .of true * .of true
  joins := rfl
  closed := fun _ => false
  walk := ![[(2, 1), (1, 0), (0, 0)], [(2, 0), (1, 1), (0, 1)], [(2, 2), (1, 2), (0, 2)]]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A maximum, run through from right to left: the bottom word is `(+-)`. -/
def capArc : QTangleDecomposition (Fin 1) where
  levels := [⟨.cap (.of ()) 0 (hi := by decide), 1, .of false * .of true, rfl, rfl, by decide⟩]
  top := 1
  bottom := .of false * .of true
  joins := rfl
  closed := fun _ => false
  walk := fun _ => [(1, 1), (1, 0)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- A minimum, run through from left to right: the top word is `(+-)`. -/
def cupArc : QTangleDecomposition (Fin 1) where
  levels := [⟨.cup (.of ()) 0 (hi := by decide), .of false * .of true, 1, rfl, rfl, by decide⟩]
  top := .of false * .of true
  bottom := 1
  joins := rfl
  closed := fun _ => false
  walk := fun _ => [(0, 0), (0, 1)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- The round circle, falling along its left side. -/
def circle : QTangleDecomposition (Fin 1) where
  levels := [⟨.cap (.of ()) 0 (hi := by decide), 1, .of false * .of true, rfl, rfl, by decide⟩,
    ⟨.cup (.of ()) 0 (hi := by decide), .of false * .of true, 1, rfl, rfl, by decide⟩]
  top := 1
  bottom := 1
  joins := rfl
  closed := fun _ => true
  walk := fun _ => [(1, 0), (1, 1)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := fun _ h => absurd h (by decide)
  walk_circle := fun _ _ => by decide
  walk_start := fun _ _ => by decide

end FiniteTypeFoundations.QTangleExamples
