import Canon.Diagram.Basic
import Canon.Lemmas.Braid.ClosureDiagram.Planar

/-!
# The closure of a braid word as a link diagram

A braid word on `n` strands is drawn from top to bottom, one crossing for each letter, and the
`n` ends at the bottom are joined to the `n` ends at the top by parallel arcs. The picture is a
link diagram, recorded here as a code in the sense of `Diagram.PD`, together with the orientation
in which every strand runs down the braid.

## Main definitions

* `Braid.closureDiagram w`: the diagram of the closure of the braid word `w`.
* `Braid.closureOrientation w`: the orientation of that diagram along the braid.

The arcs of the diagram are given by the rule `Braid.closureEdge w`. That the rule pairs the ends
of the crossings, and that the arcs can be drawn in the plane, is proved in
`Canon/Braid/ClosureArcs.lean` and `Canon/Lemmas/Braid/ClosureDiagram/Planar.lean` for the same
rule stated in the namespace `Braid.ClosureModel`; `Braid.closureEdge_eq_model` identifies the
two.
-/

namespace Braid

variable {n : ℕ}

/-- The indices of the letters of the word `w` that cross at the strand position `p`, in the
order of the word: the letter with index `i` crosses at the positions `i` and `i + 1`. -/
def lettersAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j => p = (w.get j).1.val ∨ p = (w.get j).1.val + 1

/-- The next letter of the word that crosses at the strand position `p`, going down the braid
and from the bottom back to the top, as a permutation of the indices of the letters; letters
that do not cross at `p` are left fixed. -/
def nextLetterAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) : Equiv.Perm (Fin w.length) :=
  (lettersAt w p).formPerm

/-- The strand position of a dart of the closed braid diagram. At the crossing of the letter with
index `i` the darts `0` and `1` lie at the position `i + 1`, to the right, and the darts `2` and
`3` at the position `i`, to the left. -/
def dartPosition (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) : ℕ :=
  if d.2 = 0 ∨ d.2 = 1 then (w.get d.1).1.val + 1 else (w.get d.1).1.val

/-- The dart of the crossing of the `j`-th letter that lies at the strand position `p`, below
the crossing if `below` is true and above it otherwise: the darts below are `0` on the right and
`3` on the left, the darts above are `1` on the right and `2` on the left. -/
def dartAt (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (p : ℕ) (below : Bool) : ZMod 4 :=
  if p = (w.get j).1.val then (if below then 3 else 2) else (if below then 0 else 1)

/-- The arcs of the closed braid diagram. A dart below a crossing is joined, along its strand
position, to the dart above the next crossing at that position; after the last such crossing the
arc runs around the closure to the first one. A dart above a crossing is joined in the same way
to the dart below the previous crossing at its position. -/
def closureEdge (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    Fin w.length × ZMod 4 :=
  if d.2 = 0 ∨ d.2 = 3 then
    (nextLetterAt w (dartPosition w d) d.1,
      dartAt w (nextLetterAt w (dartPosition w d) d.1) (dartPosition w d) false)
  else
    ((nextLetterAt w (dartPosition w d)).symm d.1,
      dartAt w ((nextLetterAt w (dartPosition w d)).symm d.1) (dartPosition w d) true)

/-- The rule for the arcs is the rule of the same name in the namespace `Braid.ClosureModel`,
for which the pairing of the ends and the planarity are proved: the two are stated alike. -/
theorem closureEdge_eq_model (w : List (Fin (n - 1) × Bool)) :
    closureEdge w = ClosureModel.closureEdge w :=
  rfl

/-- Following an arc of the closed braid diagram from its second end leads back to its first
end. -/
theorem closureEdge_closureEdge (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    closureEdge w (closureEdge w d) = d := by
  rw [closureEdge_eq_model]
  exact ClosureModel.closureEdge_closureEdge w d

/-- An arc of the closed braid diagram joins a dart below a crossing to a dart above a
crossing. -/
theorem closureEdge_below_iff (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    ((closureEdge w d).2 = 0 ∨ (closureEdge w d).2 = 3) ↔ ¬ (d.2 = 0 ∨ d.2 = 3) := by
  rw [closureEdge_eq_model]
  exact ClosureModel.closureEdge_below_iff w d

/-- The two ends of an arc of the closed braid diagram are different darts: one lies below a
crossing and the other above one. -/
theorem closureEdge_ne (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    closureEdge w d ≠ d := by
  rw [closureEdge_eq_model]
  exact ClosureModel.closureEdge_ne w d

/-- The arcs of the closure diagram of a braid word satisfy Euler's formula for the sphere: the
picture of the closed braid is drawn in the plane. -/
theorem faceCount_closureEdge (w : List (Fin (n - 1) × Bool)) :
    Diagram.faceCount (closureEdge w) (closureEdge_closureEdge w) =
      w.length + 2 * Diagram.pieceCount (closureEdge w) :=
  ClosureModel.faceCount_closureEdge w

/-- Of two consecutive darts at a crossing exactly one lies on the overcrossing strand, whatever
the sign `b` of the letter: the darts `1` and `3` form one strand and the darts `0` and `2` the
other. -/
theorem overBit_rot (b : Bool) (j : ZMod 4) :
    (decide (j + 1 = 1 ∨ j + 1 = 3) == b) = !(decide (j = 1 ∨ j = 3) == b) := by
  revert b j
  decide

/-- The diagram of the closure of a braid word `w` on `n` strands. The strands occupy the
positions `0, …, n - 1` from left to right and the word is read from top to bottom; the letter
`(i, b)` is a crossing of the strands at the positions `i` and `i + 1`, and the crossings are
numbered in the order of the word. The `n` ends at the bottom are joined to the `n` ends at the
top by parallel arcs. At each crossing the darts are `0` below on the right, `1` above on the
right, `2` above on the left and `3` below on the left. For a letter with `b = true`, a generator,
the strand from the upper right to the lower left is the overcrossing, and for `b = false`, the
inverse of a generator, the strand from the upper left to the lower right. A position at which
no letter crosses contributes a component without crossings.

See more: murakami-intro-volume-conjecture p.3
See more: cdm-vassiliev-book p.30
Convention: first letter on top, strands numbered from the left; darts 0, 1, 2, 3 are the ends below right, above right, above left, below left, hence counterclockwise; the diagram is unoriented, `closureOrientation` directs it down the braid and then a generator is a positive crossing. -/
def closureDiagram (w : List (Fin (n - 1) × Bool)) : Diagram.PD where
  numCrossings := w.length
  edge := closureEdge w
  edge_edge := closureEdge_closureEdge w
  edge_ne := closureEdge_ne w
  isOver d := decide (d.2 = 1 ∨ d.2 = 3) == (w.get d.1).2
  isOver_rot c i := overBit_rot (w.get c).2 i
  loops := (Finset.univ.filter fun p : Fin n =>
    ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
  planar := ⟨⟨closureEdge_closureEdge w, faceCount_closureEdge w⟩⟩

/-- The orientation of the closed braid diagram in which every strand runs down the braid,
through the letters in the order of the word: a strand leaves each crossing at the two darts
below it, and the components without crossings are given the direction recorded by `true`.
With the closing arcs drawn on the right of the braid, all strands then go counterclockwise
around the axis of the closed braid.

See more: birman-brendle-braids-survey p.12
See more: birman-brendle-braids-survey p.3
Convention: the braid is drawn vertically, oriented from top to bottom, strands numbered from the left (p.3); the closing arcs pass on its right, so every strand goes counterclockwise about the axis (p.12); components without crossings all get the direction `true`. -/
def closureOrientation (w : List (Fin (n - 1) × Bool)) : (closureDiagram w).Orientation where
  out d := decide (d.2 = 0 ∨ d.2 = 3)
  out_edge d := by
    have h := closureEdge_below_iff w d
    change decide ((closureEdge w d).2 = 0 ∨ (closureEdge w d).2 = 3) = !decide (d.2 = 0 ∨ d.2 = 3)
    by_cases hd : d.2 = 0 ∨ d.2 = 3
    · rw [decide_eq_true hd, decide_eq_false fun h' => h.1 h' hd]
      rfl
    · rw [decide_eq_false hd, decide_eq_true (h.2 hd)]
      rfl
  out_opp d := by
    have key : ∀ i : ZMod 4, decide (i + 2 = 0 ∨ i + 2 = 3) = !decide (i = 0 ∨ i = 3) := by decide
    exact key d.2
  loopDir _ := true

end Braid
