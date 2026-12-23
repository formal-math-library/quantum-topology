import Canon.Braid.ClosureDiagram

/-!
# The arcs of a closed braid diagram

The arcs of the diagram `Braid.closureDiagram w` are described without lists: the dart below the
crossing of a letter, at a strand position `p`, is joined to the dart above the crossing of the
cyclically next letter of the word that crosses at `p`.

The statements are proved in `Canon/Braid/ClosureArcs.lean`,
`Canon/Lemmas/Braid/ClosureDiagram/Edge.lean` and `Canon/Lemmas/Braid/ClosureDiagram/Planar.lean`
for the rule of the arcs stated in the namespace `Braid.ClosureModel`. The rule of the definitions
file is stated alike, letter for letter (`Braid.closureEdge_eq_model`), and each statement here is
the statement for the model.

## Main results

* `Braid.closureEdge_below`, `Braid.closureEdge_above`: the two ends of the arc between a letter
  and its cyclic successor at a strand position.
* `Braid.exists_below_or_above`: every dart is the lower end or the upper end of such an arc.
* `Braid.exists_facePotential_closureEdge`: every integer flow on the arcs has a face potential.
-/

namespace Braid

variable {n : ℕ}

/-- The letters listed at a strand position are the letters that cross there. -/
theorem mem_lettersAt (w : List (Fin (n - 1) × Bool)) (p : ℕ) (j : Fin w.length) :
    j ∈ lettersAt w p ↔ p = (w.get j).1.val ∨ p = (w.get j).1.val + 1 :=
  ClosureModel.mem_lettersAt w p j

/-- The letter of a dart crosses at the strand position of the dart. -/
theorem mem_lettersAt_dartPosition (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    d.1 ∈ lettersAt w (dartPosition w d) :=
  ClosureModel.mem_lettersAt_dartPosition w d

/-- The dart of a letter at a strand position where the letter crosses lies at that position. -/
theorem dartPosition_dartAt (w : List (Fin (n - 1) × Bool)) {j : Fin w.length} {p : ℕ}
    (h : j ∈ lettersAt w p) (below : Bool) : dartPosition w (j, dartAt w j p below) = p :=
  ClosureModel.dartPosition_dartAt w h below

/-- A dart is the dart of its letter at its own strand position, below the crossing exactly when
it is the dart `0` or `3`. -/
theorem dartAt_dartPosition (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    dartAt w d.1 (dartPosition w d) (decide (d.2 = 0 ∨ d.2 = 3)) = d.2 :=
  ClosureModel.dartAt_dartPosition w d

/-- The darts below a crossing are the darts `0` and `3`. -/
theorem dartAt_below_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (p : ℕ)
    (below : Bool) : (dartAt w j p below = 0 ∨ dartAt w j p below = 3) ↔ below = true :=
  ClosureModel.dartAt_below_iff w j p below

/-- The next letter crossing at a strand position is the cyclic successor among the letters that
cross there. -/
theorem isCyclicNext_nextLetterAt (w : List (Fin (n - 1) × Bool)) {p : ℕ} {j : Fin w.length}
    (hj : Touches w p j) : IsCyclicNext (Touches w p) j (nextLetterAt w p j) :=
  ClosureModel.isCyclicNext_nextLetterAt w hj

/-- The arc that leaves the crossing of a letter downwards at the strand position `p` ends above
the crossing of the cyclically next letter that crosses at `p`. -/
theorem closureEdge_below {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (h : IsCyclicNext (Touches w p) j k) :
    closureEdge w (j, dartAt w j p true) = (k, dartAt w k p false) :=
  ClosureModel.closureEdge_below hj h

/-- The arc that leaves the crossing of a letter upwards at the strand position `p` ends below
the crossing of the letter of which it is the cyclic successor at `p`. -/
theorem closureEdge_above {w : List (Fin (n - 1) × Bool)} {p : ℕ} {j k : Fin w.length}
    (hj : Touches w p j) (h : IsCyclicNext (Touches w p) j k) :
    closureEdge w (k, dartAt w k p false) = (j, dartAt w j p true) :=
  ClosureModel.closureEdge_above hj h

/-- Every dart of a closed braid diagram is the lower end or the upper end of the arc between a
letter and its cyclic successor at some strand position. -/
theorem exists_below_or_above (w : List (Fin (n - 1) × Bool)) (d : Fin w.length × ZMod 4) :
    ∃ (p : ℕ) (j k : Fin w.length), Touches w p j ∧ IsCyclicNext (Touches w p) j k ∧
      (d = (j, dartAt w j p true) ∨ d = (k, dartAt w k p false)) :=
  ClosureModel.exists_below_or_above w d

/-- Every integer flow on the arcs of the closure diagram of a braid word has a face potential:
a function on the darts that is constant around every face and whose difference along every arc
is the flow. -/
theorem exists_facePotential_closureEdge (w : List (Fin (n - 1) × Bool))
    (z : Fin w.length × ZMod 4 → ℤ) (hz : ∀ d, z (closureEdge w d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin w.length × ZMod 4 → ℚ,
      (∀ d, g ((closureEdge w d).1, (closureEdge w d).2 + 1) = g d) ∧
        ∀ d, (z d : ℚ) = g d - g (closureEdge w d) :=
  ClosureModel.exists_facePotential_closureEdge w z hz hc

end Braid
