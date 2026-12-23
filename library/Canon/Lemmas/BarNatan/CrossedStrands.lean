/-
Two strands that cross once.
-/
import Canon.BarNatan.TangleDiagram

/-!
# Two strands that cross once

The tangle diagram of two strands with one crossing, and the strands that pass over at the first
crossing that they meet.
-/

namespace BarNatan

namespace TangleDiagram

variable {k : ℕ}

/-- The strand that starts at the end `q` of a tangle diagram meets a crossing before any other
end, and passes over there. -/
def IsOverAt (T : TangleDiagram k) (q : Fin k) : Prop :=
  ∃ (c : Fin T.numCrossings) (p : Fin 4), T.arcs.pair (Sum.inl q) = Sum.inr ⟨c, p⟩ ∧
    T.oddOver c = decide (p = 1 ∨ p = 3)

/-- Two strands across a disk with four ends that cross once, the end `p` being joined to the
dart `p` of the crossing: the strand between the ends `1` and `3` passes over the strand between
the ends `0` and `2` iff `o`. -/
def crossing (o : Bool) : TangleDiagram 4 :=
  ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => o) 4 ![0, 1, 2, 3, 3, 0, 1, 2] 3

end TangleDiagram

end BarNatan
