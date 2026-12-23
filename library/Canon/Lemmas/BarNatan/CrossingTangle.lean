/-
The tangle diagram of two strands that cross once.
-/
import Canon.BarNatan.TangleDiagram

/-!
# The crossing as a tangle diagram

* `BarNatan.TangleDiagram.crossing`: two strands that cross once.
-/

namespace BarNatan.TangleDiagram

/-- Two strands across a disk with four ends that cross once, the end `p` being joined to the
dart `p` of the crossing: the strand between the ends `1` and `3` passes over the strand between
the ends `0` and `2` iff `o`. -/
def crossing (o : Bool) : TangleDiagram 4 :=
  ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => o) 4 ![0, 1, 2, 3, 3, 0, 1, 2] 3

end BarNatan.TangleDiagram
