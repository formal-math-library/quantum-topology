/-
Violated double Stendhal diagrams, after Webster, Knot invariants and higher representation
theory, §4.5.
-/
import Canon.KLR.DoubleStendhalTriple

/-!
# Lists of ends whose leftmost end is black

In a double Stendhal diagram black strands may point in both directions, turn back and form
loops.

## Main definitions

* `KLR.DoubleStendhalDiagram.StartsBlack s`: the leftmost end in the list `s` is black.
-/

universe u v w

namespace KLR.DoubleStendhalDiagram

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

/-- The leftmost of the ends `s` belongs to a black strand, of either direction: there is a
black strand on the left of all red strands. Without red strands this says that `s` is not
empty. -/
def StartsBlack (s : List (Letter D)) : Prop :=
  ∃ (i : I) (up : Bool) (r : List (Letter D)), s = black D i up :: r

end KLR.DoubleStendhalDiagram
