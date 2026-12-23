/-
Strings between the boundary circles of a disc with holes.
-/
import Canon.Lemmas.Jordan.Subdivision

/-!
# Strings between the boundary circles of a disc with holes

A disc with holes is given by the parametrizations of its boundary circles, the outer one, the rim,
with index `none`.  The strings are disjoint arcs that join points of the circles and otherwise run
off the circles.

## Main definitions

* `Jordan.IsStrings`: disjoint arcs between the boundary circles of a disc with holes.
* `Jordan.stringSurface`: the disc without the open holes and the strings.
-/

open Set Function

namespace Jordan

/-- The `g c` are parametrizations of the boundary circles of a disc with holes, and the `A e`
disjoint arcs, the strings, from the places `a e` to the places `b e` of the circles, which
otherwise run off the circles. -/
structure IsStrings {κ ε : Type*} (g : Option κ → Circle → ℂ) (A : ε → Set ℂ)
    (a b : ε → Option κ × Circle) : Prop where
  continuous : ∀ c, Continuous (g c)
  injective : ∀ c, Injective (g c)
  cell_subset : ∀ i, cell (range (g (some i))) ⊆ inside (range (g none))
  disjoint_cell : Pairwise fun i j =>
    Disjoint (cell (range (g (some i)))) (cell (range (g (some j))))
  isArc : ∀ e, IsArc (A e) (g (a e).1 (a e).2) (g (b e).1 (b e).2)
  inner : ∀ e, A e \ {g (a e).1 (a e).2, g (b e).1 (b e).2} ⊆
    inside (range (g none)) \ ⋃ i, cell (range (g (some i)))
  disjoint : Pairwise fun e f => Disjoint (A e) (A f)

/-- The disc without the open holes and the strings. -/
def stringSurface {κ ε : Type*} (g : Option κ → Circle → ℂ) (A : ε → Set ℂ) : Set ℂ :=
  cell (range (g none)) \ ((⋃ i, inside (range (g (some i)))) ∪ ⋃ e, A e)

end Jordan
