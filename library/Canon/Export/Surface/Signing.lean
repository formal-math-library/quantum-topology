import Mathlib.Algebra.Group.Even
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Relation

/-!
# Signings of a normal colouring

A diagram in normal position meets the side `k` of the triangle `f` in `c (side f k)` places,
which are numbered from `0` at the head of the side, the vertex `k + 1`, the sides of a triangle
running counterclockwise.  The arcs in a triangle are then determined: at the vertex `k + 1`
there are `cornerArcNumber side c f k` of them, the one numbered `j` joining the place `j` of the
side `k` to the place `T - 1 - j` of the side `k + 1`, which has `T` places.

A signing marks some places negative.  The quantum trace of the diagram is a sum over them.
A simple positive permutation moves one negative sign to the next place of its side, if that
place was positive.

## Main definitions

* `Export.IsColourSigning`: the places marked negative form a signing.
* `Export.IsPositiveOnBoundary`: none of them is on a boundary edge.
* `Export.IsDominatedColourSigning`: simple positive permutations on the sides turn them into
  places with no bad corner arc.
-/

open Finset

namespace Export

variable {F E : Type*}

/-- The number of arcs at the vertex `k + 1` of the face `f` of a diagram that meets the edges in
the numbers `c`: half of the numbers on the two sides there less that on the opposite side. -/
def cornerArcNumber (side : F → Fin 3 → E) (c : E → ℕ) (f : F) (k : Fin 3) : ℕ :=
  (c (side f k) + c (side f (k + 1)) - c (side f (k + 2))) / 2

/-- The numbers `c` on the edges are those of some system of corner arcs: in every face they have
an even sum and obey the triangle inequalities. -/
def IsCornerColouring (side : F → Fin 3 → E) (c : E → ℕ) : Prop :=
  ∀ f k, Even (c (side f k) + c (side f (k + 1)) + c (side f (k + 2))) ∧
    c (side f (k + 2)) ≤ c (side f k) + c (side f (k + 1))

/-- The places marked negative by `N` agree on the two sides of each edge, whose places are
numbered in opposite orders. -/
def IsEdgeCompatible (side : F → Fin 3 → E) (c : E → ℕ) (N : F → Fin 3 → ℕ → Prop) : Prop :=
  ∀ f k g l, side f k = side g l → (f, k) ≠ (g, l) →
    ∀ p < c (side f k), N f k p ↔ N g l (c (side f k) - 1 - p)

/-- No arc of a triangle is negative where it enters the side before a corner and positive where
it leaves on the side after it: if the place of the arc on the side `k + 1` is negative, so is its
place on the side `k`. -/
def HasNoBadCorner (side : F → Fin 3 → E) (c : E → ℕ) (N : F → Fin 3 → ℕ → Prop) : Prop :=
  ∀ f k, ∀ j < cornerArcNumber side c f k,
    N f (k + 1) (c (side f (k + 1)) - 1 - j) → N f k j

/-- The places marked negative by `N` form a **signing** of the normal colouring `c` of a
triangulation with the sides labelled by `side`, an admissible state: each crossing point of the
diagram with an edge has one sign, and no corner arc has the bad pair of signs, negative on the
side `k + 1` and positive on the side `k` at the vertex `k + 1`.  The signs on boundary edges are
free here (see `IsPositiveOnBoundary`).

See more: le-quantum-teichmuller-trace-map p.21
See more: le-triangular p.29
See more: bonahon-wong-quantum-traces p.14
Convention: `N f k p` says that the place `p` of the side `k` of `f`, counted from the head of the side, is negative; the values at `p ≥ c (side f k)` play no part; only colourings by corner arcs have signings. -/
def IsColourSigning (side : F → Fin 3 → E) (c : E → ℕ) (N : F → Fin 3 → ℕ → Prop) : Prop :=
  IsCornerColouring side c ∧ IsEdgeCompatible side c N ∧ HasNoBadCorner side c N

/-- The places marked negative by `N` are all on interior edges: the ends of the diagram on the
edges with a single side, the boundary edges, are positive.  These are the states over which the
quantum trace of a diagram with all ends positive is summed.

See more: le-triangular p.29
Convention: an edge that occurs twice among the sides, in one triangle or in two, is interior. -/
def IsPositiveOnBoundary (side : F → Fin 3 → E) (c : E → ℕ) (N : F → Fin 3 → ℕ → Prop) : Prop :=
  ∀ f k, (∀ g l, side g l = side f k → g = f ∧ l = k) → ∀ p < c (side f k), ¬ N f k p

/-- A simple positive permutation of the negative places `A` among the `n` places of a side,
with result `B`: the negative sign at `p` and the positive one at `p + 1` change places, so that
the negative sign gets lower in the height order.  This is the positive order of the source, which
rises along the side, in the direction of the boundary, towards its head. -/
def IsSimplePositiveMove (n : ℕ) (A B : Finset ℕ) : Prop :=
  ∃ p, p + 1 < n ∧ p ∈ A ∧ p + 1 ∉ A ∧ B = insert (p + 1) (A.erase p)

open Classical in
/-- The set of the places of the side `k` of `f` that `N` marks negative. -/
noncomputable def negativePlaces (side : F → Fin 3 → E) (c : E → ℕ) (N : F → Fin 3 → ℕ → Prop)
    (f : F) (k : Fin 3) : Finset ℕ :=
  (range (c (side f k))).filter (N f k)

/-- The places marked negative by `N` form a **dominated signing** of the normal colouring `c`: a
state that agrees across the edges and from which chains of simple positive permutations, made on
each side of each triangle by itself, lead to places `N'` with no bad corner arc.  Every signing
is one, by the empty chains.  Restricted to states that are positive on the boundary, these are
the states left in the state sum of a quantum trace after the heights of the ends on each side are
put in the order of the side.  None of the pages has this notion: it joins their simple positive
permutation, a single move, and their admissible states.

See more: le-triangular p.17
See more: le-triangular p.29
See more: le-quantum-teichmuller-trace-map p.21
Convention: chains of the single permutation of the first page, on interior edges too, that end in an admissible state: a composite that no page defines; a simple positive permutation moves a negative sign one place on, counted from the head of the side; the two sides of an interior edge are permuted independently, and `N` and `N'` are read below the number of places only. -/
def IsDominatedColourSigning (side : F → Fin 3 → E) (c : E → ℕ) (N : F → Fin 3 → ℕ → Prop) :
    Prop :=
  IsCornerColouring side c ∧ IsEdgeCompatible side c N ∧
    ∃ N' : F → Fin 3 → ℕ → Prop, HasNoBadCorner side c N' ∧ ∀ f k,
      Relation.ReflTransGen (IsSimplePositiveMove (c (side f k)))
        (negativePlaces side c N f k) (negativePlaces side c N' f k)

end Export
