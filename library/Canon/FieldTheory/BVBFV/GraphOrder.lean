/-
The order of half-edges in Feynman graphs and the signs of changing it.
-/
import Canon.FieldTheory.BVBFV.FeynmanGraph

/-!
# The order of the fields in a Feynman graph

The form of a Feynman graph is a product of fields of various degrees.  The action gives them in the
order of the vertices, the Feynman rules in the order of the edges and leaves.  The two products
differ by a Koszul sign.

## Main definitions

* `BVBFV.reorderingSign`: the Koszul sign of putting the factors of a product in another order.
* `BVBFV.FeynmanGraph.edges`, `BVBFV.FeynmanGraph.leaves`: the edges and the leaves, in order.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The Koszul sign `s` with `x₁ ⋯ xₙ = s · y₁ ⋯ yₙ` for the factors `l = [x₁, …, xₙ]` of a graded
commutative product and the same factors `l' = [y₁, …, yₙ]` in another order. -/
def reorderingSign {α : Type} (degree : α → ℤ) (l l' : List α) : ℤˣ :=
  open Classical in sortingSign (l.map fun x => (degree x, l'.idxOf x))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ} {V : BFLikeTheory n M s} {k m : ℕ}
  {J : Fin m → Bool × List ι}

namespace FeynmanGraph

/-- The half-edges at a vertex, in order. -/
def halfEdgesAt (V : BFLikeTheory n M s) (τ : Fin k → V.Monomial) (J : Fin m → Bool × List ι) :
    Fin k ⊕ Fin m → List (HalfEdge V τ J)
  | Sum.inl v => (List.finRange _).map fun p => Sum.inl ⟨v, p⟩
  | Sum.inr b => (List.finRange _).map fun p => Sum.inr ⟨b, p⟩

variable (Γ : FeynmanGraph V k J)

/-- The half-edges, in order: those at the bulk vertices, then those at the boundary vertices. -/
def halfEdges : List (HalfEdge V Γ.monomial J) :=
  ((List.finRange k).map Sum.inl ++ (List.finRange m).map Sum.inr).flatMap
    (halfEdgesAt V Γ.monomial J)

/-- The edges, each with its half `A^i` and its half `B_i`, in the order of the former. -/
def edges : List (HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J) :=
  Γ.halfEdges.filterMap fun h => if h.field.isLeft then (Γ.partner h).map fun h' => (h, h')
    else none

/-- The leaves, in order. -/
def leaves : List (HalfEdge V Γ.monomial J) :=
  Γ.halfEdges.filter fun h => (Γ.partner h).isNone

end FeynmanGraph

end BVBFV
