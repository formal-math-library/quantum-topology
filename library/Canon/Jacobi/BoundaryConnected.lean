import Canon.Jacobi.TangleSpace

/-!
# Boundary-connected Jacobi diagrams

A Jacobi diagram on a skeleton, with further legs of free colours, is boundary-connected when
none of its connected components is disjoint from the skeleton. The classes of these diagrams
span the boundary-connected part of the space of diagrams.

## Main definitions

* `Jacobi.TangleDiagram.IsBoundaryConnected κ D`: every component of `D` has a leg on an
  interval or a circle of the skeleton.
* `Jacobi.TangleSpace.boundaryConnected k κ`: the span of the classes of these diagrams.
-/

noncomputable section

namespace Jacobi

/-- A Jacobi diagram is boundary-connected when each of its connected components meets the
skeleton: every trivalent vertex and every leg is joined by a chain of edges to a leg that lies
on a component of the skeleton, an interval or a circle. -/
def TangleDiagram.IsBoundaryConnected {S : Type} (κ : S → SiteKind) (D : TangleDiagram S) :
    Prop :=
  ∀ a : D.V ⊕ D.L, ∃ (s : S) (l : D.L),
    (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) ∧ l ∈ D.legs s ∧
      D.graph.Linked a (Sum.inr l)

/-- The boundary-connected part `A_bc(X ∪ Y)` of the space `A(X ∪ Y)` of Jacobi diagrams on a
skeleton `X` with free legs of the colours `Y`: the subspace spanned by the classes of the
boundary-connected diagrams, those with no connected component disjoint from `X`. The
components of `X` are the sites of the kinds interval and circle; a component of a diagram
whose legs all have free colours does not meet `X`.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.8
Convention: the part is taken in the space of finite combinations of diagrams, before completion by degree; a free colour with link relations counts as a free colour, not as part of the skeleton. -/
def TangleSpace.boundaryConnected (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) :
    Submodule k (TangleSpace k κ) :=
  Submodule.span k
    {x | ∃ D : TangleDiagram S, D.IsBoundaryConnected κ ∧ TangleSpace.of k κ D = x}

end Jacobi

end
