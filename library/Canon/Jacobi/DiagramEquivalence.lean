import Canon.Jacobi.TangleSpace

/-!
# Equivalence of Jacobi diagrams on a skeleton

A Jacobi diagram on a skeleton is presented by naming its vertices, by listing the three
half-edges at each trivalent vertex in three slots and by listing the legs on each component of
the skeleton. Two presentations are equivalent when an isomorphism of the graphs carries the
skeleton to the skeleton, component by component and with its orientation, and keeps the cyclic
order of the half-edges at every trivalent vertex.

## Main definitions

* `Jacobi.TangleDiagram.EquivalentAt κ D E`: the diagrams `D` and `E` on the sites `S` of kinds `κ`
  are equivalent.
* `Jacobi.TangleDiagram.Equivalent circle D E`: the case of a skeleton of oriented
  circles and intervals.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The bijections `f` of the trivalent vertices and `g` of the legs, with the turn `r v` of the slots
`0, 1, 2` at each trivalent vertex `v`, carry the edges of `D` to the edges of `E`: the half-edge in
slot `i` of `v` goes to the one in slot `i + r v` of `f v`. -/
def MapsEdges (D E : TangleDiagram S) (f : D.V ≃ E.V) (g : D.L ≃ E.L) (r : D.V → Fin 3) : Prop :=
  ∀ x : HalfEdge D.V D.L,
    E.graph.pair (Sum.map (fun p : D.V × Fin 3 => (f p.1, p.2 + r p.1)) g x)
      = Sum.map (fun p : D.V × Fin 3 => (f p.1, p.2 + r p.1)) g (D.graph.pair x)

/-- Two Jacobi diagrams `D` and `E` on the same skeleton are **equivalent** when there is an
isomorphism of graphs from `D` to `E` that respects the skeleton and the cyclic orders: a
bijection `f` of the trivalent vertices and a bijection `g` of the legs, the vertices on the
skeleton, such that

* edges go to edges, the three half-edges at a trivalent vertex `v` going to the three half-edges
  at `f v` in the same cyclic order, that is, with the slots `0, 1, 2` turned by some `r v`;
* on every component of the skeleton the legs of `E` are the images of the legs of `D`, placed in
  the same way along the component with its orientation: in the same order on an interval and in
  the same cyclic order on a circle.

The kinds `κ` may also name free colours; the legs of each colour then go to the legs of that
colour, in any order. For diagrams on a skeleton see `Equivalent`. -/
def EquivalentAt (κ : S → SiteKind) (D E : TangleDiagram S) : Prop :=
  ∃ (f : D.V ≃ E.V) (g : D.L ≃ E.L) (r : D.V → Fin 3), MapsEdges D E f g r ∧
    ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)

/-- Equivalence of Jacobi diagrams `D` and `E` with one and the same skeleton `X`, whose components
are indexed by `S`, the component `s` being an oriented circle when `circle s` is true and an
oriented interval otherwise: an isomorphism of graphs that carries each component of `X` to
itself with its orientation and keeps the cyclic order of the half-edges at every trivalent
vertex off `X`.

See more: cdm-vassiliev-book p.155
Convention: `TangleDiagram S` presents a diagram on any skeleton with components `S`, circles or intervals, by the vertices on each component in the order of its orientation, a circle cut at some point; so carrying `X` to itself keeps this list on an interval and keeps it up to rotation on a circle; where interval ends sit on the boundary of the box does not enter. -/
def Equivalent (circle : S → Bool) (D E : TangleDiagram S) : Prop :=
  EquivalentAt (fun s => if circle s then SiteKind.circle else SiteKind.interval) D E

end TangleDiagram

end Jacobi
