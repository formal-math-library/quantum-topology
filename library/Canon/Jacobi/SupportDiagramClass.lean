/-
Chord diagrams with support a 1-manifold, as classes of presentations.
-/
import Canon.Jacobi.SupportDiagram

/-!
# Chord diagrams with support a 1-manifold

Le, Murakami and Ohtsuki call a chord diagram with support a compact oriented 1-manifold `X` the
manifold `X` together with a vertex-oriented uni-trivalent graph whose univalent vertices lie on
`X`. Such a diagram is written down as a presentation `Jacobi.ListedDiagram X`, with choices
that are not part of the diagram: names for the vertices of the graph, a numbering of the three
half-edges at each trivalent vertex, and a starting point on each circle of `X`. This file
defines the diagrams themselves: the classes of presentations that differ by these choices
alone.

## Main definitions

* `Jacobi.ListedDiagram.Same closed D E`: the presentations `D` and `E` are presentations of the
  same chord diagram.
* `Jacobi.SupportDiagram closed`: the chord diagrams with support the 1-manifold whose components
  are circles or intervals as `closed` tells.
* `Jacobi.SupportDiagram.mk closed D`: the chord diagram with the presentation `D`.
-/

namespace Jacobi

variable {X : Type}

namespace ListedDiagram

/-- Two presentations `D` and `E` of chord diagrams with the same support are presentations of
the **same diagram** when there are bijections `f` of the trivalent and `g` of the univalent
vertices such that

* edges go to edges, the half-edge in slot `i` of a trivalent vertex `v` going to the half-edge
  in slot `i + r v` of `f v` for some turn `r v` of the three slots, so that the cyclic order at
  `v` goes to the cyclic order at `f v`;
* the univalent vertices of `E` on each component of the support are the images of those of `D`
  on the same component, met in the same order along an interval (`closed x = false`) and in
  the same cyclic order along a circle (`closed x = true`). -/
def Same (closed : X → Bool) (D E : ListedDiagram X) : Prop :=
  ∃ (f : D.V ≃ E.V) (r : D.V → Fin 3) (g : D.L ≃ E.L),
    (∀ a : HalfEdge D.V D.L,
      E.graph.pair (Sum.map (fun p : D.V × Fin 3 => (f p.1, p.2 + r p.1)) g a)
        = Sum.map (fun p : D.V × Fin 3 => (f p.1, p.2 + r p.1)) g (D.graph.pair a)) ∧
    ∀ x, if closed x then (E.legs x).IsRotated ((D.legs x).map g)
      else E.legs x = (D.legs x).map g

end ListedDiagram

/-- The **chord diagrams with support `X`**, or Jacobi diagrams on `X`, of Le, Murakami and
Ohtsuki, on the compact oriented 1-manifold with components labelled by `X`, where the component
`x` is a circle when `closed x` is true and an interval otherwise.

A diagram is the 1-manifold with a finite uni-trivalent graph, loops and multiple edges allowed,
with a cyclic order of the half-edges at each trivalent vertex and its univalent vertices at
different points of the 1-manifold. Components of the graph without univalent vertices are
allowed; a graph given by vertices and half-edges has no component that is a circle without
vertices. Two such objects are one diagram when a homeomorphism carries the first to the second,
keeping each component of the 1-manifold, its orientation and the cyclic order at each trivalent
vertex.

Here a diagram is the class of its presentations `Jacobi.ListedDiagram X`, which name the
vertices, number the half-edges at each trivalent vertex in their cyclic order and list the
univalent vertices on each component along its orientation, from a starting point on a circle;
`Jacobi.ListedDiagram.Same` relates the presentations of one diagram.

See more: le-murakami-ohtsuki p.4
See more: ohtsuki-problems-invariants p.26
See more: le-murakami-ohtsuki p.4
Convention: a diagram is a class of presentations with named vertices; a homeomorphism keeping the components and orientation of the 1-manifold is seen through the order of the attaching points on intervals and their cyclic order on circles; any set of components. -/
def SupportDiagram (closed : X → Bool) : Type 1 :=
  Quot (ListedDiagram.Same closed)

namespace SupportDiagram

/-- The chord diagram with the presentation `D`. -/
def mk (closed : X → Bool) (D : ListedDiagram X) : SupportDiagram closed :=
  Quot.mk _ D

end SupportDiagram

end Jacobi
