import Canon.Jacobi.TangleDiagram

/-!
# Open Jacobi diagrams

An open Jacobi diagram is a finite vertex-oriented uni-trivalent graph without skeleton in which
every connected component has a univalent vertex.
-/

namespace Jacobi

/-- An open Jacobi diagram with internal vertices `V` and legs `L`: a finite uni-trivalent graph
with a cyclic order of the three half-edges at each trivalent vertex (`Jacobi.Diagram`), in
which every connected component has a univalent vertex. The trivalent vertices are the internal
vertices, named by `V`; the univalent vertices are the legs, named by `L`. The graph may be
empty or disconnected, an edge may be a loop at one internal vertex, and several edges may join
the same two vertices.

See more: bar-natan-le-thurston-wheels p.7
See more: cdm-vassiliev-book p.141
See more: bar-natan-le-thurston-wheels p.7 ; cdm-vassiliev-book p.141
Convention: the cyclic order at the internal vertex `v` is that of its half-edges `(v, 0)`, `(v, 1)`, `(v, 2)`; when a diagram is drawn in the plane this is the clockwise order, unless the drawing says otherwise. A leg is a univalent vertex of its own component, so the condition on components is asked of the internal vertices only. -/
structure OpenDiagram (V L : Type*) extends Diagram V L where
  /-- Every internal vertex is joined to some leg by a chain of edges. -/
  linked_leg : ∀ v : V, ∃ l : L, toDiagram.Linked (Sum.inl v) (Sum.inr l)

end Jacobi
