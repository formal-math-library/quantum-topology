import Canon.Jacobi.OpenDiagram
import Mathlib.Data.List.Cycle

/-!
# Mixed tangle Jacobi diagrams

A mixed diagram lives on a skeleton of which some components are kept, while the others only
lend their names: the graph of the diagram has ends on the kept components, and further ends
that hang free and carry the name of one of the other components.

## Main definitions

* `Jacobi.MixedDiagram I C Y V L`: the mixed tangle Jacobi diagrams on a skeleton whose kept
  components are oriented intervals indexed by `I` and oriented circles indexed by `C`, with free
  univalent vertices labelled by `Y`.
-/

namespace Jacobi

/-- A mixed tangle Jacobi diagram, for a skeleton whose kept components are oriented intervals
`i : I` and oriented circles `c : C`, and for labels `y : Y`: a finite graph with vertices of
valence one and three that contains the skeleton, with a cyclic order of the edges at each
vertex off the skeleton and a label on each univalent vertex off the skeleton, in which every
connected component contains a component of the skeleton or a univalent vertex. It is recorded
by its part off the skeleton, the open Jacobi diagram (`Jacobi.OpenDiagram`) with trivalent
vertices `V` that is left when the skeleton is taken away. The univalent vertices `l : L` of
this part are its ends: `place l` is the component of the skeleton on which `l` lies, a
trivalent vertex of the whole graph, or else the label of `l`, a univalent vertex off the
skeleton. The vertices on an interval are given in their order along its orientation, a list,
and those on a circle in their cyclic order, a list up to rotation. A component of the part
off the skeleton has an end, so it meets the skeleton or has a labelled univalent vertex.

See more: cdm-vassiliev-book p.156
See more: cdm-vassiliev-book p.156
Convention: the kept components are indexed by any types, `I` for the intervals and `C` for the circles, the labels by `Y`; the two boundary points of an interval, its own univalent vertices, are not recorded; several vertices may carry one label, and a label or a component may stay unused. -/
structure MixedDiagram (I C Y V L : Type*) extends OpenDiagram V L where
  /-- The component of the skeleton on which an end lies, or the label that it carries. -/
  place : L → (I ⊕ C) ⊕ Y
  /-- The vertices on each interval of the skeleton, in their order along it. -/
  alongInterval : I → List L
  /-- The vertices on each circle of the skeleton, in their cyclic order along it. -/
  alongCircle : C → Cycle L
  /-- A vertex on an interval is listed once. -/
  nodup_alongInterval : ∀ i, (alongInterval i).Nodup
  /-- A vertex on a circle is met once on the way round. -/
  nodup_alongCircle : ∀ c, (alongCircle c).Nodup
  /-- The vertices listed for an interval are the ends that lie on it. -/
  mem_alongInterval_iff : ∀ i l, l ∈ alongInterval i ↔ place l = Sum.inl (Sum.inl i)
  /-- The vertices met on a circle are the ends that lie on it. -/
  mem_alongCircle_iff : ∀ c l, l ∈ alongCircle c ↔ place l = Sum.inl (Sum.inr c)

end Jacobi
