/-
The disk-leaves and the nodes of a graph clasper are connected, so each lies in one component of
the surface.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.IncidenceGraph

/-!
# Disk-leaves and nodes lie in one component

A disk-leaf and a node of a graph clasper are images of the standard disc, which is convex,
under a star chart, which is continuous on its domain.  So they are connected, and each lies in
the connected component of the surface through any of its points.

## Main results

* `Clasper.GraphClasper.isPreconnected_diskLeaf`, `Clasper.GraphClasper.isPreconnected_node`
* `Clasper.GraphClasper.diskLeaf_subset_connectedComponentIn`,
  `Clasper.GraphClasper.node_subset_connectedComponentIn`
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- A disk-leaf of a graph clasper is connected: it is the image of the standard disc under a
star chart. -/
theorem isPreconnected_diskLeaf (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) :
    IsPreconnected (G.diskLeaf d) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.2.1 d]
  exact convex_stdDisc.isPreconnected.image _
    ((h.1 (Sum.inr (Sum.inl d))).continuousOn.mono
      (stdPiece_subset_chartDomain (Sum.inr (Sum.inl d))))

/-- A node of a graph clasper is connected: it is the image of the standard disc under a star
chart. -/
theorem isPreconnected_node (G : GraphClasper o γ) (v : Fin G.numNodes) :
    IsPreconnected (G.node v) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.2.2.1 v]
  exact convex_stdDisc.isPreconnected.image _
    ((h.1 (Sum.inr (Sum.inr v))).continuousOn.mono
      (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v))))

/-- A disk-leaf of a graph clasper lies in the component of the surface through each of its
points. -/
theorem diskLeaf_subset_connectedComponentIn (G : GraphClasper o γ) (d : Fin G.numDiskLeaves)
    {x : M} (hx : x ∈ G.diskLeaf d) : G.diskLeaf d ⊆ connectedComponentIn G.carrier x :=
  (G.isPreconnected_diskLeaf d).subset_connectedComponentIn hx (G.diskLeaf_subset_carrier d)

/-- A node of a graph clasper lies in the component of the surface through each of its
points. -/
theorem node_subset_connectedComponentIn (G : GraphClasper o γ) (v : Fin G.numNodes)
    {x : M} (hx : x ∈ G.node v) : G.node v ⊆ connectedComponentIn G.carrier x :=
  (G.isPreconnected_node v).subset_connectedComponentIn hx (G.node_subset_carrier v)

end GraphClasper

end Clasper
