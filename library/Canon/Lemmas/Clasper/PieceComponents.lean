/-
The leaves and the edges of a graph clasper are connected, so each lies in one component of the
surface.
-/
import Canon.Lemmas.Clasper.Pieces
import Canon.Lemmas.Clasper.FlatY

/-!
# Leaves and edges lie in one component

A leaf of a graph clasper is the image of the standard annulus and an edge is the image of a
rotated standard band under a star chart, which is continuous on its domain.  So leaves and
edges are connected, and each lies in the connected component of the surface through any of its
points.  The same holds for disk-leaves and nodes, see `Canon.Lemmas.Clasper.Pieces`.

## Main results

* `Clasper.GraphClasper.isPreconnected_leaf`, `Clasper.GraphClasper.isPreconnected_edge`
* `Clasper.GraphClasper.edge_subset_carrier`, `Clasper.GraphClasper.edge_nonempty`
* `Clasper.GraphClasper.leaf_subset_connectedComponentIn`,
  `Clasper.GraphClasper.edge_subset_connectedComponentIn`
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- A leaf of a graph clasper is connected: it is the image of the standard annulus under a star
chart. -/
theorem isPreconnected_leaf (G : GraphClasper o γ) (l : Fin G.numLeaves) :
    IsPreconnected (G.leaf l) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [h.2.2.1 l]
  exact isPreconnected_stdAnnulus.image _
    ((h.1 (Sum.inl l)).continuousOn.mono (stdPiece_subset_chartDomain (Sum.inl l)))

/-- The edges of a graph clasper lie on its underlying surface. -/
theorem edge_subset_carrier (G : GraphClasper o γ) (e : Fin G.numEdges) :
    G.edge e ⊆ G.carrier := fun _ hx =>
  Or.inr (mem_iUnion.2 ⟨e, hx⟩)

/-- Each edge of a graph clasper is the image of the standard band at a slot under the chart of
a constituent. -/
theorem exists_edge_eq (G : GraphClasper o γ) (e : Fin G.numEdges) :
    ∃ (k : Fin 3) (f : ℝ × ℂ → M), ContinuousOn f (slotRot k '' stdBand) ∧
      G.edge e = f '' (slotRot k '' stdBand) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  have key := h.2.2.2.2.2.1 (ends.symm (e, false))
  rw [hx] at key
  exact ⟨_, _, (h.1 _).continuousOn.mono (slotRot_image_stdBand_subset_chartDomain _), key⟩

/-- An edge of a graph clasper is connected: it is the image of a standard band under a star
chart. -/
theorem isPreconnected_edge (G : GraphClasper o γ) (e : Fin G.numEdges) :
    IsPreconnected (G.edge e) := by
  obtain ⟨k, f, hf, he⟩ := G.exists_edge_eq e
  rw [he]
  exact (convex_stdBand.isPreconnected.image _
    (contDiff_slotRot k).continuous.continuousOn).image _ hf

/-- The edges of a graph clasper are not empty. -/
theorem edge_nonempty (G : GraphClasper o γ) (e : Fin G.numEdges) : (G.edge e).Nonempty := by
  obtain ⟨k, f, -, he⟩ := G.exists_edge_eq e
  rw [he]
  exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ two_mem_stdBand)⟩

/-- A leaf of a graph clasper lies in the component of the surface through each of its
points. -/
theorem leaf_subset_connectedComponentIn (G : GraphClasper o γ) (l : Fin G.numLeaves)
    {x : M} (hx : x ∈ G.leaf l) : G.leaf l ⊆ connectedComponentIn G.carrier x :=
  (G.isPreconnected_leaf l).subset_connectedComponentIn hx (G.leaf_subset_carrier l)

/-- An edge of a graph clasper lies in the component of the surface through each of its
points. -/
theorem edge_subset_connectedComponentIn (G : GraphClasper o γ) (e : Fin G.numEdges)
    {x : M} (hx : x ∈ G.edge e) : G.edge e ⊆ connectedComponentIn G.carrier x :=
  (G.isPreconnected_edge e).subset_connectedComponentIn hx (G.edge_subset_carrier e)

end GraphClasper

end Clasper
