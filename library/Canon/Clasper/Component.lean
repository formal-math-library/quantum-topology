/-
Components of claspers, after Habiro, Claspers and finite type invariants of links, §2.2.
-/
import Canon.Clasper.Adjacent

/-!
# Components of a clasper

A clasper need not be connected.  A component of a clasper is a connected component of its
underlying surface, together with the constituents and the edges of the clasper that lie in
it.

## Main definitions

* `Clasper.BoxedClasper.Component G`: the components of the clasper `G`. A component `K` has
  an underlying surface `K.carrier`, constituents `K.constituents` and edges `K.edges`.
-/

open scoped Manifold

namespace Clasper

namespace BoxedClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A component of the clasper `G`: a connected component of the surface underlying `G`,
equipped with the decomposition inherited from `G`. Its constituents and its edges are those
of `G` that lie in it.

See more: habiro-claspers p.11
See more: habiro-claspers p.11
Convention: the constituents and the edges of a component are given by their numbers in the clasper, the constituents being numbered by the leaves, the disk-leaves, and the nodes and boxes; the clasper without constituents has no component. -/
structure Component (G : BoxedClasper o γ) where
  /-- The underlying surface of the component. -/
  carrier : Set M
  /-- The constituents of the component. -/
  constituents : Set (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes)
  /-- The edges of the component. -/
  edges : Set (Fin G.numEdges)
  /-- The surface is the connected component of one of its points in the surface of the
  clasper. -/
  exists_eq_connectedComponentIn : ∃ x ∈ G.carrier, carrier = connectedComponentIn G.carrier x
  /-- The constituents of the component are the constituents of the clasper that lie in it. -/
  mem_constituents : ∀ c, c ∈ constituents ↔ G.constituent c ⊆ carrier
  /-- The edges of the component are the edges of the clasper that lie in it. -/
  mem_edges : ∀ e, e ∈ edges ↔ G.edge e ⊆ carrier

end BoxedClasper

end Clasper
