/-
Adjacent constituents of claspers, after Habiro, Claspers and finite type invariants of links,
§2.2.
-/
import Canon.Clasper.Boxed

/-!
# Adjacent constituents

The constituents of a clasper are joined by its edges.  An edge connects two constituents when
it is incident to both, and two constituents joined in this way are adjacent.

## Main definitions

* `Clasper.BoxedClasper.constituent G c`: the constituent number `c` of the clasper `G`, as a
  set; the constituents are numbered by the leaves, the disk-leaves, and the nodes and boxes.
* `Clasper.BoxedClasper.ConnectedBy G e P Q`: the edge `e` is incident to `P` and to `Q`.
* `Clasper.BoxedClasper.Adjacent G P Q`: some edge connects `P` and `Q`.
-/

open scoped Manifold

namespace Clasper

namespace BoxedClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The constituents of a clasper, as sets: its leaves, its disk-leaves, and its nodes and
boxes, which are numbered together, in this order. -/
def constituent (G : BoxedClasper o γ) :
    Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Set M :=
  Sum.elim G.leaf (Sum.elim G.diskLeaf G.node)

/-- The edge number `e` of the clasper `G` connects the constituents `P` and `Q`: it is incident
to `P` and to `Q`, that is, the band meets both. An edge is incident to a constituent when the
two sets meet, so an edge connects each of the constituents at its ends with itself. -/
def ConnectedBy (G : BoxedClasper o γ) (e : Fin G.numEdges)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) : Prop :=
  (G.edge e ∩ G.constituent P).Nonempty ∧ (G.edge e ∩ G.constituent Q).Nonempty

/-- The constituents `P` and `Q` of the clasper `G` are adjacent: some edge of `G` is incident
to `P` and to `Q`.

See more: habiro-claspers p.11
See more: habiro-claspers p.11
Convention: the constituents and the edges of a clasper are numbered; the two constituents need not be different, and every constituent is adjacent to itself, since it has an incident edge. -/
def Adjacent (G : BoxedClasper o γ)
    (P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) : Prop :=
  ∃ e, G.ConnectedBy e P Q

end BoxedClasper

end Clasper
