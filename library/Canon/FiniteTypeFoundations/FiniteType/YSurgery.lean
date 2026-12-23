/-
Surgery along graph claspers inside cobordisms and the equivalence relations it generates.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Clasper.YSurgery
import Canon.Manifold.OrientedManifold
import Canon.Manifold3.FiniteType

/-!
# Surgery along graph claspers in cobordisms

A cobordism is a topological manifold, and a graph clasper lives in a smooth one.  So a clasper
in a cobordism `M` is a graph clasper of an interior piece of `M`: a smooth oriented 3-manifold
embedded as an open subset of the interior, compatibly with the orientations.  Surgery along it
reglues `M` along the solid tori of its framed link and keeps the parametrisation of the
boundary.

## Main definitions

* `FiniteTypeFoundations.Cobordism.InteriorPiece M`: the interior pieces of `M`.
* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong M P κ N`: `N` is a result of surgery on `M`
  along the framed link given by the solid tori `κ` of the piece `P`.
* `FiniteTypeFoundations.Cobordism.IsYkSurgery k M N`, `IsYGraphSurgery M N`.
* `FiniteTypeFoundations.YkEquivalent k`: `Y_k`-equivalence of classes of cobordisms.
* `FiniteTypeFoundations.yGraphClass M₀`: the Lagrangian cobordisms Y-equivalent to
  `M₀`.
-/

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The map `j` from the smooth oriented 3-manifold `(W, oW)` to the oriented topological
3-manifold `(M, o)` is an **oriented piece**: an open embedding into the interior which, in the
charts of `W`, carries positively oriented small simplices to the orientation classes of `M`. -/
def IsOrientedPiece {W : Type} [TopologicalSpace W] [ChartedSpace Space W]
    [IsManifold (𝓡 3) ∞ W] (oW : Manifold.Orientation (𝓡 3) W) {M : Type} [TopologicalSpace M]
    (o : TopManifold.Orientation 3 M) (j : W → M) : Prop :=
  IsOpenEmbedding j ∧ ∀ w : W,
    ∃ (hg : ContinuousOn (j ∘ (extChartAt (𝓡 3) w).symm) (extChartAt (𝓡 3) w).target)
      (h : j w ∈ TopManifold.manifoldInterior 3 M),
      HasSimplexClass hg (j w)
        (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) (oW.toFun w))
        ((homologyAlong.map ℤ (Subtype.val : TopManifold.manifoldInterior 3 M → M)
          continuous_subtype_val Subtype.val_injective ⟨j w, h⟩ 3).hom (o.toFun ⟨j w, h⟩).val)

namespace Cobordism

variable {g f : ℕ}

/-- An **interior piece** of the cobordism `M`, the place of the graph claspers in the interior of
`M`: a smooth oriented 3-manifold without boundary with an open embedding into the interior of
`M` which preserves the orientations.

See more: chm-functorial-lmo-invariant p.39
Convention: cobordisms are topological and claspers smooth, so the smooth structure is carried by the piece; any smooth structure on the piece is allowed. -/
structure InteriorPiece (M : Cobordism g f) : Type 1 where
  /-- The smooth oriented manifold. -/
  space : Manifold.OrientedManifold.{0} (𝓡 3)
  /-- Its embedding in the cobordism. -/
  map : space.carrier → M.carrier
  /-- The embedding is an oriented piece: open, in the interior, preserving the orientations. -/
  isOrientedPiece : IsOrientedPiece space.orientation M.orientation map

/-- `N` is a result of **surgery on the cobordism `M` along a framed link in its interior**, given
by solid tori `κ i` of the interior piece `P`: each is cut out and glued back with its meridian on
the parallel of the framing, and the parametrisation of the boundary is carried along.  Surgery
along a clasper is, by definition, surgery along its associated framed link: this is the case of
the solid tori of that link, as in `IsYkSurgery` and `IsYGraphSurgery`.

See more: gompf-scharlemann-thompson-property-2r p.3 ; habiro-claspers p.8 ; chm-functorial-lmo-invariant p.39
Convention: surgery along any framed link in the interior, given by solid tori of a piece, which the sources apply to the link associated with a clasper; a relation; the orientation of the result is the one that its parametrisation fixes. -/
def IsSurgeryAlong (M : Cobordism g f) (P : InteriorPiece M) {ι : Type*}
    (κ : ι → ℝ × ℂ → P.space.carrier) (N : Cobordism g f) : Prop :=
  IsSurgeryRelBoundary (fun i => P.map ∘ κ i) M.param N.param

/-- `N` is obtained from the cobordism `M` by a **`Y_k`-surgery**: a surgery along a connected
graph clasper with `k` nodes in the interior of `M`.  The clasper has leaves and nodes, and no
disk-leaves; each of its components contains a node.

See more: habiro-claspers p.73 ; habiro-claspers p.8 ; chm-functorial-lmo-invariant p.39
Convention: Habiro's form: surgery on a clasper is that on its framed link, two components for each edge. The other source words it through the splitting of the clasper into Y-graphs, and a Y-graph's six components are the case of one node. For `k = 0`, outside the sources' range, there is no such surgery. -/
def IsYkSurgery (k : ℕ) (M N : Cobordism g f) : Prop :=
  ∃ (P : InteriorPiece M)
    (G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
    IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = k ∧
      ∃ (U : Set P.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier),
        G.IsSurgeryTube U κ ∧ M.IsSurgeryAlong P κ N

/-- `N` is obtained from the cobordism `M` by **surgery along a Y-graph** in its interior: a
graph clasper with one node, three edges and three leaves, whose surgery is that along its
six-component framed link.

See more: chm-functorial-lmo-invariant p.39 -/
def IsYGraphSurgery (M N : Cobordism g f) : Prop :=
  ∃ (P : InteriorPiece M)
    (G : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
    G.IsYGraph ∧
      ∃ (U : Set P.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier),
        G.IsSurgeryTube U κ ∧ M.IsSurgeryAlong P κ N

end Cobordism

variable {g f : ℕ}

/-- **`Y_k`-equivalence** of classes of cobordisms from `F_g` to `F_f`: the equivalence relation
generated by `Y_k`-surgeries and by homeomorphisms which preserve the orientations and the
boundary parametrisations.

See more: chm-functorial-lmo-invariant p.39
Convention: on classes, so the homeomorphisms are built in; for `k = 0`, outside the source's range, it is equality of classes. -/
def YkEquivalent (k : ℕ) : CobordismClass g f → CobordismClass g f → Prop :=
  Relation.EqvGen fun a b => ∃ M N : Cobordism g f,
    Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYkSurgery k N

/-- The **Y-equivalence class** of the Lagrangian cobordism `M₀`: the Lagrangian cobordisms that
are related to it by the equivalence relation which the surgeries along Y-graphs generate.

See more: chm-functorial-lmo-invariant p.40 ; chm-functorial-lmo-invariant p.39
Convention: `Y₁`-equivalence, with the surgery along a clasper of one node read as that along the Y-graph into which it splits; only the Lagrangian classes are kept, the chains are among all cobordisms. -/
def yGraphClass (M₀ : LagrangianClass g f) : Set (LagrangianClass g f) :=
  {c | Relation.EqvGen
    (fun a b : CobordismClass g f => ∃ M N : Cobordism g f,
      Quot.mk _ M = a ∧ Quot.mk _ N = b ∧ M.IsYGraphSurgery N) M₀.1 c.1}

end FiniteTypeFoundations

end
