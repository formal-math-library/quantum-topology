import Canon.Geometry.Manifold.CurveOrientation
import Canon.Geometry.Manifold.SmoothGraph
import Mathlib.Data.Sign.Defs

/-!
# Labeled and partially oriented graphs in a manifold

Sikora and Westbury label the edges and loops of a graph lying in a manifold by the elements of a
set with an involution, in such a way that reversing the orientation of an edge or loop applies
the involution to its label. Partially oriented graphs are the graphs labeled by the signs `0`,
`1` and `-1` with the involution `x ↦ -x`: an edge or loop labeled `0` is unoriented, and any
other one is oriented by the one of its orientations which is labeled `1`.

## Main definitions

* `SmoothManifoldGraph.Rep.IsComponent`: a subset is an edge or a loop of a graph.
* `LabeledSmoothGraph`: the graphs in a manifold labeled by a set with an involution.
* `PartiallyOrientedSmoothGraph`: the partially oriented graphs in a manifold.
* `PartiallyOrientedSmoothGraph.IsUnoriented`: an edge or loop is unoriented.
* `PartiallyOrientedSmoothGraph.IsOrientation`: an orientation of an edge or loop is the one
  which the partially oriented graph gives to it.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothManifoldGraph.Rep

variable {I} [IsManifold I ∞ M] (Γ : Rep I M)

/-- The subset `C` of `M` is an edge or a loop of the graph `Γ`: a connected component of what
is left of `Γ` when all its vertices, internal and external, are removed. -/
def IsComponent (C : Set M) : Prop :=
  ∃ x ∈ Γ.carrier \ Γ.vertexSet, C = connectedComponentIn (Γ.carrier \ Γ.vertexSet) x

end SmoothManifoldGraph.Rep

/-- The manifold graphs in `M` labeled by the set `Λ` with the involution `τ`: the pairs of a
graph `Γ` in `M` and of a function which gives a label in `Λ` to every orientation of every edge
or loop of `Γ`, the connected components of `Γ` without its vertices, such that `τ` is an
involution and the labels of the two opposite orientations of an edge or loop are exchanged by
`τ`. The labeling function is a function of an edge or loop, given as a subset of the manifold,
and of one of its orientations. The set of labels and its map `τ` are parameters of the type,
which is empty unless `τ` is an involution.

See more: sikora-westbury-confluence p.8
See more: sikora-westbury-confluence p.8
Convention: the manifold graph is a compact subspace of the manifold with its internal vertices, none of valency two: Sikora and Westbury do not allow 2-valent vertices in a manifold graph (§3.2, p.8), and compactness makes the graphs finite; it is the subspace and not its class up to isotopy, since the edges and loops which carry the labels, and their orientations, belong to the subspace. -/
def LabeledSmoothGraph (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (Λ : Type*) (τ : Λ → Λ) : Type _ :=
  Σ Γ : SmoothManifoldGraph.Rep I M,
    {l : ∀ C : Set M, Γ.IsComponent C → Manifold.CurveOrientation I C → Λ //
      Function.Involutive τ ∧
        ∀ (C : Set M) (hC : Γ.IsComponent C) (o : Manifold.CurveOrientation I C),
          l C hC o.reverse = τ (l C hC o)}

namespace LabeledSmoothGraph

variable {I} [IsManifold I ∞ M] {Λ : Type*} {τ : Λ → Λ}

/-- The graph underlying a labeled graph. -/
def graph (Γ : LabeledSmoothGraph I M Λ τ) : SmoothManifoldGraph.Rep I M :=
  Γ.1

/-- The label which a labeled graph gives to the orientation `o` of its edge or loop `C`. -/
def label (Γ : LabeledSmoothGraph I M Λ τ) (C : Set M) (hC : Γ.graph.IsComponent C)
    (o : Manifold.CurveOrientation I C) : Λ :=
  Γ.2.1 C hC o

end LabeledSmoothGraph

/-- The partially oriented graphs in `M`: the manifold graphs in `M` labeled by the three signs
`0`, `1` and `-1` with the involution `x ↦ -x`. -/
abbrev PartiallyOrientedSmoothGraph (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : Type _ :=
  LabeledSmoothGraph I M SignType fun x => -x

namespace PartiallyOrientedSmoothGraph

variable {I} [IsManifold I ∞ M] (Γ : PartiallyOrientedSmoothGraph I M)

/-- The graph underlying the partially oriented graph `Γ`. -/
def graph : SmoothManifoldGraph.Rep I M :=
  LabeledSmoothGraph.graph Γ

/-- The sign which the partially oriented graph `Γ` gives to the orientation `o` of its edge or
loop `C`. -/
def label (C : Set M) (hC : Γ.graph.IsComponent C) (o : Manifold.CurveOrientation I C) :
    SignType :=
  LabeledSmoothGraph.label Γ C hC o

/-- The edge or loop `C` of the partially oriented graph `Γ` is unoriented: its label is `0`,
whichever of its orientations is chosen. An edge or loop which is not unoriented is called
oriented. -/
def IsUnoriented (C : Set M) (hC : Γ.graph.IsComponent C) : Prop :=
  ∀ o : Manifold.CurveOrientation I C, Γ.label C hC o = 0

/-- The orientation `o` of the edge or loop `C` is the one given to it by the partially oriented
graph `Γ`: its label is `1`. -/
def IsOrientation {C : Set M} (hC : Γ.graph.IsComponent C) (o : Manifold.CurveOrientation I C) :
    Prop :=
  Γ.label C hC o = 1

end PartiallyOrientedSmoothGraph
