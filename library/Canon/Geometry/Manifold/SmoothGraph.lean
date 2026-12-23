import Canon.Geometry.Manifold.SmoothArc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Graphs in a smooth manifold

Sikora and Westbury draw their webs as graphs lying in a smooth manifold `M`, which may have a
boundary: a compact subspace `Γ` of `M` with a set of internal vertices, away from which `Γ` is a
smooth curve whose ends are its points on the boundary of `M`, and around each of which `Γ` is a
star of finitely many smooth arcs. Two such subspaces are the same graph when an isotopy of `M`
which is the identity on the boundary carries one to the other. This file sets up these graphs,
with no parametrisation of the edges chosen.

## Main definitions

* `SmoothManifoldGraph`: the graphs in a smooth manifold, up to isotopy of the manifold which is
  the identity on its boundary.
* `SmoothManifoldGraph.Rep`: the subspaces, given with their internal vertices, which represent
  the graphs.
* `SmoothManifoldGraph.Rep.valencyAt`: the number of arcs of the star at a point.
* `SmoothManifoldGraph.Rep.externalVertices`, `SmoothManifoldGraph.Rep.vertexSet`: the external
  vertices and all the vertices.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothManifoldGraph

/-- The subset `S` of `M`, with the set `V` of internal vertices, is a graph in `M`:

* `S` is compact, and `V` consists of points of `S` off the boundary of `M`;
* the rest of `S` is a smooth curve, which near each of its points off the boundary of `M` is an
  open arc through the point, and near each of its points on the boundary of `M` is an arc ending
  at the point;
* `V` is a closed discrete subset of `M`;
* `S` has, at each point of `V`, a star of finitely many smooth arcs (possibly none) which away
  from the point avoid `V`, and no point of `V` has a star of two arcs. -/
abbrev IsRep (S V : Set M) : Prop :=
  IsCompact S ∧ V ⊆ S \ I.boundary M ∧
    (∀ x ∈ S \ V, x ∉ I.boundary M → Manifold.IsCurveAt I (S \ V) x (Ioo (-1) 1)) ∧
    (∀ x ∈ S \ V, x ∈ I.boundary M → Manifold.IsCurveAt I (S \ V) x (Ico 0 1)) ∧
    IsClosed V ∧ IsDiscrete V ∧ (∀ v ∈ V, ∃ n, Manifold.HasStarAt I S V v n) ∧
    ∀ v ∈ V, ¬ Manifold.HasStarAt I S V v 2

/-- The representatives of the graphs in the smooth manifold `M`: the pairs of a subset of `M` and
a set of internal vertices which form a graph in `M`. -/
abbrev Rep (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  {p : Set M × Set M // IsRep I p.1 p.2}

namespace Rep

variable {I} [IsManifold I ∞ M] (Γ : Rep I M)

/-- The subspace of the manifold formed by the graph. -/
def carrier : Set M :=
  Γ.1.1

/-- The internal vertices of the graph. -/
def intVertices : Set M :=
  Γ.1.2

/-- The valency of the point `v` in the graph `Γ`: the least number of arcs of a star of `Γ` at
`v`, which is the number of arcs of every star there. At a point where `Γ` has no star the
valency is set to zero. -/
noncomputable def valencyAt (v : M) : ℕ :=
  sInf {n | Manifold.HasStarAt I Γ.carrier Γ.intVertices v n}

/-- The external vertices of the graph `Γ`: its points on the boundary of the manifold. -/
def externalVertices : Set M :=
  Γ.carrier ∩ I.boundary M

/-- The vertices of the graph `Γ`: the internal ones together with the external ones. -/
def vertexSet : Set M :=
  Γ.intVertices ∪ Γ.externalVertices

/-- The graphs `Γ` and `Γ'` in `M` are carried to one another by an isotopy of `M` which is the
identity on the boundary of `M`: some homeomorphism `Φ` of `ℝ × M` onto itself keeps the first
coordinate, the time, is the identity at time `0`, fixes `(t, x)` for every time `t` and every
boundary point `x` of `M`, and at time `1` carries the carrier of `Γ` onto the carrier of `Γ'` and
the internal vertices of `Γ` onto those of `Γ'`. -/
def Rel (Γ Γ' : Rep I M) : Prop :=
  ∃ Φ : (ℝ × M) ≃ₜ (ℝ × M),
    (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
    (∀ t, ∀ x ∈ I.boundary M, Φ (t, x) = (t, x)) ∧
    (fun x ↦ (Φ (1, x)).2) '' Γ.carrier = Γ'.carrier ∧
    (fun x ↦ (Φ (1, x)).2) '' Γ.intVertices = Γ'.intVertices

end Rep

end SmoothManifoldGraph

/-- The manifold graphs in the smooth manifold `M`, which may have a boundary. A graph is
represented by a compact subset of `M` together with a set of its points off the boundary of `M`,
the internal vertices, which is closed and discrete, away from which the subset is a smooth curve
whose ends are its points on the boundary of `M`, and at each point of which the subset is a star
of finitely many smooth arcs, not of two. Two such subsets are the same graph when one is carried
to the other, internal vertices to internal vertices, by an isotopy of `M` which is the identity on
the boundary of `M`: the type is the quotient of the type of these pairs of a subset and its set of
internal vertices by this relation.

The manifold `M` is not asked to be Hausdorff or second countable.

See more: sikora-westbury-confluence p.8
See more: sikora-westbury-confluence p.8
Convention: an isotopy of the manifold is a family of homeomorphisms indexed by all real times (a homeomorphism of the product of the real line with the manifold keeping the time), the identity at time `0` and read at time `1`; homeomorphisms rather than diffeomorphisms, so that the arcs at a vertex may turn. -/
def SmoothManifoldGraph (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : Type _ :=
  Quot (SmoothManifoldGraph.Rep.Rel (I := I) (M := M))

namespace SmoothManifoldGraph

variable {I} [IsManifold I ∞ M]

/-- The graph represented by the subset and internal vertices `Γ`: the class of `Γ` up to isotopy
of the manifold which is the identity on the boundary. -/
def mk (Γ : Rep I M) : SmoothManifoldGraph I M :=
  Quot.mk _ Γ

end SmoothManifoldGraph
