/-
Webs in space, their edges, embedded bridges, planar webs and Tait colourings.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Ray
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Webs in space

A web is an embedded trivalent graph in `ℝ³`, unoriented, with planar vertices.  It is given by its
set of points and its finite set of vertices; the edges are the components of what is left when
the vertices are taken away, so a circle without vertices is one edge.

## Main definitions

* `InstantonWeb.Web`: webs in `ℝ³`.
* `InstantonWeb.Web.Edge`: the edges of a web.
* `InstantonWeb.Web.IsEmbeddedBridge`: an edge is an embedded bridge.
* `InstantonWeb.Web.IsPlanar`: the web lies in the plane `ℝ² × 0`.
* `InstantonWeb.Web.TaitColouring`, `InstantonWeb.Web.taitCount`: Tait colourings and their
  number.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace InstantonWeb

/-- Three-dimensional Euclidean space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The set `K` looks at the point `p` like the set `S` at the origin: a diffeomorphism between a
neighbourhood of `p` and a neighbourhood of `0`, with `p` at `0`, carries `K` onto `S`. -/
def HasLocalModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) (p : E)
    (S : Set E) : Prop :=
  ∃ φ : OpenPartialHomeomorph E E, p ∈ φ.source ∧ φ p = 0 ∧
    ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
    ∀ x ∈ φ.source, x ∈ K ↔ φ x ∈ S

/-- The three closed rays from the origin in the directions `d`. -/
def rays (d : Fin 3 → Space) : Set Space :=
  {x | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ x = t • d i}

/-- A web in `ℝ³`: a compact set with a finite set of points of it, the vertices, such that away
from the vertices it is a smooth 1-dimensional submanifold of `ℝ³`, and near each vertex it is
diffeomorphic to three distinct coplanar rays from a point.

See more: kronheimer-mrowka-tait-colorings-instanton p.1 -/
@[ext]
structure Web where
  /-- The points of the web. -/
  carrier : Set Space
  /-- The vertices. -/
  vertices : Set Space
  /-- A web is compact. -/
  isCompact_carrier : IsCompact carrier
  /-- There are finitely many vertices. -/
  finite_vertices : vertices.Finite
  /-- The vertices are points of the web. -/
  vertices_subset : vertices ⊆ carrier
  /-- Away from the vertices the web is a smooth curve. -/
  smooth_edge : ∀ p ∈ carrier \ vertices,
    HasLocalModel carrier p {x | x 1 = 0 ∧ x 2 = 0}
  /-- At a vertex there are three distinct coplanar rays. -/
  planar_vertex : ∀ v ∈ vertices, ∃ d : Fin 3 → Space,
    (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ ¬ LinearIndependent ℝ d ∧
      HasLocalModel carrier v (rays d)

namespace Web

variable (K : Web)

/-- The web with no points.

See more: kronheimer-mrowka-tait-colorings-instanton p.28 -/
def empty : Web where
  carrier := ∅
  vertices := ∅
  isCompact_carrier := isCompact_empty
  finite_vertices := finite_empty
  vertices_subset := subset_rfl
  smooth_edge p hp := hp.1.elim
  planar_vertex v hv := hv.elim

/-- An edge of the web: a connected component of the web less its vertices.  An edge may be a
circle, knotted or not.

See more: kronheimer-mrowka-tait-colorings-instanton p.1 -/
def Edge : Type :=
  ↥((fun x => connectedComponentIn (K.carrier \ K.vertices) x) '' (K.carrier \ K.vertices))

/-- The points of an edge. -/
def Edge.points {K : Web} (e : K.Edge) : Set Space := e.1

/-- The edge `e` is incident at the vertex `v`: it runs into `v`. -/
def IsIncident (e : K.Edge) (v : Space) : Prop :=
  v ∈ K.vertices ∧ v ∈ closure e.points

/-- The edge `e` is an embedded bridge: a smoothly embedded 2-sphere in `ℝ³` meets the web in a
single point, which lies on `e`, and meets `e` transversely there.

See more: kronheimer-mrowka-tait-colorings-instanton p.1
Convention: transversality is read on the tangent cone of the web at the point, which is the tangent line of the edge. -/
def IsEmbeddedBridge (e : K.Edge) : Prop :=
  ∃ (f : Metric.sphere (0 : Space) 1 → Space) (x : Metric.sphere (0 : Space) 1),
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ range f ∩ K.carrier = {f x} ∧ f x ∈ e.points ∧
      ∃ v ∈ tangentConeAt ℝ K.carrier (f x),
        ¬ ∃ w : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) (𝓡 3) f x w = v

/-- The web is planar: it lies in the plane `ℝ² × 0` of `ℝ³`.

See more: kronheimer-mrowka-tait-colorings-instanton p.2 -/
def IsPlanar : Prop :=
  ∀ x ∈ K.carrier, x 2 = 0

/-- A Tait colouring: a colour, one of three, for each edge, circles without vertices included,
such that edges of all three colours are incident at each vertex.  Colourings that differ by a
permutation of the colours are different colourings.

See more: kronheimer-mrowka-tait-colorings-instanton p.1 -/
def TaitColouring : Type :=
  {c : K.Edge → Fin 3 // ∀ v ∈ K.vertices, ∀ k, ∃ e, K.IsIncident e v ∧ c e = k}

/-- The number of Tait colourings of the web.

See more: kronheimer-mrowka-tait-colorings-instanton p.2
Convention: the number is the natural one, as a web has finitely many edges. -/
def taitCount : ℕ :=
  Nat.card K.TaitColouring

end Web

end InstantonWeb
