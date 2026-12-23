/-
The fundamental groupoid of a polyhedral complex.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Vertices
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The fundamental groupoid of a polyhedral complex

A polyhedral complex in a real normed space `E` is a locally finite set `K` of convex polytopes
of `E`, its cells, such that every non-empty face of a cell is a cell and any two cells meet in
a face of each of them.  A convex polytope is the convex hull of a non-empty finite set.  A face
of a polytope is the set of its points at which a continuous linear form is largest; the
polytope itself and the empty set are faces.  The family of cells is locally finite when every
point of `E` has a neighbourhood that meets only finitely many cells.  The space of the complex
is the union of its cells, and a vertex of the complex is a point `v` such that `{v}` is a
cell.

The fundamental groupoid of the complex has the vertices of the complex for objects.  Its
morphisms from a vertex to another are the classes of the paths between them in the space of the
complex, up to homotopy with fixed end points.

## Main definitions

* `Topology.IsPolyhedralComplex K`: the set `K` of subsets of `E` is a polyhedral complex.
* `Topology.IsPolyhedralComplex.fundamentalGroupoid`: the fundamental groupoid of a polyhedral
  complex.
* `Topology.IsPolyhedralComplex.fundamentalGroupoid.vertex`: the vertex, a point of the space
  of the complex, that an object of the fundamental groupoid is.
* `Topology.IsPolyhedralComplex.fundamentalGroupoid.homOfPath`: the morphism given by a path
  between two vertices.
-/

universe u

namespace Topology

open CategoryTheory

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `K` of subsets of the real normed space `E` is a polyhedral complex, with the
members of `K` as its cells: every cell is a convex polytope, the convex hull of a non-empty
finite set; every non-empty face of a cell is a cell; the intersection of two cells is a face of
each of them; and the family of cells is locally finite, every point of `E` having a
neighbourhood that meets only finitely many cells.  The faces of a cell are its exposed subsets,
the sets of its points at which a continuous linear form is largest, among them the cell itself
and the empty set. -/
def IsPolyhedralComplex (K : Set (Set E)) : Prop :=
  (∀ c ∈ K, ∃ s : Finset E, s.Nonempty ∧ c = convexHull ℝ (s : Set E)) ∧
    (∀ c ∈ K, ∀ f : Set E, f.Nonempty → IsExposed ℝ c f → f ∈ K) ∧
    (∀ c ∈ K, ∀ d ∈ K, IsExposed ℝ c (c ∩ d) ∧ IsExposed ℝ d (c ∩ d)) ∧
    LocallyFinite fun c : K => (c : Set E)

/-- The fundamental groupoid of a polyhedral complex `K`.  Its objects are the vertices of the
complex, the points `v` such that `{v}` is a cell.  Its morphisms from a vertex `v` to a vertex
`w` are the classes of the paths from `v` to `w` in the space of the complex, the union of its
cells, two paths giving the same morphism when they are homotopic with fixed end points.  The
composite of the classes of two paths is the class of their concatenation, the identity of a
vertex is the class of the constant path and the inverse of a class is the class of the reversed
path.

See more: fock-goncharov-cluster-ensembles p.26
Convention: the complex is given by its cells, a locally finite family of convex polytopes of a real normed space that meet along faces; its space is the union of the cells, on which the topology of the ambient space is then the topology of the complex; finitely many cells are not required. -/
noncomputable def IsPolyhedralComplex.fundamentalGroupoid {K : Set (Set E)}
    (_hK : IsPolyhedralComplex K) : Grpd.{u, u} :=
  fundamentalGroupoidOn (⋃₀ K : Set E) {v | {(v : E)} ∈ K}

/-- The vertex of the complex, a point of the space of the complex, that an object of the
fundamental groupoid of the complex is. -/
def IsPolyhedralComplex.fundamentalGroupoid.vertex {K : Set (Set E)}
    {hK : IsPolyhedralComplex K} (v : hK.fundamentalGroupoid) : (⋃₀ K : Set E) :=
  (show ({v | {(v : E)} ∈ K} : Set (⋃₀ K : Set E)) from v)

/-- The morphism of the fundamental groupoid of the complex given by a path between two vertices
in the space of the complex: the class of the path. -/
noncomputable def IsPolyhedralComplex.fundamentalGroupoid.homOfPath {K : Set (Set E)}
    {hK : IsPolyhedralComplex K} {v w : hK.fundamentalGroupoid}
    (f : Path (fundamentalGroupoid.vertex v) (fundamentalGroupoid.vertex w)) : v ⟶ w :=
  fundamentalGroupoidOn.homOfPath f

end Topology
