/-
The fundamental groupoid of a space on a set of vertices.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The fundamental groupoid on a set of vertices

For a topological space `X` and a set `V` of points of `X`, the fundamental groupoid of `X` on
`V` has the points of `V` for objects; a morphism from `v` to `w` is a class of paths in `X` from
`v` to `w`, up to homotopy with fixed end points.  Paths are composed by concatenation, the
identities are the classes of the constant paths and the inverse of a class is the class of the
reversed path.  It is the full subgroupoid, on the points of `V`, of the fundamental groupoid of
`X`.

The fundamental groupoid of a polyhedral complex is the case in which `X` is the space of the
complex and `V` is the set of its vertices; it is defined in
`Canon.AlgebraicTopology.FundamentalGroupoid.PolyhedralComplex`.

## Main definitions

* `Topology.fundamentalGroupoidOn X V`: the fundamental groupoid of `X` on the set `V`.
* `Topology.fundamentalGroupoidOn.homOfPath`: the morphism given by a path between two points
  of `V`.
-/

universe u

namespace Topology

open CategoryTheory

/-- The fundamental groupoid of a topological space `X` on a set `V` of points of `X`, called
vertices.  Its objects are the points of `V`.  Its morphisms from a vertex `v` to a vertex `w`
are the classes of the paths in `X` that start at `v` and end at `w`, two paths giving the same
morphism when they are homotopic with fixed end points; the paths may leave `V`.  The composite
of the classes of `f` and `g` is the class of the concatenation of `f` followed by `g`, the
identity of `v` is the class of the constant path and the inverse of a class is the class of the
reversed path.

This is the fundamental groupoid of a space on a set of base points, the full subgroupoid of the
fundamental groupoid of `X` on the points of `V`.  The fundamental groupoid of a polyhedral
complex, `Topology.IsPolyhedralComplex.fundamentalGroupoid`, is the case of the space of the
complex and the set of its vertices.

See more: standard textbooks -/
noncomputable abbrev fundamentalGroupoidOn (X : Type u) [TopologicalSpace X] (V : Set X) : Grpd.{u, u} :=
  Grpd.of (InducedCategory (FundamentalGroupoid X) fun v : V => FundamentalGroupoid.mk (v : X))

/-- The morphism of the fundamental groupoid on `V` given by a path between two points of `V`:
the class of the path. -/
noncomputable def fundamentalGroupoidOn.homOfPath {X : Type u} [TopologicalSpace X] {V : Set X} {v w : V}
    (f : Path (v : X) (w : X)) :
    @Quiver.Hom (fundamentalGroupoidOn X V) _ v w :=
  InducedCategory.homMk (Path.Homotopic.Quotient.mk f)

end Topology
