/-
Subcomplexes of triangulations given by a homeomorphism, and their derived neighbourhoods.
-/
import Canon.Published2.DerivedSubdivision
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Derived neighbourhoods of curved complexes

A subset of a manifold can be a subcomplex of a triangulation although it is not straight in the
coordinates of the manifold, since a triangulation is only a homeomorphism from a polyhedron.  The
second derived subdivisions of the complex give the regular neighbourhoods of the subset.

## Main definitions

* `Supplements.SubcomplexTriangulation X E`: a triangulation of a space in which the subset `X` is
  a finite subcomplex.
* `Supplements.SubcomplexTriangulation.IsDerivedNeighbourhood T D`: the set `D` is a derived
  neighbourhood of `X` for the triangulation `T`.
-/

open Geometry Published2.DerivedSubdivision

namespace Supplements

/-- A **triangulation of the space `M` in which the subset `X` is a subcomplex**: a locally finite
simplicial complex `K`, a homeomorphism `t` from its polyhedron onto `M`, and a finite subcomplex
`L` of `K` with `t(|L|) = X`.  Only continuity is asked of `t` and of its inverse, so `X` may be
curved, such as a round circle in space.

See more: standard textbooks
Convention: the complex lies in a real normed space, and its polyhedron has the weak topology. -/
structure SubcomplexTriangulation {M : Type*} [TopologicalSpace M] (X : Set M) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] extends SpaceTriangulation M E where
  /-- The complex is locally finite. -/
  isStarFinite : complex.IsStarFinite
  /-- The subcomplex. -/
  subcomplex : SimplicialComplex ℝ E
  /-- Its simplices belong to the complex. -/
  subcomplex_le : subcomplex ≤ complex
  /-- It has finitely many simplices. -/
  finite_subcomplex : subcomplex.faces.Finite
  /-- Its polyhedron is carried onto the subset. -/
  image_subcomplex : homeo '' {p | p.1 ∈ subcomplex.space} = X

/-- The set `D` is a **derived neighbourhood** of `X` for the triangulation `t : |K| → M`, in which
`X` is the subcomplex `L` of `K`.  It is the image under `t` of the union of the closed simplices of
a second derived subdivision of `K` that meet `|L|`.  Each of the two subdivisions, that of `K` and
that of the result, has one new vertex `c s` in the interior of every simplex `s`, at any place
there.  For a tame compact polyhedron `X` in `ℝ³` these are, up to isotopies of space with compact
support, the smooth regular neighbourhoods of `X`
(`Manifold3.isotopic_isSmoothRegularNeighbourhood_iff`).

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: Frigerio, Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307, Definition
11.1.4 -/
def SubcomplexTriangulation.IsDerivedNeighbourhood {M : Type*} [TopologicalSpace M] {X : Set M}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : SubcomplexTriangulation X E)
    (D : Set M) : Prop :=
  ∃ (c c' : Finset E → E) (hc : IsCentreMap T.complex c)
    (hc' : IsCentreMap (derivedSubdivision T.complex c hc) c'),
    D = T.homeo '' {p | ∃ s ∈ (derivedSubdivision (derivedSubdivision T.complex c hc) c' hc').faces,
      (convexHull ℝ (s : Set E) ∩ T.subcomplex.space).Nonempty ∧ p.1 ∈ convexHull ℝ (s : Set E)}

end Supplements
