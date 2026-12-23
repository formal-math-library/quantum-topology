import Canon.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.Triangulated
import Canon.TopManifold.Closed
import Canon.Triangulation.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Triangulated 3-manifolds without boundary are singular manifolds

In a triangulation of a 3-manifold without boundary the complex is pure, every triangle lies in
two tetrahedra, every edge link is a circle and every vertex link is a connected closed surface.
-/

open scoped Classical

universe u

namespace Export

/-- Let `M` be a topological 3-manifold without boundary and `T` a triangulation of `M`.  The
complex of `T` is a singular 3-manifold (in particular the link of every edge is a circle), it is
pure of dimension three, each of its triangles is a face of exactly two tetrahedra, and the link
of each vertex realises to a connected closed surface.

Catalogue: qt-thm-w-export-issingularmanifold
Convention: a manifold is Hausdorff and second countable; a triangulation is a finite complex, as a singular manifold is by definition, so `M` is compact; the realisation of a link is the space of its standard geometric complex, as a subspace of the coordinate space on the vertices. -/
theorem isSingularManifold_of_triangulation {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (T : TriangulationB M) :
    T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
      (∀ s ∈ T.faces, ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 4) ∧
      (∀ s ∈ T.faces, s.card = 3 → {t | t ∈ T.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2) ∧
      ∀ v : Fin T.numVertices,
        ConnectedSpace ↥((fun x : Fin T.numVertices →₀ ℝ => (x : Fin T.numVertices → ℝ)) ''
          ((T.complex.toPreAbstractSimplicialComplex.link {v}).realization).space) ∧
        TopManifold.IsClosedManifold 2
          ↥((fun x : Fin T.numVertices →₀ ℝ => (x : Fin T.numVertices → ℝ)) ''
            ((T.complex.toPreAbstractSimplicialComplex.link {v}).realization).space) :=
  sorry

end Export
