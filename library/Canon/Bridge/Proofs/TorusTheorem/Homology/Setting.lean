/-
A bounded piece as a polyhedron under its universal covering.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Setting
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# A bounded piece as a polyhedron under its universal covering

The setting of the homology lane of the torus theorem: a compact connected orientable irreducible
3-manifold with non-empty boundary, for instance a toral piece, is the whole of a covered
polyhedron in the sense of the proof of the sphere theorem, below its universal covering, with so
fine a triangulation that no lifted tetrahedron has vertices on two planes over the boundary.

## Main definitions

* `TorusTheorem.IsBoundedPiece`: the manifolds in question.
* `TorusTheorem.IsLiftedPiece`: this setting.
-/

open Set Geometry
open scoped Manifold

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron outside tetrahedra)

/-- A compact connected orientable irreducible 3-manifold with non-empty boundary. -/
structure IsBoundedPiece (X : Type*) [TopologicalSpace X] : Prop where
  compactSpace : CompactSpace X
  connectedSpace : ConnectedSpace X
  isOrientableManifold : Canon.IsOrientableManifold 3 X
  isIrreducible : Canon.IsIrreducible X
  boundary_nonempty : (Canon.manifoldBoundary 3 X).Nonempty

/-- A toral piece is a bounded piece. -/
theorem isBoundedPiece_of_isToralPiece {X : Type*} [TopologicalSpace X]
    (h : NormalSurfaces.TorusUniqueness.IsToralPiece X) : IsBoundedPiece X :=
  ⟨h.compactSpace, h.connectedSpace, h.isOrientableManifold, h.isIrreducible, h.boundary_nonempty⟩

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bounded piece `M` is all of the polyhedron `K`, seen under the universal covering `p`; what
is outside the interior of `K` is the boundary, and the vertices over the boundary of a lifted
tetrahedron lie on one plane. -/
structure IsLiftedPiece (p : T → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (coord : M → E) :
    Prop where
  covered : IsCoveredPolyhedron p K K ρ coord
  universal : Canon.IsUniversalCover p
  bounded : IsBoundedPiece M
  image_space : ρ '' K.space = univ
  outside_eq : outside K ρ = Canon.manifoldBoundary 3 M
  same_plane : ∀ q ∈ tetrahedra p K ρ, ∀ v ∈ q, ∀ v' ∈ q, p v ∈ outside K ρ →
    p v' ∈ outside K ρ → v' ∈ connectedComponentIn (p ⁻¹' outside K ρ) v

end TorusTheorem
