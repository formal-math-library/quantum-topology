import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Finite geometric simplicial complexes

A simplicial complex in the sense of piecewise-linear topology: a finite set of simplices of a
real vector space that contains the faces of its members and in which two simplices are disjoint
or meet in a common face. A simplex is recorded by the finite set of its vertices.
-/

namespace Geometry

/-- A simplicial complex in the real vector space `E`: a finite set of simplices of `E`. A
simplex is given by the finite set of its vertices, which is not empty and affinely independent;
as a subset of `E` it is the convex hull of its vertices, and its faces are the simplices on the
nonempty subsets of its vertices. Two requirements are made. (1) Every face of a simplex of the
complex is a simplex of the complex. (2) Two simplices of the complex are disjoint, or their
intersection is a face of both: a simplex of the complex on vertices that they share.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
Convention: a simplex is the convex hull of a finite, nonempty, affinely independent set of points of a real vector space, and it is recorded by that set, its vertices; any real vector space is allowed in place of a space of real tuples. -/
structure FiniteSimplicialComplex (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- The simplices of the complex, each given by the finite set of its vertices. -/
  simplices : Finset (Finset E)
  /-- A simplex has a vertex. -/
  nonempty_of_mem : ∀ σ ∈ simplices, σ.Nonempty
  /-- The vertices of a simplex are affinely independent. -/
  affineIndependent_of_mem : ∀ σ ∈ simplices, AffineIndependent ℝ ((↑) : σ → E)
  /-- Requirement (1): the faces of a simplex of the complex are simplices of the complex. -/
  face_mem : ∀ σ ∈ simplices, ∀ τ : Finset E, τ ⊆ σ → τ.Nonempty → τ ∈ simplices
  /-- Requirement (2): two simplices of the complex are disjoint, or they meet in a face of
  both. -/
  inter_eq : ∀ σ ∈ simplices, ∀ τ ∈ simplices,
    convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E) = ∅ ∨
      ∃ ρ ∈ simplices, ρ ⊆ σ ∧ ρ ⊆ τ ∧
        convexHull ℝ (σ : Set E) ∩ convexHull ℝ (τ : Set E) = convexHull ℝ (ρ : Set E)

end Geometry
