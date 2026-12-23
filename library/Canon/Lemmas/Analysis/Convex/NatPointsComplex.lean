import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# The simplicial complex of the natural numbers on the real line

The points `0, 1, 2, …` of the real line, each a zero-dimensional simplex, form one of Mathlib's
geometric simplicial complexes. It has infinitely many faces.
-/

namespace Geometry

open Set

/-- The simplicial complex on the real line whose simplices are the points `0, 1, 2, …`. -/
def natPointsComplex : SimplicialComplex ℝ ℝ where
  faces := {s | ∃ n : ℕ, s = {(n : ℝ)}}
  isRelLowerSet_faces := by
    rintro _ ⟨n, rfl⟩
    refine ⟨Finset.singleton_nonempty _, fun t hts ht => ⟨n, ?_⟩⟩
    exact (Finset.subset_singleton_iff.1 hts).resolve_left ht.ne_empty
  indep := by
    rintro _ ⟨n, rfl⟩
    exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩ x ⟨hx₁, hx₂⟩
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx₁ hx₂
    subst hx₁
    have hnm : n = m := by exact_mod_cast hx₂
    subst hnm
    simp

/-- The vertices of `natPointsComplex` are the natural numbers, as points of the real line. -/
theorem vertices_natPointsComplex : natPointsComplex.vertices = range ((↑) : ℕ → ℝ) := by
  ext x
  simp only [SimplicialComplex.mem_vertices, natPointsComplex, mem_setOf_eq,
    Finset.singleton_inj, mem_range, eq_comm]

/-- The simplicial complex `natPointsComplex` has infinitely many vertices. -/
theorem not_finite_vertices_natPointsComplex : ¬natPointsComplex.vertices.Finite := by
  rw [vertices_natPointsComplex]
  exact (infinite_range_of_injective Nat.cast_injective).not_finite

end Geometry
