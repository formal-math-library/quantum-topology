/-
The simplices of a triangulated space as images of geometric simplices.
-/
import Canon.Triangulation.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Simplices of a triangulated space

* `TriangulationB.simplex_eq_range`: a closed simplex of a triangulated space is the image of the
  convex hull of the basis vectors of its vertices.
-/

open AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- **The closed simplices of a triangulated space**: the geometric simplex on the vertices `s`, the
convex hull of the basis vectors of `ℝ^n` with index in `s`, lies in the realisation of the complex,
and `T.simplex s` is its image under the homeomorphism of the triangulation. -/
theorem simplex_eq_range (T : TriangulationB X) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) :
    ∃ h : convexHull ℝ {x | ∃ i ∈ s, x = Pi.single i (1 : ℝ)} ⊆ ⋃ t ∈ T.faces, closedFace t,
      T.simplex s = Set.range fun x : convexHull ℝ {x | ∃ i ∈ s, x = Pi.single i (1 : ℝ)} =>
        T.toHomeomorph ⟨x, h x.2⟩ := by
  have key : closedFace s = convexHull ℝ {x | ∃ i ∈ s, x = Pi.single i (1 : ℝ)} := by
    refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
    · rintro x ⟨hx, h0⟩
      have h1 : ∑ i ∈ s, x i = 1 := by
        rw [← hx.2]
        exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h0 i hi
      have h2 : x = ∑ i ∈ s, x i • (Pi.single i (1 : ℝ) : Fin T.numVertices → ℝ) := by
        funext j
        by_cases hj : j ∈ s
        · simp [Finset.sum_apply, Pi.single_apply, hj]
        · simp [Finset.sum_apply, Pi.single_apply, hj, h0 j hj]
      rw [h2]
      exact Convex.sum_mem (convex_convexHull ℝ _) (fun i _ => hx.1 i) h1 fun i hi =>
        subset_convexHull ℝ _ ⟨i, hi, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨single_mem_stdSimplex ℝ i, fun j hj =>
        Pi.single_eq_of_ne (fun e : j = i => hj (e ▸ hi)) 1⟩
    · intro x hx y hy a b ha hb hab
      exact ⟨convex_stdSimplex ℝ _ hx.1 hy.1 ha hb hab, fun i hi => by
        simp [hx.2 i hi, hy.2 i hi]⟩
  refine ⟨key.ge.trans (Set.subset_biUnion_of_mem (u := fun t => closedFace t) hs),
    Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, key.le hy⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, key.ge y.2, rfl⟩

end TriangulationB
