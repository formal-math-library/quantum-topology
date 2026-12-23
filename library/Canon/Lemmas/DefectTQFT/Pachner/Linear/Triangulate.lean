/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Embedded
import Canon.Lemmas.Triangulation.OfSpace

/-!
# Embedded complexes as triangulations

* `DefectTQFT.Linear.exists_triangulation`: an embedded complex triangulates its carrier.
-/

open Finset Function

namespace DefectTQFT.Linear

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Chain E}

/-- The points of a simplex are those of convex weights on its vertices. -/
theorem mem_convexHull_iff {s : Finset E} {y : E} : y ∈ convexHull ℝ (s : Set E) ↔
    ∃ x : E →₀ ℝ, (∀ v, 0 ≤ x v) ∧ mass x = 1 ∧ x.support ⊆ s ∧ point x = y := by
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, h₀, h₁, rfl⟩
    refine ⟨weigh s w, fun v => ?_, (mass_weigh s w).trans h₁, support_weigh s w, point_weigh s w⟩
    by_cases hv : v ∈ s
    · exact (weigh_apply_of_mem w hv).symm ▸ h₀ v hv
    · exact (weigh_apply_of_notMem w hv).ge
  · rintro ⟨x, h₀, h₁, hs, rfl⟩
    exact ⟨x, fun v _ => h₀ v, (mass_eq_sum hs).symm.trans h₁, (point_eq_sum hs).symm⟩

/-- The geometric complex of a chain with determined convex weights. -/
def complex (hA : Set.InjOn point (weights A)) : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ F ∈ A.support, s ⊆ F}
  isRelLowerSet_faces := fun s ⟨hs, F, hF, h⟩ =>
    ⟨hs, fun t hts ht => ⟨ht, F, hF, hts.trans h⟩⟩
  indep := fun ⟨_, F, hF, h⟩ => (affineIndependent_of_injOn hA hF).mono h
  inter_subset_convexHull := by
    classical
    rintro s t ⟨_, F, hF, hs⟩ ⟨_, G, hG, ht⟩ y ⟨hy, hy'⟩
    obtain ⟨x, h₀, h₁, hx, rfl⟩ := mem_convexHull_iff.1 hy
    obtain ⟨x', h₀', h₁', hx', h⟩ := mem_convexHull_iff.1 hy'
    obtain rfl := hA ⟨h₀', h₁', G, hG, hx'.trans ht⟩ ⟨h₀, h₁, F, hF, hx.trans hs⟩ h
    rw [← coe_inter]
    exact mem_convexHull_iff.2 ⟨x', h₀, h₁, subset_inter hx hx', rfl⟩

theorem space_complex (hA : Set.InjOn point (weights A)) :
    (complex hA).space = point '' weights A := by
  ext y
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨_, F, hF, hs⟩, hy⟩
    obtain ⟨x, h₀, h₁, hx, rfl⟩ := mem_convexHull_iff.1 hy
    exact ⟨x, ⟨h₀, h₁, F, hF, hx.trans hs⟩, rfl⟩
  · rintro ⟨x, ⟨h₀, h₁, F, hF, hx⟩, rfl⟩
    refine ⟨F, ⟨?_, F, hF, Subset.rfl⟩, mem_convexHull_iff.2 ⟨x, h₀, h₁, hx, rfl⟩⟩
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, subset_empty, Finsupp.support_eq_empty] at hx
    simp [hx] at h₁

end

/-- An embedded complex triangulates its carrier, with the barycentric coordinates of each point. -/
theorem exists_triangulation {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    [TopologicalSpace X] {A : Chain E} (hA : Set.InjOn point (weights A))
    (e : ↥(point '' weights A) ≃ₜ X) :
    ∃ (T : TriangulationB X) (p : Fin T.numVertices → E), Injective p ∧
      (∀ s, s ∈ T.faces ↔ s.Nonempty ∧ ∃ F ∈ A.support, s.image p ⊆ F) ∧
      ∀ y, (e.symm (T.toHomeomorph y) : E) = ∑ i, y.1 i • p i := by
  have hfin : (complex hA).faces.Finite :=
    (A.support.biUnion powerset).finite_toSet.subset fun s ⟨_, F, hF, hs⟩ =>
      mem_biUnion.2 ⟨F, hF, mem_powerset.2 hs⟩
  obtain ⟨T, p, hp, hT, hy⟩ := TriangulationB.exists_of_space (complex hA) hfin
    ((Homeomorph.setCongr (space_complex hA)).trans e)
  refine ⟨T, p, hp, fun s => ?_, hy⟩
  rw [← (image_injective hp).mem_set_image, hT, ← image_nonempty (f := p)]
  rfl

end DefectTQFT.Linear
