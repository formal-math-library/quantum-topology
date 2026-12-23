/-
The cohomology of the triangulated Fermat surface above degree two.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Degree

/-!
# The cohomology of the Fermat surface above degree two

## Main results

* `Knot.CassonGordon.CyclicSurface.cohomology_eq_zero`: it is zero in degree `m + 3`.
-/

open Set Function AlgebraicTopology

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N] [Fact (1 < N)]

omit [Fact (1 < N)] in
/-- Cocycles of positive degree are exact on the stars of one colour. -/
theorem exists_primitive_colourSet (k : Fin 3) {m : ℕ}
    {φ : singularCochain (CyclicSurface N) ℚ (m + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ (m + 1) φ) (colourSet k)) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N) ℚ m a) (colourSet k) := by
  rw [colourSet] at hφ ⊢
  refine exists_primitive_iUnion (isOpen_star k) (fun _ _ h => disjoint_star k h) hφ fun x => ?_
  obtain ⟨t, ht⟩ := exists_star_eq_face k x
  rw [ht]
  refine exists_primitive_face _ (Finset.singleton_nonempty k) t ?_
  rw [← ht]
  exact hφ.mono (subset_iUnion _ x)

omit [Fact (1 < N)] in
/-- Cocycles of positive degree are exact on the stars of the edges of one kind. -/
theorem exists_primitive_edgeSet (k : Fin 3) {m : ℕ}
    {φ : singularCochain (CyclicSurface N) ℚ (m + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ (m + 1) φ) (edgeSet k)) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N) ℚ m a) (edgeSet k) := by
  rw [edgeSet_eq] at hφ ⊢
  refine exists_primitive_iUnion (isOpen_edgeStar k) (pairwise_disjoint_edgeStar k) hφ fun q => ?_
  obtain ⟨t, ht₁, ht₂⟩ := exists_vertex_eq k q
  rw [edgeStar_eq_face ht₁ ht₂]
  refine exists_primitive_face _ (Finset.insert_nonempty _ _) t ?_
  rw [← edgeStar_eq_face ht₁ ht₂]
  exact hφ.mono (subset_iUnion _ q)

/-- Cocycles of positive degree are exact on the stars of the triangles. -/
theorem exists_primitive_tripleSet {m : ℕ} {φ : singularCochain (CyclicSurface N) ℚ (m + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ (m + 1) φ) tripleSet) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N) ℚ m a) tripleSet := by
  rw [tripleSet_eq] at hφ ⊢
  refine exists_primitive_iUnion (s := triangleStar) (fun t => isOpen_face Finset.univ t.vertex)
    pairwise_disjoint_triangleStar hφ fun t => ?_
  exact exists_primitive_face Finset.univ Finset.univ_nonempty t
    (hφ.mono (subset_iUnion triangleStar t))

/-- **The surface has no cohomology above degree two.** -/
theorem cohomology_eq_zero {m : ℕ}
    (x : singularCohomologyB ℚ (CyclicSurface N) ℚ (m + 1 + 1 + 1)) : x = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  have hd : ∀ S : Set (CyclicSurface N),
      IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ (m + 1 + 1 + 1) φ.1) S := fun S =>
    (mem_singularCocycles_iff.1 φ.2).symm ▸ isVanishingOn_zero _ _
  choose f hf using fun k => exists_primitive_colourSet k (hd (colourSet k))
  have hg : ∀ k, IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ (m + 1 + 1)
      (f (fstColour k) - f (sndColour k))) (edgeSet k) := fun k => by
    rw [map_sub]
    simpa [edgeSet] using ((hf (sndColour k)).mono inter_subset_right).sub
      ((hf (fstColour k)).mono inter_subset_left)
  choose h hh using fun k => exists_primitive_edgeSet k (hg k)
  have hmono : ∀ k, tripleSet (N := N) ⊆ edgeSet k := fun k => by
    rintro p ⟨⟨h0, h1⟩, h2⟩
    fin_cases k
    exacts [⟨h0, h1⟩, ⟨h1, h2⟩, ⟨h0, h2⟩]
  obtain ⟨v, hv⟩ := exists_primitive_tripleSet (φ := h 0 + h 1 - h 2) (by
    have := (((hh 2).mono (hmono 2)).sub ((hh 0).mono (hmono 0))).sub ((hh 1).mono (hmono 1))
    simp only [map_add, map_sub]
    convert this using 1
    simp only [fstColour, sndColour, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    abel)
  obtain ⟨c, hc⟩ := exists_primitive_cover (isOpen_colourSet 0) (isOpen_colourSet 1)
    (isOpen_colourSet 2) colourSet_union (mem_singularCocycles_iff.1 φ.2) (hf 0) (hf 1) (hf 2)
    (u₀₁ := h 0 - singularCoboundary ℚ (CyclicSurface N) ℚ m v) (u₀₂ := h 2) (u₁₂ := h 1)
    (by rw [map_sub, singularCoboundary_sq_apply, sub_zero]; exact hh 0) (hh 2) (hh 1)
    (by convert hv using 1 <;> first | abel | rfl)
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨c, hc⟩)

end Knot.CassonGordon.CyclicSurface
