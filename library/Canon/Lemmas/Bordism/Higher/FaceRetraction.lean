import Canon.Bordism.Higher.ExtendedSimplex

/-!
# Retractions of an extended simplex onto its faces

The vertices of an extended simplex have a monotone retraction onto every nonempty set of them,
and the induced map of extended simplices fixes the points of the face that they span.

## Main results

* `HigherBord.ExtSimplex.exists_retraction`: the retraction.
* `HigherBord.ExtSimplex.map_retraction`: it fixes the face.
-/

namespace HigherBord.ExtSimplex

variable {l : ℕ}

/-- A monotone retraction of the vertices onto a nonempty set of them. -/
theorem exists_retraction {A : Finset (Fin (l + 1))} (hA : A.Nonempty) :
    ∃ ρ : Fin (l + 1) →o Fin (l + 1), (∀ i, ρ i ∈ A) ∧ ∀ i ∈ A, ρ i = i := by
  let T : Fin (l + 1) → Finset (Fin (l + 1)) := fun i => insert (A.min' hA) (A.filter (· ≤ i))
  have hT : ∀ i, (T i).Nonempty := fun i => Finset.insert_nonempty _ _
  have hTA : ∀ i, T i ⊆ A := fun i =>
    Finset.insert_subset (A.min'_mem hA) (Finset.filter_subset _ _)
  refine ⟨⟨fun i => (T i).max' (hT i), fun i j hij => Finset.max'_subset _ ?_⟩,
    fun i => hTA i ((T i).max'_mem (hT i)), fun i hi => ?_⟩
  · exact Finset.insert_subset_insert _
      (Finset.monotone_filter_right _ fun k _ hk => le_trans hk hij)
  · show (T i).max' (hT i) = i
    refine le_antisymm ((T i).max'_le (hT i) i fun k hk => ?_)
      ((T i).le_max' i (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, le_rfl⟩)))
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact A.min'_le i hi
    · exact (Finset.mem_filter.1 hk).2

/-- A retraction onto vertices fixes the points of their span. -/
theorem map_retraction {A : Finset (Fin (l + 1))} {ρ : Fin (l + 1) → Fin (l + 1)}
    (hρ : ∀ i, ρ i ∈ A) (hfix : ∀ i ∈ A, ρ i = i) {s : ExtSimplex l} (hs : ∀ i ∉ A, s.1 i = 0) :
    ExtSimplex.map ρ s = s := by
  refine Subtype.ext (funext fun j => ?_)
  have h : pushforward ρ s.1 j = ∑ i with ρ i = j, s.1 i := by simp [pushforward]
  refine h.trans ?_
  by_cases hj : j ∈ A
  · refine Finset.sum_eq_single_of_mem j (by simp [hfix j hj]) fun i hi hij => hs i fun hA => ?_
    exact hij ((hfix i hA).symm.trans (Finset.mem_filter.1 hi).2)
  · rw [hs j hj]
    exact Finset.sum_eq_zero fun i hi => absurd ((Finset.mem_filter.1 hi).2 ▸ hρ i) hj

/-- The image of a map of extended simplices lies in the span of the vertices that are hit. -/
theorem map_apply_eq_zero {l' : ℕ} {f : Fin (l' + 1) → Fin (l + 1)} {j : Fin (l + 1)}
    (hj : ∀ i, f i ≠ j) (s : ExtSimplex l') : (ExtSimplex.map f s).1 j = 0 := by
  have h : pushforward f s.1 j = ∑ i with f i = j, s.1 i := by simp [pushforward]
  exact h.trans (Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hj i))

end HigherBord.ExtSimplex
