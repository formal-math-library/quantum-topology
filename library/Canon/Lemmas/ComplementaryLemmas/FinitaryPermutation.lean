import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Nat

/-!
# Conjugates of finitary permutations

Every permutation that moves finitely many points is conjugate to one that moves only the first
points of a given sequence, by a finitary permutation that fixes as many of them as one likes.
-/

namespace ComplementaryLemmas.FinitaryPermutation

variable {X : Type*}

/-- For two finite sets of the same size some permutation that moves only their points carries the
first into the second. -/
theorem exists_perm_mem {T R : Finset X} (h : T.card = R.card) :
    ∃ t : Equiv.Perm X, (∀ x ∈ T, t x ∈ R) ∧ ∀ x, x ∉ T → x ∉ R → t x = x := by
  classical
  let e : {x : {x // x ∈ T ∪ R} // x.1 ∈ T} ≃ {x : {x // x ∈ T ∪ R} // x.1 ∈ R} :=
    (Equiv.subtypeSubtypeEquivSubtype (Finset.mem_union_left R)).trans
      ((Finset.equivOfCardEq h).trans
        (Equiv.subtypeSubtypeEquivSubtype (Finset.mem_union_right T)).symm)
  refine ⟨Equiv.Perm.ofSubtype e.extendSubtype, fun x hx => ?_, fun x hT hR => ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (Finset.mem_union_left R hx)]
    exact e.extendSubtype_mem _ hx
  · exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [hT, hR])

/-- Let `i` be a sequence of distinct points. A permutation `s` that moves finitely many points has,
for every `n`, a conjugate `t s t⁻¹` that moves only points among `i 0, …, i (m - 1)` for some
`m ≥ n`, where `t` moves finitely many points, none of them among `i 0, …, i (n - 1)`. -/
theorem exists_conj {i : ℕ → X} (hi : Function.Injective i) {s : Equiv.Perm X}
    (hs : {x | s x ≠ x}.Finite) (n : ℕ) :
    ∃ m ≥ n, ∃ t : Equiv.Perm X, {x | t x ≠ x}.Finite ∧ (∀ k < n, t (i k) = i k) ∧
      ∀ x, (t * s * t⁻¹) x ≠ x → ∃ k < m, x = i k := by
  classical
  let T := hs.toFinset \ (Finset.range n).image i
  let R := (Finset.Ico n (n + T.card)).image i
  have hR : T.card = R.card := by
    rw [Finset.card_image_of_injective _ hi, Nat.card_Ico, Nat.add_sub_cancel_left]
  obtain ⟨t, ht, ht'⟩ := exists_perm_mem hR
  have hn (k : ℕ) (hk : k < n) : t (i k) = i k := by
    refine ht' _ ?_ ?_
    · exact fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem i (Finset.mem_range.2 hk))
    · intro h
      obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h
      have := (Finset.mem_Ico.1 hl).1
      exact absurd (hi e) (by lia)
  refine ⟨n + T.card, Nat.le_add_right _ _, t, ?_, hn, fun x hx => ?_⟩
  · refine (T ∪ R).finite_toSet.subset fun x hx => ?_
    by_contra h
    exact hx (ht' x (fun h' => h (Finset.mem_union_left R h')) fun h' => h
      (Finset.mem_union_right T h'))
  · obtain ⟨y, rfl⟩ := t.surjective x
    have hy : s y ≠ y := fun h => hx (by simp [h])
    by_cases h : y ∈ (Finset.range n).image i
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      exact ⟨k, by have := Finset.mem_range.1 hk; lia, hn k (Finset.mem_range.1 hk)⟩
    · obtain ⟨k, hk, e⟩ := Finset.mem_image.1 (ht y (Finset.mem_sdiff.2 ⟨hs.mem_toFinset.2 hy, h⟩))
      exact ⟨k, (Finset.mem_Ico.1 hk).2, e.symm⟩

end ComplementaryLemmas.FinitaryPermutation
