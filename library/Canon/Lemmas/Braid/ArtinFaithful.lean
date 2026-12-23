import Canon.Lemmas.Braid.Dehornoy.Comparison

/-!
# Artin's action of the braid groups on a free group is faithful

By Property C every non-trivial braid, or its inverse, is represented by a `σ_i`-positive word,
and by Larue's lemma such a word does not act trivially in Artin's action on the free group on
`x_0, x_1, …`. Hence the action `Braid.BraidGroup.artinAction n` is faithful
(`Braid.BraidGroup.artinAction_injective`).

The same two properties show that the braid groups have no torsion
(`Braid.BraidGroup.pow_ne_one`).
-/

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- **Artin's theorem.** Artin's action of the braid group on a free group is faithful: a braid
that fixes every element of the free group is trivial. -/
theorem artinAction_injective (n : ℕ) : Function.Injective (artinAction n) := by
  rw [injective_iff_map_eq_one]
  intro β hβ
  rcases eq_one_or_exists_pos β with h | ⟨i, w, h1, h2, h3, rfl⟩ | ⟨i, w, h1, h2, h3, h4⟩
  · exact h
  · exact absurd hβ (artinAction_mk_mk_ne_one_of_pos h3 h1 h2)
  · refine absurd ?_ (artinAction_mk_mk_ne_one_of_pos h3 h1 h2)
    rw [h4, map_inv, hβ, inv_one]

/-- The `k`-fold concatenation of a `σ_i`-positive word, for `k ≥ 1`, is `σ_i`-positive. -/
theorem pos_flatten_replicate {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) {k : ℕ}
    (hk : k ≠ 0) :
    (∀ l ∈ (List.replicate k w).flatten, i ≤ l.1) ∧ (i, true) ∈ (List.replicate k w).flatten ∧
      (i, false) ∉ (List.replicate k w).flatten := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨w', hw', hl'⟩ := List.mem_flatten.1 hl
    rw [List.eq_of_mem_replicate hw'] at hl'
    exact hge l hl'
  · exact List.mem_flatten.2 ⟨w, List.mem_replicate.2 ⟨hk, rfl⟩, hpos⟩
  · intro hl
    obtain ⟨w', hw', hl'⟩ := List.mem_flatten.1 hl
    rw [List.eq_of_mem_replicate hw'] at hl'
    exact hneg hl'

/-- The braid groups are torsion-free: a positive power of a non-trivial braid is not trivial. -/
theorem pow_ne_one {β : BraidGroup n} (hβ : β ≠ 1) {k : ℕ} (hk : k ≠ 0) : β ^ k ≠ 1 := by
  have key : ∀ {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}, (∀ l ∈ w, i ≤ l.1) →
      (i, true) ∈ w → (i, false) ∉ w → mk n (FreeGroup.mk w) ^ k ≠ 1 := by
    intro i w hge hpos hneg
    obtain ⟨h1, h2, h3⟩ := pos_flatten_replicate hge hpos hneg hk
    rw [← map_pow, FreeGroup.pow_mk]
    exact mk_mk_ne_one_of_pos h1 h2 h3
  rcases eq_one_or_exists_pos β with h | ⟨i, w, h1, h2, h3, rfl⟩ | ⟨i, w, h1, h2, h3, h4⟩
  · exact absurd h hβ
  · exact key h3 h1 h2
  · intro h
    refine key h3 h1 h2 ?_
    rw [h4, inv_pow, h, inv_one]

end BraidGroup

end Braid
