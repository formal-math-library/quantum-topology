import Canon.GroupTheory.Coxeter.SymmetricGroup

namespace Equiv.Perm

/-- A word `l` in the elementary transpositions `coxeterGen n i` is reduced in the sense of
`IsReducedWord` (its number of letters is the length of its product) if and only if every word
`l'` with the same product has at least as many letters as `l`: this is the source's notion of a
reduced word, namely one of minimal length among all words with the same product.

See more: Lauda, A categorification of quantum sl(2), §3.1, unnumbered (paragraph after
Definition 3.1). -/
theorem isReducedWord_iff_forall_length_le (n : ℕ) (l : List (Fin n)) :
    IsReducedWord n l ↔
      ∀ l' : List (Fin n), (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod →
        l.length ≤ l'.length := by
  have hmem : coxeterLength n (l.map (coxeterGen n)).prod ∈
      {m | ∃ l' : List (Fin n), l'.length = m ∧
        (l'.map (coxeterGen n)).prod = (l.map (coxeterGen n)).prod} :=
    Nat.sInf_mem ⟨l.length, l, rfl, rfl⟩
  constructor
  · intro h l' hl'
    rw [← h]
    exact Nat.sInf_le ⟨l', rfl, hl'⟩
  · intro h
    obtain ⟨l'', hlen, hprod⟩ := hmem
    apply le_antisymm
    · exact Nat.sInf_le ⟨l, rfl, rfl⟩
    · rw [← hlen]
      exact h l'' hprod

/-- The source's notion of a reduced expression, for a given permutation `w`: a word `l` is
reduced in the sense of `IsReducedWord` and has product `w` if and only if it has product `w`
and no word with product `w` has fewer letters. The product of `[i₁, …, iₘ]` is
`s_{i₁} ⋯ s_{iₘ}` in Mathlib's `List.prod`, composition of maps, so `s_{iₘ}` acts first.

See more: Lauda, A categorification of quantum sl(2), §3.1, unnumbered (paragraph after
Definition 3.1). -/
theorem isReducedWord_and_prod_eq_iff (n : ℕ) (l : List (Fin n)) (w : Perm (Fin (n + 1))) :
    IsReducedWord n l ∧ (l.map (coxeterGen n)).prod = w ↔
      (l.map (coxeterGen n)).prod = w ∧
        ∀ l' : List (Fin n), (l'.map (coxeterGen n)).prod = w → l.length ≤ l'.length := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, (isReducedWord_iff_forall_length_le n l).1 h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨(isReducedWord_iff_forall_length_le n l).2 h, rfl⟩

end Equiv.Perm
