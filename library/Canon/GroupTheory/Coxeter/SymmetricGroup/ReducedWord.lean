import Canon.GroupTheory.Coxeter.SymmetricGroup
import Mathlib.GroupTheory.Perm.Fin

namespace Equiv.Perm

/-- Every permutation of `n + 1` letters has a reduced word presentation: the transpositions of
consecutive letters generate the symmetric group, so the permutation is the product of the
generators along some word, and among the lengths of such words there is a least one. -/
theorem exists_isReducedWord (n : ℕ) (w : Perm (Fin (n + 1))) :
    ∃ l : List (Fin n), IsReducedWord n l ∧ (l.map (coxeterGen n)).prod = w := by
  have hword : ∀ v ∈ Submonoid.closure (Set.range (coxeterGen n)),
      ∃ l : List (Fin n), (l.map (coxeterGen n)).prod = v := by
    intro v hv
    induction hv using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨[i], by rw [List.map_singleton, List.prod_singleton]⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a ++ b, by rw [List.map_append, List.prod_append]⟩
  have htop : Submonoid.closure (Set.range (coxeterGen n)) = ⊤ :=
    mclosure_swap_castSucc_succ n
  obtain ⟨l₀, h₀⟩ := hword w (htop ▸ Submonoid.mem_top w)
  obtain ⟨l, hl, hp⟩ := Nat.sInf_mem
    (s := {m | ∃ l : List (Fin n), l.length = m ∧ (l.map (coxeterGen n)).prod = w})
    ⟨l₀.length, l₀, rfl, h₀⟩
  exact ⟨l, by rw [IsReducedWord, hp]; exact hl.symm, hp⟩

/-- A reduced word presentation of the permutation `w` of `n + 1` letters: a word
`i₁, …, iₘ` in the indices of the elementary transpositions `sᵢ = coxeterGen n i` with
`w = s_{i₁} ⋯ s_{iₘ}` and `m` the least possible, the length of `w`.  One is chosen for each
`w`; there is one by `Equiv.Perm.exists_isReducedWord`.

See more: lauda-categorification-quantum-sl2 p.14
Convention: the source's `S_a` is the group of permutations of `n + 1 = a` letters, letters and transpositions are numbered from `0`, and the word is the list of the indices `i₁, …, iₘ` from left to right. -/
noncomputable def reducedWord (n : ℕ) (w : Perm (Fin (n + 1))) : List (Fin n) :=
  Classical.choose (exists_isReducedWord n w)

/-- The chosen word is reduced and the product of the transpositions along it is `w`. -/
theorem reducedWord_spec (n : ℕ) (w : Perm (Fin (n + 1))) :
    IsReducedWord n (reducedWord n w) ∧ ((reducedWord n w).map (coxeterGen n)).prod = w :=
  Classical.choose_spec (exists_isReducedWord n w)

end Equiv.Perm
