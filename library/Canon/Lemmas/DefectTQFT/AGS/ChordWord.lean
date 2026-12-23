/-
The word of a chord pattern, computed by following the walk.
-/
import Canon.Lemmas.DefectTQFT.AGS.ChordPattern

/-!
# The word of a chord pattern

The walk from the first corner of a pattern without repeated ends never reads an end twice, so
it leaves after at most as many steps as there are ends. The word it reads is computed by
recursion on that number. The pattern has one face exactly when this word contains every end,
and then the word determines the pattern.

## Main definitions

* `FreeGroup.ChordPattern.word`: the word read from the first corner.

## Main results

* `FreeGroup.ChordPattern.exists_isPath_word`: the walk reads the word and leaves.
* `FreeGroup.ChordPattern.isFace_iff`: when a pattern has one face.
* `FreeGroup.ChordPattern.IsFace.pattern_unique`: the word determines the pattern.
-/

namespace FreeGroup.ChordPattern

variable {α : Type*} [DecidableEq α] {σ τ w u : List (α × Bool)}

/-- At most `n` letters read from the corner `k`. -/
def readFrom (σ : List (α × Bool)) : ℕ → Option (α × Bool) → List (α × Bool)
  | 0, _ => []
  | n + 1, k =>
    match nextEnd σ k with
    | none => []
    | some v => v :: readFrom σ n (some (flipLetter v))

/-- The word read from the first corner. -/
def word (σ : List (α × Bool)) : List (α × Bool) :=
  readFrom σ (σ.length + 1) none

theorem isPath_readFrom (n : ℕ) (k : Option (α × Bool)) :
    ∃ k', IsPath σ k (readFrom σ n k) k' ∧
      ((readFrom σ n k).length = n ∨ nextEnd σ k' = none) := by
  induction n generalizing k with
  | zero => exact ⟨k, rfl, .inl rfl⟩
  | succ n ih =>
    cases h : nextEnd σ k with
    | none => exact ⟨k, by simp [readFrom, h, IsPath], .inr h⟩
    | some v =>
      obtain ⟨k', hp, hk⟩ := ih (some (flipLetter v))
      exact ⟨k', by simp [readFrom, h, IsPath, hp], hk.imp_left fun e => by simp [readFrom, h, e]⟩

theorem IsPath.end_eq {a : α × Bool} {k k' : Option (α × Bool)}
    (h : IsPath σ k (u ++ [a]) k') : k' = some (flipLetter a) := by
  obtain ⟨m, -, -, hm⟩ := isPath_append_iff.1 h
  exact (show some (flipLetter a) = k' from hm).symm

theorem IsPath.subset {k k' : Option (α × Bool)} (h : IsPath σ k u k') : u ⊆ σ := by
  induction u generalizing k with
  | nil => simp
  | cons v u ih => exact List.cons_subset.2 ⟨mem_of_nextEnd h.1, ih h.2⟩

/-- The walk from the first corner reads no end twice. -/
theorem IsPath.nodup (hn : σ.Nodup) {k' : Option (α × Bool)} (h : IsPath σ none u k') :
    u.Nodup := by
  induction u using List.reverseRecOn generalizing k' with
  | nil => exact List.nodup_nil
  | append_singleton u v ih =>
    obtain ⟨m, hu, hv, -⟩ := isPath_append_iff.1 h
    have hnu := ih hu
    refine List.nodup_append.2 ⟨hnu, List.nodup_singleton v, fun a ha b hb e => ?_⟩
    obtain rfl : v = a := (List.mem_singleton.1 hb ▸ e).symm
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
    obtain ⟨m₁, hA, hm₁, hB⟩ := isPath_append_iff.1 hu
    obtain rfl := nextEnd_injective hn hm₁ hv
    obtain ⟨B', b, hB'⟩ := (List.eq_nil_or_concat' (v :: B)).resolve_left (by simp)
    rw [hB', ← List.append_assoc] at hu
    have hm := hu.end_eq
    rcases List.eq_nil_or_concat' A with rfl | ⟨A', a, rfl⟩
    · simp [(show none = m₁ from hA).symm] at hm
    · rw [hA.end_eq, Option.some.injEq] at hm
      refine (List.nodup_append.1 hnu).2.2 a (by simp) b ?_ (flipLetter_injective hm)
      rw [hB']
      simp

/-- The walk reads the word and leaves. -/
theorem exists_isPath_word (hn : σ.Nodup) :
    ∃ k, IsPath σ none (word σ) k ∧ nextEnd σ k = none := by
  obtain ⟨k, hp, hk⟩ := isPath_readFrom (σ := σ) (σ.length + 1) none
  refine ⟨k, hp, hk.resolve_left fun e => ?_⟩
  have := ((hp.nodup hn).subperm hp.subset).length_le
  omega

theorem IsFace.word_eq (h : IsFace σ w) : word σ = w := by
  obtain ⟨k, hp, hk⟩ := exists_isPath_word h.nodup
  obtain ⟨k', hp', hk'⟩ := h.path
  exact (hp.unique hk hp' hk').1

/-- A pattern has one face exactly when its word reads all ends. -/
theorem isFace_iff :
    IsFace σ (word σ) ↔ σ.Nodup ∧ (∀ l ∈ σ, flipLetter l ∈ σ) ∧ (word σ).Perm σ :=
  ⟨fun h => ⟨h.nodup, h.flip_mem, h.perm⟩,
    fun h => ⟨h.1, h.2.1, h.2.2, exists_isPath_word h.1⟩⟩

/-- A list without repetitions is given by its first element and the successors. -/
theorem eq_of_nextEnd_eq (hσ : σ.Nodup) (hτ : τ.Nodup) (hm : ∀ x, x ∈ σ ↔ x ∈ τ)
    (h₀ : nextEnd σ none = nextEnd τ none)
    (h : ∀ l ∈ σ, nextEnd σ (some l) = nextEnd τ (some l)) : σ = τ := by
  induction σ generalizing τ with
  | nil => exact (List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (hm x).2 hx).symm
  | cons a σ ih =>
    obtain ⟨τ', rfl⟩ : ∃ τ', τ = a :: τ' := nextEnd_none_eq_some_iff.1 h₀.symm
    rw [List.nodup_cons] at hσ hτ
    have key : ∀ (u : List (α × Bool)) (l : α × Bool), l ≠ a →
        nextEnd (a :: u) (some l) = nextEnd u (some l) := fun u l hl => by
      simp [nextEnd, List.idxOf_cons_ne _ hl.symm]
    congr 1
    refine ih hσ.2 hτ.2 (fun x => ?_) ?_ fun l hl => ?_
    · have := hm x
      by_cases hx : x = a
      · subst hx
        simp [hσ.1, hτ.1]
      · simpa [hx] using this
    · simpa [nextEnd, List.head?_eq_getElem?] using h a List.mem_cons_self
    · have hla : l ≠ a := fun e => hσ.1 (e ▸ hl)
      have := h l (List.mem_cons_of_mem a hl)
      rwa [key σ l hla, key τ' l hla] at this

/-- The successor of an end is the letter read after the inverse end. -/
theorem IsFace.nextEnd_eq_head (h : IsFace σ w) {A B : List (α × Bool)} {l : α × Bool}
    (e : w = A ++ flipLetter l :: B) : nextEnd σ (some l) = B.head? := by
  obtain ⟨k, hp, hk⟩ := h.path
  subst e
  obtain ⟨m, -, -, hB⟩ := isPath_append_iff.1 hp
  rw [flipLetter_flipLetter] at hB
  cases B with
  | nil =>
    rw [show some l = k from hB]
    exact hk
  | cons b B => exact hB.1

/-- **The word determines the pattern.** -/
theorem IsFace.pattern_unique (h : IsFace σ w) (h' : IsFace τ w) : σ = τ := by
  refine eq_of_nextEnd_eq h.nodup h'.nodup (fun x => h.perm.mem_iff.symm.trans h'.perm.mem_iff) ?_
    fun l hl => ?_
  · obtain ⟨k, hp, hk⟩ := h.path
    obtain ⟨k', hp', hk'⟩ := h'.path
    cases w with
    | nil =>
      cases (show none = k from hp)
      cases (show none = k' from hp')
      exact hk.trans hk'.symm
    | cons v w => rw [hp.1, hp'.1]
  · obtain ⟨A, B, e⟩ := List.append_of_mem (h.perm.mem_iff.2 (h.flip_mem l hl))
    rw [h.nextEnd_eq_head e, h'.nextEnd_eq_head e]

end FreeGroup.ChordPattern
