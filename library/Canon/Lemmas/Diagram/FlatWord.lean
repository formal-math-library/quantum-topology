import Mathlib.Data.List.Induction
import Mathlib.Tactic.Tauto

/-!
# Flat diagrams without ends reduce by interchanges, zigzags and bubbles

A crossingless diagram in general position for the height is a word of maxima and minima at places
of the row of strands, listed from the bottom up: `(true, i)` joins the strands at the places `i`
and `i + 1`, `(false, i)` creates two strands there. The lowest maximum of a word without ends
can be moved down past minima until it meets one that shares a strand with it, where it forms
either a zigzag or a circle. So a property of such words holds for all of them once it holds for
the empty word, survives exchanges of heights and the insertion of zigzags, and passes to words
with one more circle.

## Main results

* `Diagram.FlatWord.induction_on_closed`
-/

namespace Diagram.FlatWord

/-- The word `w` leads from `k` strands at the bottom to `k'` strands at the top. -/
def IsPath : ℕ → List (Bool × ℕ) → ℕ → Prop
  | k, [], k' => k = k'
  | k, (true, i) :: w, k' => i + 2 ≤ k ∧ IsPath (k - 2) w k'
  | k, (false, i) :: w, k' => i ≤ k ∧ IsPath (k + 2) w k'

/-- A word composed of two passes through the number of strands in between. -/
theorem isPath_append : ∀ {A C : List (Bool × ℕ)} {k k' : ℕ},
    IsPath k (A ++ C) k' ↔ ∃ m, IsPath k A m ∧ IsPath m C k'
  | [], C, k, k' => by simp [IsPath]
  | (true, i) :: A, C, k, k' => by
    simp only [List.cons_append, IsPath, isPath_append, and_assoc, exists_and_left]
  | (false, i) :: A, C, k, k' => by
    simp only [List.cons_append, IsPath, isPath_append, and_assoc, exists_and_left]

/-- Replacing the middle of a word by one with the same numbers of strands gives a word. -/
theorem isPath_replace {A M M' C : List (Bool × ℕ)} {k k' : ℕ} (h : IsPath k (A ++ (M ++ C)) k')
    (hM : ∀ m m', IsPath m M m' → IsPath m M' m') : IsPath k (A ++ (M' ++ C)) k' := by
  simp only [isPath_append] at h ⊢
  obtain ⟨m, hA, m', hM', hC⟩ := h
  exact ⟨m, hA, m', hM m m' hM', hC⟩

/-- **Induction over flat diagrams without ends.** A property holds for all of them if it holds
for the empty word, it passes from a word to those made of it by an exchange of the heights of a
maximum and a minimum side by side, by the insertion of a zigzag, and by the insertion of a
circle. -/
theorem induction_on_closed {P : List (Bool × ℕ) → Prop} (nil : P [])
    (exchange : ∀ (A C : List (Bool × ℕ)) (i j : ℕ), IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0
      → P (A ++ ([(true, i), (false, j)] ++ C)) →
        (j ≤ i → IsPath 0 (A ++ ([(false, j), (true, i + 2)] ++ C)) 0 →
            P (A ++ ([(false, j), (true, i + 2)] ++ C))) ∧
          (i ≤ j → IsPath 0 (A ++ ([(false, j + 2), (true, i)] ++ C)) 0 →
            P (A ++ ([(false, j + 2), (true, i)] ++ C))))
    (zigzag : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 → P (A ++ C) →
      (IsPath 0 (A ++ ([(false, j), (true, j + 1)] ++ C)) 0 →
          P (A ++ ([(false, j), (true, j + 1)] ++ C))) ∧
        (IsPath 0 (A ++ ([(false, j + 1), (true, j)] ++ C)) 0 →
          P (A ++ ([(false, j + 1), (true, j)] ++ C))))
    (circle : ∀ (A C : List (Bool × ℕ)) (j : ℕ), IsPath 0 (A ++ C) 0 → P (A ++ C) →
      IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0 → P (A ++ ([(false, j), (true, j)] ++ C)))
    {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) : P w := by
  suffices key : ∀ n (w : List (Bool × ℕ)), w.length ≤ n → IsPath 0 w 0 → P w from
    key _ w (Nat.le_refl _) hw
  intro n
  induction n with
  | zero => intro w hl _; rwa [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)]
  | succ n ih =>
    have moved : ∀ (A : List (Bool × ℕ)), (∀ x ∈ A, x.1 = false) → ∀ (i : ℕ) C,
        (A ++ (true, i) :: C).length ≤ n + 1 → IsPath 0 (A ++ (true, i) :: C) 0 →
          P (A ++ (true, i) :: C) := by
      intro A
      induction A using List.reverseRecOn with
      | nil => intro _ i C _ h; simp [IsPath] at h
      | append_singleton A b ihA =>
        intro hA i C hl h
        obtain ⟨b₁, j⟩ := b
        obtain rfl : b₁ = false := hA (b₁, j) (by simp)
        have e : A ++ [(false, j)] ++ (true, i) :: C = A ++ ([(false, j), (true, i)] ++ C) := by simp
        have hA' : ∀ x ∈ A, x.1 = false := fun x hx => hA x (by simp [hx])
        rw [e] at hl h ⊢
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        have hmid : ∀ m m', IsPath m [(false, j), (true, i)] m' → IsPath m [] m' := by
          intro m m' h'
          simp only [IsPath] at h' ⊢
          omega
        have hshort : P (A ++ C) :=
          ih (A ++ C) (by simp; omega) (by simpa using isPath_replace (M' := []) h hmid)
        have hpath : IsPath 0 (A ++ C) 0 := by simpa using isPath_replace (M' := []) h hmid
        by_cases hij : i = j
        · exact hij ▸ circle A C j hpath hshort (hij ▸ h)
        by_cases hij₁ : i = j + 1
        · subst hij₁
          exact (zigzag A C j hpath hshort).1 h
        by_cases hij₂ : j = i + 1
        · subst hij₂
          exact (zigzag A C i hpath hshort).2 h
        -- otherwise the maximum moves down past the minimum
        rcases Nat.lt_or_ge j i with hlt | hge
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
          have h' := isPath_replace (M' := [(true, i'), (false, j)]) h fun m m' hm => by
            simp only [IsPath] at hm ⊢
            omega
          refine (exchange A C i' j h' ?_).1 (by omega) h
          simpa using ihA hA' i' ((false, j) :: C) (by simp; omega) (by simpa using h')
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
          have h' := isPath_replace (M' := [(true, i), (false, j')]) h fun m m' hm => by
            simp only [IsPath] at hm ⊢
            omega
          refine (exchange A C i j' h' ?_).2 (by omega) h
          simpa using ihA hA' i ((false, j') :: C) (by simp; omega) (by simpa using h')
    intro w hl h
    by_cases hcap : ∃ x ∈ w, x.1 = true
    · -- the word splits at its lowest maximum
      have hsplit : ∀ w : List (Bool × ℕ), (∃ x ∈ w, x.1 = true) →
          ∃ A i C, w = A ++ (true, i) :: C ∧ ∀ x ∈ A, x.1 = false := by
        intro w
        induction w with
        | nil => simp
        | cons a w ihw =>
          obtain ⟨a₁, i⟩ := a
          intro h
          cases a₁
          · obtain ⟨A, i', C, rfl, hA⟩ := ihw (by simpa using h)
            exact ⟨(false, i) :: A, i', C, rfl, by simpa using hA⟩
          · exact ⟨[], i, w, rfl, by simp⟩
      obtain ⟨A, i, C, rfl, hA⟩ := hsplit w hcap
      exact moved A hA i C hl h
    · -- a word of minima only, with no strands at the top, is empty
      have hgrow : ∀ (w : List (Bool × ℕ)) (k k' : ℕ), (¬∃ x ∈ w, x.1 = true) → IsPath k w k' →
          k + 2 * w.length = k' := by
        intro w
        induction w with
        | nil => intro k k' _ h; simpa [IsPath] using h
        | cons a w ihw =>
          obtain ⟨a₁, i⟩ := a
          cases a₁
          · intro k k' hn h
            have := ihw (k + 2) k' (by simpa using hn) h.2
            simp only [List.length_cons]
            omega
          · intro k k' hn
            exact absurd ⟨_, List.mem_cons_self, rfl⟩ hn
      have := hgrow w 0 0 hcap h
      rwa [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]

end Diagram.FlatWord
