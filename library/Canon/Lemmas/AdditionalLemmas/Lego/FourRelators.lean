/-
The relators of the framed braid group with four strands.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.BlockWords

/-!
# Relators with four strands

A relator of the framed braid group with four strands is one of three neighbouring strands, or it says
that the half twists and twists of the first two strands commute with those of the last two.

## Main results

* `AdditionalLemmas.Lego.cases_of_mem_framedRelators`
-/

open Braid
open FreeGroup (of)

namespace AdditionalLemmas.Lego

/-- The transpositions of the first three of four strands. -/
theorem adjSwap_first : ∀ (i : Fin (4 - 1)) (j : Fin 4) (hi : (i : ℕ) ≤ 1) (hj : (j : ℕ) ≤ 2),
    BraidGroup.adjSwap 4 i j = (BraidGroup.adjSwap 3 ⟨i, by omega⟩ ⟨j, by omega⟩ : ℕ) := by
  decide

/-- The transpositions of the last three of four strands. -/
theorem adjSwap_last : ∀ (i : Fin (4 - 1)) (j : Fin 4), 1 ≤ (i : ℕ) → 1 ≤ (j : ℕ) →
    BraidGroup.adjSwap 4 i j =
      1 + (BraidGroup.adjSwap 3 ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ : ℕ) := by
  decide

/-- **The relators with four strands.** -/
theorem cases_of_mem_framedRelators {r : FreeGroup (Fin (4 - 1) ⊕ Fin 4)} (hr : r ∈ framedRelators 4) :
    (∃ (s : ℕ) (hs : s + 3 ≤ 4), ∃ r' ∈ framedRelators 3, r = blockWord hs r') ∨
      ∃ a b : Fin (2 - 1) ⊕ Fin 2, ∀ x y, x = blockWord (s := 0) (k := 4) (by norm_num) (of a) →
        y = blockWord (s := 2) (k := 4) (by norm_num) (of b) →
          r = x * y * (y * x)⁻¹ ∨ r = y * x * (x * y)⁻¹ := by
  rcases hr with (⟨_, ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
  · obtain ⟨rfl, rfl⟩ : i = ⟨0, by norm_num⟩ ∧ j = ⟨2, by norm_num⟩ := by
      simp only [Fin.ext_iff]
      omega
    exact .inr ⟨.inl 0, .inl 0, fun _ _ hx hy => .inl (by rw [hx, hy]; rfl)⟩
  · obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    obtain rfl : i + 1 = j := hij
    exact .inl ⟨i, by omega, _, .inl (.inl ⟨_, .inr ⟨0, 1, rfl, rfl⟩, rfl⟩), rfl⟩
  · by_cases h : (i : ℕ) ≤ 2 ∧ (j : ℕ) ≤ 2
    · refine .inl ⟨0, by norm_num, _, .inl (.inr ⟨⟨i, by omega⟩, ⟨j, by omega⟩, rfl⟩), ?_⟩
      simp [blockWord, blockLetter]
    by_cases h' : 1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ)
    · refine .inl ⟨1, by norm_num, _, .inl (.inr ⟨⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩, rfl⟩), ?_⟩
      simp [blockWord, blockLetter, h'.1, h'.2]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 3 ∨ i = 3 ∧ j = 0 := by
      simp only [Fin.ext_iff]
      omega
    · exact .inr ⟨.inr 0, .inr 1, fun _ _ hx hy => .inl (by rw [hx, hy]; rfl)⟩
    · exact .inr ⟨.inr 0, .inr 1, fun _ _ hx hy => .inr (by rw [hx, hy]; rfl)⟩
  · by_cases h : (i : ℕ) ≤ 1 ∧ (j : ℕ) ≤ 2
    · refine .inl ⟨0, by norm_num, _, .inr ⟨⟨i, by omega⟩, ⟨j, by omega⟩, rfl⟩, ?_⟩
      simp [blockWord, blockLetter, ← adjSwap_first i j h.1 h.2]
    by_cases h' : 1 ≤ (i : ℕ) ∧ 1 ≤ (j : ℕ)
    · refine .inl ⟨1, by norm_num, _, .inr ⟨⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩, rfl⟩, ?_⟩
      simp [blockWord, blockLetter, h'.1, h'.2, ← adjSwap_last i j h'.1 h'.2]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = ⟨0, by norm_num⟩ ∧ j = 3 ∨ i = ⟨2, by norm_num⟩ ∧ j = 0 := by
      simp only [Fin.ext_iff]
      omega
    · exact .inr ⟨.inl 0, .inr 1, fun _ _ hx hy => .inl (by rw [hx, hy]; rfl)⟩
    · exact .inr ⟨.inr 0, .inl 0, fun _ _ hx hy => .inr (by rw [hx, hy]; rfl)⟩

end AdditionalLemmas.Lego
