/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowLines

/-!
# A region in the sweep

The sweep of a row is, for every region before its last slot, that region between two words.

## Main results

* `FieldTheoryResults.Orbifold.exists_sweepWord_region`: the two words.
-/

universe u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u}

/-- The sweep is a region between two words. -/
theorem exists_sweepWord_region (T : C) : ∀ (b : ℕ) {g n : ℕ} (h : b + g < n) (sl : Fin n → C),
    ∃ pre post, sweepWord T sl = pre ++ (regionWord T (fun m : Fin g => sl ⟨b + m, by omega⟩) ++
      post) ∧ pre.length = 5 * b + 1 := by
  suffices key : ∀ (b : ℕ) {g n : ℕ} (h : b + g < n) (sl : Fin n → C),
      ∃ pre post, gapsWord T sl = pre ++ (regionWord T (fun m : Fin g => sl ⟨b + m, by omega⟩) ++
        post) ∧ pre.length = 5 * b from fun b g n h sl => by
    obtain ⟨pre, post, e, hl⟩ := key b h sl
    exact ⟨(0, (T, false)) :: pre, post, by rw [sweepWord, e]; rfl, by simp [hl]⟩
  intro b
  induction b with
  | zero =>
    intro g n h sl
    refine ⟨[], slotWord T (sl ⟨0 + g, by omega⟩) ++
      gapsWord T (fun j : Fin (n - (g + 1)) => sl ⟨j + (g + 1), by omega⟩), ?_, rfl⟩
    rw [gapsWord_region (X := T) (m := n - (g + 1)) (g := g)
      (show n - (g + 1) + (g + 1) = n by omega) sl,
      List.nil_append]
    simp only [zero_add]
  | succ b ih =>
    intro g n h sl
    match n, h, sl with
    | n + 1, h, sl =>
      obtain ⟨pre, post, e, hl⟩ := ih (g := g) (show b + g < n by omega) fun i => sl i.succ
      refine ⟨gapWord T ++ (slotWord T (sl 0) ++ pre), post, ?_, by simp [hl]; omega⟩
      have hs : gapsWord T sl = gapWord T ++ (slotWord T (sl 0) ++
          gapsWord T fun i => sl i.succ) := rfl
      rw [hs, e]
      simp only [List.append_assoc, Fin.succ_mk, Nat.add_right_comm b]

end FieldTheoryResults.Orbifold

end
