/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Turning

/-!
# The run of a word

The flips of a word are those of its first letter followed by those of the other letters with the
slits and the triangles renamed by the first one.  An excursion makes a letter and then its inverse;
it leaves the names as they are, so that it contributes the flips of its first letter themselves.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.wordFlips`, `wordIndex`: the flips of a word and the
  renumbering of the triangles it makes.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.excursion`: letters forth and back.

## Main results

* `runs_wordFlips`: the flips are a run.
* `after_wordFlips`: the closing.
* `mem_wordFlips_excursion`: the first letters of an excursion keep their flips.
-/

open Function
open Braid.BraidGroup (adjSwap)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (Vertex rename centres)

variable {n : ℕ}

theorem rename_one : rename (1 : Equiv.Perm (Fin n)) = id := by
  funext v
  cases v <;> rfl

theorem rename_mul (σ τ : Equiv.Perm (Fin n)) : rename (σ * τ) = rename σ ∘ rename τ := by
  funext v
  cases v <;> rfl

theorem rename_adjSwap_rename (i : Fin (n - 1)) :
    rename (adjSwap n i) ∘ rename (adjSwap n i) = id := by
  rw [← rename_mul, adjSwap, Equiv.swap_mul_self, rename_one]

/-- The flips of a word. -/
def wordFlips : List (Fin (n - 1) × Bool) → List (Flip (Vertex n) (4 * (n + 1)))
  | [] => []
  | a :: w => letterFlips a ++
      (wordFlips w).map (Flip.map (rename (adjSwap n a.1)) (closeIndex a).symm)

/-- The renumbering of the triangles by a word. -/
def wordIndex : List (Fin (n - 1) × Bool) → Equiv.Perm (Fin (4 * (n + 1)))
  | [] => 1
  | a :: w => wordIndex w * closeIndex a

theorem pair_ne_of_mem_letterFlips {a : Fin (n - 1) × Bool} {f : Flip (Vertex n) (4 * (n + 1))}
    (hf : f ∈ letterFlips a) : f.pair false ≠ f.pair true := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  exact (valid_letterFlips a hk).pair_ne

theorem pair_ne_of_mem_wordFlips : ∀ {w : List (Fin (n - 1) × Bool)}
    {f : Flip (Vertex n) (4 * (n + 1))}, f ∈ wordFlips w → f.pair false ≠ f.pair true
  | [], _, h => absurd h List.not_mem_nil
  | a :: w, f, h => by
    rcases List.mem_append.1 h with h | h
    · exact pair_ne_of_mem_letterFlips h
    · obtain ⟨f', hf', rfl⟩ := List.mem_map.1 h
      exact fun e => pair_ne_of_mem_wordFlips hf' ((closeIndex a).symm.injective e)

/-- The row after a letter, with the names of the tail. -/
theorem after_letterFlips_symm (a : Fin (n - 1) × Bool) (x : Fin (4 * (n + 1))) :
    after (rowTable n) (letterFlips a) ((closeIndex a).symm x) =
      renameTri (rename (adjSwap n a.1)) (rowTable n x) := by
  conv_rhs => rw [← (closeIndex a).apply_symm_apply x, ← after_letterFlips]
  simp only [renameTri, ← comp_assoc, rename_adjSwap_rename, id_comp]

/-- **After a word the triangles are the row**, with the slits renamed by its permutation. -/
theorem after_wordFlips : ∀ (w : List (Fin (n - 1) × Bool)) (x : Fin (4 * (n + 1))),
    renameTri (rename (Braid.strandPerm w)) (after (rowTable n) (wordFlips w) x) =
      rowTable n (wordIndex w x)
  | [], x => by simp [wordFlips, wordIndex, Braid.strandPerm_nil, rename_one, renameTri]
  | a :: w, x => by
    obtain ⟨h, -⟩ := after_map (g := rename (adjSwap n a.1)) (closeIndex a).symm.injective
      (wordFlips w) (fun f hf => pair_ne_of_mem_wordFlips hf) (rowTable n)
      (after (rowTable n) (letterFlips a)) (after_letterFlips_symm a)
    rw [wordFlips, after_append, ← (closeIndex a).symm_apply_apply x, h, wordIndex,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply, ← after_wordFlips w, Braid.strandPerm_cons,
      rename_mul]
    simp only [renameTri, comp_assoc, ← comp_assoc (rename (adjSwap n a.1)),
      rename_adjSwap_rename, id_comp]

/-- **The flips of a word are a run.** -/
theorem runs_wordFlips : ∀ w : List (Fin (n - 1) × Bool),
    Runs (centres w) 0 (rowTable n) (wordFlips w) w.length
  | [] => by
    refine .rest (by simp) fun t _ => ?_
    show Model.Triangulates _ _
    rw [show centres [] t = slots n from funext fun k => Braid.strand_nil k t,
      funext (anticlockwise_rowTable n)]
    exact triangulates_rowStage n
  | a :: w => by
    have h₁ : Runs (centres (a :: w)) 0 (rowTable n) (letterFlips a) 1 :=
      (runs_letterFlips a).congr fun t ht =>
        funext fun k => (Braid.strand_cons_of_le a w k ht.2).symm
    have h₂ : Runs (centres (a :: w)) (0 + 1) (after (rowTable n) (letterFlips a))
        ((wordFlips w).map (Flip.map (rename (adjSwap n a.1)) (closeIndex a).symm))
        ((w.length : ℝ) + 1) := by
      refine (runs_wordFlips w).transform (τ := fun t => t + 1) (fun x y h => by dsimp only; linarith)
        (Model.rename_injective _) (closeIndex a).symm.bijective (fun t ht S S' hS hst => ?_)
        (fun x y _ t ht => ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩)
        (after_letterFlips_symm a)
      show Model.Triangulates _ _
      have hc : centres w t = centres (a :: w) (t + 1) ∘ adjSwap n a.1 := funext fun k => by
        rw [comp_apply, centres, centres, Braid.strand_cons_of_one_le a w _ (by linarith [ht.1]),
          adjSwap, Equiv.swap_apply_self, add_sub_cancel_right]
      rw [IsStage, hc] at hst
      convert hst.rename (adjSwap n a.1) (closeIndex a) using 1
      funext x
      rw [← (closeIndex a).symm_apply_apply x, hS, anticlockwise_renameTri,
        Equiv.apply_symm_apply]
    rw [zero_add] at h₂
    rw [wordFlips, List.length_cons, Nat.cast_succ]
    exact h₁.append h₂

/-! ### Excursions -/

/-- Letters, each followed by its inverse. -/
def excursion (l : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  l.flatMap fun a => [a, (a.1, !a.2)]

theorem excursion_cons (a : Fin (n - 1) × Bool) (l : List (Fin (n - 1) × Bool)) :
    excursion (a :: l) = a :: (a.1, !a.2) :: excursion l :=
  rfl

theorem strandPerm_excursion : ∀ l : List (Fin (n - 1) × Bool),
    Braid.strandPerm (excursion l) = 1
  | [] => Braid.strandPerm_nil
  | a :: l => by
    rw [excursion_cons, Braid.strandPerm_cons, Braid.strandPerm_cons, strandPerm_excursion l,
      one_mul, adjSwap, Equiv.swap_mul_self]

/-- The inverse letter undoes the renumbering. -/
theorem closeIndex_not (a : Fin (n - 1) × Bool) :
    closeIndex (a.1, !a.2) = (closeIndex a).symm := by
  have hs : turnPlace (!a.2) = (turnPlace a.2).symm := by cases a.2 <;> rfl
  refine Equiv.ext fun x => ((closeIndex a).symm_apply_eq.2 ?_).symm
  by_cases hx : x ∈ Set.range (place a.1)
  · obtain ⟨j, rfl⟩ := hx
    simp only [closeIndex, Equiv.Perm.viaFintypeEmbedding_apply_image, hs, Equiv.apply_symm_apply]
  · simp only [closeIndex, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hx]

/-- **An excursion before a word only adds flips.** -/
theorem wordFlips_excursion (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    wordFlips (a :: (a.1, !a.2) :: w) = letterFlips a ++
      (letterFlips (a.1, !a.2)).map (Flip.map (rename (adjSwap n a.1)) (closeIndex a).symm) ++
        wordFlips w := by
  rw [wordFlips, wordFlips, List.map_append, ← List.append_assoc, List.map_map]
  refine congrArg _ ((List.map_congr_left fun f _ => ?_).trans (List.map_id _))
  simp only [comp_apply, Flip.map, ← comp_assoc, rename_adjSwap_rename, id_comp, closeIndex_not,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

/-- **The first letters of an excursion keep their flips.** -/
theorem mem_wordFlips_excursion : ∀ {l : List (Fin (n - 1) × Bool)} (w : List (Fin (n - 1) × Bool))
    {a : Fin (n - 1) × Bool}, a ∈ l → ∀ {f}, f ∈ letterFlips a →
      f ∈ wordFlips (excursion l ++ w)
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | c :: l, w, a, h, f, hf => by
    rw [excursion_cons, List.cons_append, List.cons_append, wordFlips_excursion]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ (List.mem_append_left _ hf)
    · exact List.mem_append_right _ (mem_wordFlips_excursion w h hf)

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
