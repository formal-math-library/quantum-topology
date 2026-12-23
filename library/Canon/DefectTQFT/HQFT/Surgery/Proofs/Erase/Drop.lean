/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.Geometric

/-!
# Dropping strands from a braid word

Some strands of a braid word are kept, told by the slots in which they are at the top.  The
letters that exchange two kept strands, renumbered by the kept slots to their left, make the word
of the kept strands.

## Main definitions

* `ShortProofs.SurgeryHQFT.slotRank K j`: the number of kept slots below `j`.
* `ShortProofs.SurgeryHQFT.dropWord n' w K`: the word of the kept strands.

## Main results

* `ShortProofs.SurgeryHQFT.strandPerm_dropWord`: its permutation.
-/

open Finset Braid

namespace ShortProofs.SurgeryHQFT

variable {n n' : ℕ}

/-- The number of kept slots below `j`. -/
def slotRank (K : Fin n → Bool) (j : ℕ) : ℕ :=
  #{i : Fin n | K i ∧ i.val < j}

/-- The word of the kept strands among `n'` slots: the letters at two kept strands, renumbered. -/
def dropWord (n' : ℕ) : List (Fin (n - 1) × Bool) → (Fin n → Bool) → List (Fin (n' - 1) × Bool)
  | [], _ => []
  | a :: w, K =>
    let rest := dropWord n' w (K ∘ BraidGroup.adjSwap n a.1)
    if h : slotRank K a.1 < n' - 1 then
      if K ⟨a.1, by omega⟩ ∧ K ⟨a.1 + 1, by omega⟩ then (⟨slotRank K a.1, h⟩, a.2) :: rest
      else rest
    else rest

variable (K : Fin n → Bool)

/-- Below the first slot none is kept. -/
theorem slotRank_zero : slotRank K 0 = 0 := by simp [slotRank]

/-- Past a slot the rank grows by one if it is kept. -/
theorem slotRank_succ (i : Fin n) :
    slotRank K (i + 1) = slotRank K i + if K i then 1 else 0 := by
  have h : ({j : Fin n | K j ∧ j.val < i.val + 1} : Finset (Fin n)) =
      if K i then insert i ({j : Fin n | K j ∧ j.val < i.val} : Finset (Fin n))
      else ({j : Fin n | K j ∧ j.val < i.val} : Finset (Fin n)) := by
    ext j
    by_cases hj : j = i
    · subst hj; split <;> simp [*]
    · have := Fin.val_ne_iff.2 hj
      split <;> simp [*] <;> omega
  rw [slotRank, slotRank, h]
  split <;> simp

/-- The rank is monotone. -/
theorem slotRank_mono : Monotone (slotRank K) := fun _ _ h =>
  card_le_card fun _ hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le h⟩

variable {K}

/-- A kept slot has a rank below those of the slots after it. -/
theorem slotRank_lt {i : Fin n} (hi : K i) {j : ℕ} (hj : i.val < j) :
    slotRank K i < slotRank K j :=
  lt_of_lt_of_le (by rw [slotRank_succ, if_pos hi]; omega) (slotRank_mono K hj)

/-- Kept slots are told apart by their ranks. -/
theorem eq_of_slotRank_eq {i j : Fin n} (hi : K i) (hj : K j) (h : slotRank K i = slotRank K j) :
    i = j := by
  rcases lt_trichotomy i.val j.val with h' | h' | h'
  · exact absurd h (slotRank_lt hi h').ne
  · exact Fin.ext h'
  · exact absurd h (slotRank_lt hj h').ne'

/-- Every rank is that of a kept slot. -/
theorem exists_kept_slotRank_eq {r : ℕ} (hr : r < slotRank K n) :
    ∃ i : Fin n, K i ∧ slotRank K i = r := by
  have key : ∀ m ≤ n, r < slotRank K m → ∃ i : Fin n, K i ∧ slotRank K i = r := by
    intro m
    induction m with
    | zero => intro _ h; rw [slotRank_zero] at h; omega
    | succ m ih =>
      intro hm h
      by_cases h' : r < slotRank K m
      · exact ih (by omega) h'
      · have h1 : slotRank K (m + 1) = slotRank K m + if K ⟨m, hm⟩ then 1 else 0 :=
          slotRank_succ K ⟨m, hm⟩
        split at h1
        · exact ⟨⟨m, hm⟩, by assumption, show slotRank K m = r by omega⟩
        · omega
  exact key n le_rfl hr

variable (K) (p : Fin (n - 1))

/-- An exchange of neighbours changes no rank but the one between them. -/
theorem slotRank_comp_adjSwap {j : ℕ} (hj : j ≠ p + 1) :
    slotRank (K ∘ BraidGroup.adjSwap n p) j = slotRank K j := by
  refine card_bij' (fun i _ => BraidGroup.adjSwap n p i) (fun i _ => BraidGroup.adjSwap n p i)
    (fun i hi => ?_) (fun i hi => ?_) (fun i _ => Equiv.swap_apply_self _ _ i)
    fun i _ => Equiv.swap_apply_self _ _ i
  all_goals
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hi ⊢
    obtain ⟨h1, h2⟩ := hi
    refine ⟨?_, ?_⟩
    · first
        | exact h1
        | exact (congrArg K (Equiv.swap_apply_self _ _ i)).trans h1
    · by_cases e : i.val = p
      · rw [adjSwap_val_left p e]; omega
      · by_cases e' : i.val = p + 1
        · rw [adjSwap_val_right p e']; omega
        · rw [adjSwap_val_other p e e']; exact h2

/-- An exchange of neighbours keeps the number of kept slots. -/
theorem slotRank_comp_adjSwap_top :
    slotRank (K ∘ BraidGroup.adjSwap n p) n = slotRank K n :=
  slotRank_comp_adjSwap K p (by omega)

variable {K p} (hn : slotRank K n = n') (b : Bool) (w : List (Fin (n - 1) × Bool))

include hn in
/-- Two kept neighbours have ranks below the number of kept slots. -/
theorem slotRank_lt_pred (hl : K ⟨p, by omega⟩) (hr : K ⟨p + 1, by omega⟩) :
    slotRank K p < n' - 1 := by
  have h1 := slotRank_succ K ⟨p, by omega⟩
  have h2 := slotRank_succ K ⟨p + 1, by omega⟩
  rw [if_pos hl] at h1
  rw [if_pos hr] at h2
  have h3 := slotRank_mono K (show p.val + 1 + 1 ≤ n by omega)
  simp only at h1 h2
  omega

/-- A letter at two kept strands is kept. -/
theorem dropWord_cons_of_kept (hn : slotRank K n = n') (hl : K ⟨p, by omega⟩)
    (hr : K ⟨p + 1, by omega⟩) :
    dropWord n' ((p, b) :: w) K = (⟨slotRank K p, slotRank_lt_pred hn hl hr⟩, b) ::
      dropWord n' w (K ∘ BraidGroup.adjSwap n p) := by
  simp [dropWord, slotRank_lt_pred hn hl hr, hl, hr]

/-- The other letters are dropped. -/
theorem dropWord_cons_of_dropped (h : ¬(K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩)) :
    dropWord n' ((p, b) :: w) K = dropWord n' w (K ∘ BraidGroup.adjSwap n p) := by
  simp [dropWord, h]

/-- An exchange of two kept strands exchanges their ranks. -/
theorem slotRank_adjSwap_of_kept (hl : K ⟨p, by omega⟩) (hr : K ⟨p + 1, by omega⟩)
    (q : Fin (n' - 1)) (hq : q.val = slotRank K p) {k : Fin n} (hk : K k) {i : Fin n'}
    (hi : i.val = slotRank K k) :
    (BraidGroup.adjSwap n' q i).val =
      slotRank (K ∘ BraidGroup.adjSwap n p) (BraidGroup.adjSwap n p k) := by
  have h1 := slotRank_succ K ⟨p, by omega⟩
  have h2 := slotRank_succ (K ∘ BraidGroup.adjSwap n p) ⟨p, by omega⟩
  have hp0 := slotRank_comp_adjSwap K p (j := p) (by omega)
  have hKp : (K ∘ BraidGroup.adjSwap n p) ⟨p, by omega⟩ = K ⟨p + 1, by omega⟩ := by
    simp [BraidGroup.adjSwap]
  simp only [hl, if_true] at h1
  simp only [hp0, hKp, hr, if_true] at h2
  by_cases e1 : k.val = p
  · rw [adjSwap_val_left q (by rw [hi, e1, hq]), adjSwap_val_left p e1, h2, hq]
  · by_cases e2 : k.val = p + 1
    · rw [adjSwap_val_right q (by rw [hi, e2, h1, hq]), adjSwap_val_right p e2, hp0, hq]
    · have hkp : slotRank K k ≠ slotRank K p := fun e =>
        e1 (congrArg Fin.val (eq_of_slotRank_eq (j := ⟨p, by omega⟩) hk hl e))
      have hkp' : slotRank K k ≠ slotRank K p + 1 := fun e =>
        e2 (congrArg Fin.val
          (eq_of_slotRank_eq (j := ⟨p + 1, by omega⟩) hk hr (e.trans h1.symm)))
      rw [adjSwap_val_other q (by rw [hi, hq]; exact hkp) (by rw [hi, hq]; exact hkp'),
        adjSwap_val_other p e1 e2, hi, slotRank_comp_adjSwap K p (by omega)]

/-- An exchange with a dropped strand keeps the rank of a kept one. -/
theorem slotRank_adjSwap_of_dropped (h : ¬(K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩))
    {k : Fin n} (hk : K k) :
    slotRank (K ∘ BraidGroup.adjSwap n p) (BraidGroup.adjSwap n p k) = slotRank K k := by
  have h1 := slotRank_succ K ⟨p, by omega⟩
  have h2 := slotRank_succ (K ∘ BraidGroup.adjSwap n p) ⟨p, by omega⟩
  have hp0 := slotRank_comp_adjSwap K p (j := p) (by omega)
  have hKp : (K ∘ BraidGroup.adjSwap n p) ⟨p, by omega⟩ = K ⟨p + 1, by omega⟩ := by
    simp [BraidGroup.adjSwap]
  simp only [hp0, hKp] at h1 h2
  by_cases e1 : k.val = p
  · have hl : K ⟨p, by omega⟩ := by simpa [← e1] using hk
    have hr : K ⟨p + 1, by omega⟩ = false := by simpa [hl] using h
    rw [adjSwap_val_left p e1, e1, h2, hr]
    simp
  · by_cases e2 : k.val = p + 1
    · have hr : K ⟨p + 1, by omega⟩ := by simpa [← e2] using hk
      have hl : K ⟨p, by omega⟩ = false := by simpa [hr] using h
      rw [adjSwap_val_right p e2, e2, hp0, h1, hl]
      simp
    · rw [adjSwap_val_other p e1 e2, slotRank_comp_adjSwap K p (by omega)]

/-- **The permutation of the kept strands.** -/
theorem strandPerm_dropWord : ∀ (w : List (Fin (n - 1) × Bool)) (K : Fin n → Bool)
    (_ : slotRank K n = n') (k : Fin n) (_ : K k) (i : Fin n'), i.val = slotRank K k →
      (strandPerm (dropWord n' w K) i).val =
        slotRank (K ∘ (strandPerm w).symm) (strandPerm w k)
  | [], K, _, k, _, i, hi => by
    simpa [dropWord, strandPerm, Function.comp_def, Equiv.Perm.one_def] using hi
  | (p, b) :: w, K, hn, k, hk, i, hi => by
    have hk' : (K ∘ BraidGroup.adjSwap n p) (BraidGroup.adjSwap n p k) := by
      simp [BraidGroup.adjSwap, hk]
    have e : K ∘ (strandPerm ((p, b) :: w)).symm =
        (K ∘ BraidGroup.adjSwap n p) ∘ (strandPerm w).symm := by
      ext j
      simp [strandPerm_cons, BraidGroup.adjSwap, Equiv.Perm.mul_def]
    have ih := strandPerm_dropWord w _ ((slotRank_comp_adjSwap_top K p).trans hn) _ hk'
    rw [e, show strandPerm ((p, b) :: w) k = strandPerm w (BraidGroup.adjSwap n p k) by
      simp [strandPerm_cons]]
    by_cases h : K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩
    · rw [dropWord_cons_of_kept b w hn h.1 h.2, strandPerm_cons, Equiv.Perm.mul_apply]
      exact ih _ (slotRank_adjSwap_of_kept h.1 h.2 _ rfl hk hi)
    · rw [dropWord_cons_of_dropped b w h]
      exact ih i (hi.trans (slotRank_adjSwap_of_dropped (n' := n') h hk).symm)

end ShortProofs.SurgeryHQFT
