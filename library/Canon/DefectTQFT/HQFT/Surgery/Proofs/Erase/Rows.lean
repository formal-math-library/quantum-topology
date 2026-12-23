/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Drop
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.PresentationChains

/-!
# Rows without the dropped labels

A strand of degree `1` changes no label by passing over another, so the row at the top of a word
without its dropped labels is the top of the word of the kept strands over the kept part of its
bottom row.

## Main results

* `ShortProofs.SurgeryHQFT.wordRow_filter`: the kept rows.
* `ShortProofs.SurgeryHQFT.wordRow_map_labels`: rows in other names.
-/

open DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT Braid

universe w'

namespace ShortProofs.SurgeryHQFT

variable {G : Type w'} [Group G] {ι ι' : Type} {d : ι → G} {d' : ι' → G}

/-- A renaming of labels keeping the degrees commutes with a crossing. -/
theorem crossRow_map_labels (f : ι' → ι) (hd : ∀ a, d (f a) = d' a) :
    ∀ (i : ℕ) (e : Bool) (r : List (G × ι')),
      (crossRow d' i e r).map (Prod.map id f) = crossRow d i e (r.map (Prod.map id f))
  | 0, true, a :: b :: r => by simp [crossRow, strandDegree, hd]
  | 0, false, a :: b :: r => by simp [crossRow, strandDegree, hd]
  | i + 1, e, a :: r => by simp [crossRow, crossRow_map_labels f hd i e r]
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl
  | _ + 1, _, [] => rfl

/-- A renaming of labels keeping the degrees commutes with a word. -/
theorem wordRow_map_labels (f : ι' → ι) (hd : ∀ a, d (f a) = d' a) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι')),
      (wordRow d' w r).map (Prod.map id f) = wordRow d w (r.map (Prod.map id f))
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, wordRow, crossRow_map_labels f hd, wordRow_map_labels f hd w r]

variable (keep : ι → Bool) (hd : ∀ a, keep a = false → d a = 1)

include hd in
/-- The kept labels above a crossing are those below it, crossed if both strands are kept. -/
theorem filter_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)) (h : i + 1 < r.length),
    (crossRow d i e r).filter (fun b => keep b.2) =
      if keep (r[i]'(by omega)).2 ∧ keep r[i + 1].2 then
        crossRow d ((r.take i).countP fun b => keep b.2) e (r.filter fun b => keep b.2)
      else r.filter fun b => keep b.2
  | 0, e, a :: b :: r, _ => by
    have hdrop : ∀ c : G × ι, keep c.2 = false → strandDegree d c = 1 := fun c hc => by
      simp [strandDegree, hd _ hc]
    cases ha : keep a.2 <;> cases hb : keep b.2 <;> cases e <;>
      simp [crossRow, ha, hb, hdrop _]
  | i + 1, e, a :: r, h => by
    have ih := filter_crossRow i e r (by simpa using h)
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.countP_cons, crossRow,
      List.filter_cons, ih]
    by_cases hk : keep (r[i]'(by simp at h; omega)).2 ∧ keep (r[i + 1]'(by simpa using h)).2 <;>
      cases ha : keep a.2 <;> simp [hk, crossRow]

include hd in
/-- **The kept labels at the top of a word** are the top of the word of the kept strands over the
kept labels at the bottom. -/
theorem wordRow_filter {n n' : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι))
    (_ : r.length = n) (K : Fin n → Bool)
    (_ : ∀ i : Fin n, (wordRow d w r)[i.val]?.map (fun b => keep b.2) = some (K i))
    (_ : slotRank K n = n'),
    (wordRow d w r).filter (fun b => keep b.2) =
      wordRow d (dropWord n' w K) (r.filter fun b => keep b.2)
  | [], _, _, _, _, _ => rfl
  | (p, b) :: w, r, hr, K, hK, hn => by
    have hlen : (wordRow d w r).length = n := by rw [length_wordRow, hr]
    have hp : p.val + 1 < n := by omega
    have hK' : ∀ i : Fin n, (wordRow d w r)[i.val]?.map (fun b => keep b.2) =
        some ((K ∘ BraidGroup.adjSwap n p) i) := fun i => by
      have h := hK (BraidGroup.adjSwap n p i)
      have e := congrArg (Option.map keep)
        (getElem?_crossRow_snd (d := d) p b (wordRow d w r) (BraidGroup.adjSwap n p i).val
          (by rw [hlen]; exact hp))
      simp only [Option.map_map, Function.comp_def] at e
      rw [wordRow] at h
      rw [e, show Equiv.swap (p.val) (p.val + 1) (BraidGroup.adjSwap n p i).val = i.val by
        rw [Fin.val_injective.swap_apply (⟨p.val, by omega⟩ : Fin n) ⟨p.val + 1, hp⟩]
        exact congrArg Fin.val (Equiv.swap_apply_self _ _ i)] at h
      exact h
    have hn' := (slotRank_comp_adjSwap_top K p).trans hn
    have ih := wordRow_filter w r hr _ hK' hn'
    have hread : ∀ i : Fin n, keep ((wordRow d w r)[i.val]'(hlen.symm ▸ i.isLt)).2 =
        K (BraidGroup.adjSwap n p i) := fun i => by
      simpa [List.getElem?_eq_getElem (hlen.symm ▸ i.isLt : i.val < (wordRow d w r).length)]
        using hK' i
    have hrank : ((wordRow d w r).take p).countP (fun b => keep b.2) = slotRank K p := by
      rw [← slotRank_comp_adjSwap K p (j := p) (by omega)]
      have key : ∀ j, j ≤ p.val → slotRank (K ∘ BraidGroup.adjSwap n p) j =
          ((wordRow d w r).take j).countP fun b => keep b.2 := by
        intro j
        induction j with
        | zero => simp [slotRank_zero]
        | succ j ihj =>
          intro hj
          rw [slotRank_succ _ (⟨j, by omega⟩ : Fin n), ihj (by omega), List.take_add_one,
            List.getElem?_eq_getElem (by omega), Option.toList_some, List.countP_append,
            List.countP_singleton, hread ⟨j, by omega⟩]
          rfl
      exact (key p le_rfl).symm
    have h1 : keep ((wordRow d w r)[p.val]'(by omega)).2 = K ⟨p + 1, hp⟩ := by
      rw [hread ⟨p, by omega⟩]
      exact congrArg K (Equiv.swap_apply_left _ _)
    have h2 : keep ((wordRow d w r)[p.val + 1]'(by omega)).2 = K ⟨p, by omega⟩ := by
      rw [hread ⟨p + 1, hp⟩]
      exact congrArg K (Equiv.swap_apply_right _ _)
    rw [wordRow, filter_crossRow keep hd p b _ (by omega), h1, h2, hrank]
    by_cases h : K ⟨p, by omega⟩ ∧ K ⟨p + 1, by omega⟩
    · rw [if_pos ⟨h.2, h.1⟩, dropWord_cons_of_kept b w hn h.1 h.2, wordRow, ih]
    · rw [if_neg fun e => h ⟨e.2, e.1⟩, dropWord_cons_of_dropped b w h, ih]

end ShortProofs.SurgeryHQFT
