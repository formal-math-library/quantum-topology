/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingDegrees
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RowDegrees

/-!
# The window of two neighbouring slots of the row of triangles

The ten triangles about two neighbouring slots of the row have the degrees of the window of
their two blocks.  Degrees that are those of the crossed blocks there and the same outside are
those of the crossed row, with the same rim.

## Main definitions

* `DefectTQFT.BookPage.crossingTetra`: the tetrahedra of a crossing of two slots of the row.

## Main results

* `DefectTQFT.BookPage.IsEdgeDegree.isWindow`: the degrees are a window.
* `DefectTQFT.BookPage.IsEdgeDegree.windowIndex_eq`: those of the ten triangles.
* `DefectTQFT.BookPage.IsEdgeDegree.rowOf_cross`: the crossed row.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

open SurgeryHQFT.OpenBook.Stages (Index windowIndex column column_windowIndex)
open Braid.BraidGroup (adjSwap)

variable {G : Type w'} [Group G] {ι : Type} {n : ℕ} {d : ι → G} {lab : Fin n → ι}
  {D : Index n → Fin 3 → Fin 3 → G}

/-- The slot at the left of the crossing at `i`. -/
abbrev slotBefore (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The slot at the right of the crossing at `i`. -/
abbrev slotAfter (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

variable (d lab D) in
/-- The tetrahedra of the crossing of the slots `i` and `i + 1` of a row. -/
def crossingTetra (i : Fin (n - 1)) : Fin 9 → Tetra G :=
  crossTetra d (D (.inr (.inl ((slotBefore i).castSucc, false))) 0 2)
    (D (.inr (.inl ((slotBefore i).castSucc, true))) 1 2)
    (blockOf lab D (slotBefore i)) (blockOf lab D (slotAfter i))
    (D (.inr (.inl ((slotAfter i).succ, false))) 1 2)
    (D (.inr (.inl ((slotAfter i).succ, false))) 0 1)
    (D (.inr (.inl ((slotAfter i).succ, true))) 0 2)

variable (h : IsEdgeDegree d lab D) (i : Fin (n - 1))

include h

/-- **The two blocks and the gaps round them are a window.** -/
theorem IsEdgeDegree.isWindow :
    IsWindow d (D (.inr (.inl ((slotBefore i).castSucc, false))) 0 2)
      (D (.inr (.inl ((slotBefore i).castSucc, true))) 1 2)
      (blockOf lab D (slotBefore i)) (blockOf lab D (slotAfter i))
      (D (.inr (.inl ((slotAfter i).succ, false))) 1 2)
      (D (.inr (.inl ((slotAfter i).succ, false))) 0 1)
      (D (.inr (.inl ((slotAfter i).succ, true))) 0 2) where
  left_leg := by rw [h.trans, h.gap_leg]; rfl
  left_top := by rw [← h.gap_top, h.trans, h.gap_mid]; rfl
  left_slot := by
    show D _ 0 2 = _
    rw [h.trans, h.upper]
    rfl
  middle_leg := by
    rw [← h.gap_succ (slotBefore i), show (slotBefore i).succ = (slotAfter i).castSucc from rfl,
      h.trans, h.gap_leg]
    rfl
  middle_top := by
    rw [← h.gap_top, h.trans, h.gap_mid, ← h.gap_behind (slotBefore i)]
    rfl
  right_slot := by
    show D _ 0 2 = _
    rw [h.trans, h.upper]
    rfl
  right_leg := by rw [← h.gap_succ, h.trans]
  right_top := by rw [h.trans, h.gap_mid, h.gap_behind]

/-- **The degrees of the ten triangles** of the crossing at `i`. -/
theorem IsEdgeDegree.windowIndex_eq (j : Fin 10) (p l : Fin 3) (hpl : p < l) :
    D (windowIndex i j) p l = windowDegree d (D (.inr (.inl ((slotBefore i).castSucc, false))) 0 2)
      (D (.inr (.inl ((slotBefore i).castSucc, true))) 1 2)
      (blockOf lab D (slotBefore i)) (blockOf lab D (slotAfter i))
      (D (.inr (.inl ((slotAfter i).succ, false))) 1 2)
      (D (.inr (.inl ((slotAfter i).succ, false))) 0 1)
      (D (.inr (.inl ((slotAfter i).succ, true))) 0 2) j p l := by
  fin_cases j <;> fin_cases p <;> fin_cases l <;> first
    | exact absurd hpl (by decide)
    | rfl
    | exact h.gap_leg (slotBefore i)
    | exact h.gap_leg (slotAfter i)
    | exact h.gap_top (slotBefore i)
    | exact h.gap_top (slotAfter i)
    | exact h.gap_succ (slotBefore i)
    | exact h.gap_succ (slotAfter i)
    | exact h.gap_behind (slotBefore i)
    | exact h.gap_behind (slotAfter i)
    | exact h.gap_mid _
    | exact h.lower _
    | exact h.upper _
    | exact h.slot_leg _

omit h in
/-- The slots of a crossed row. -/
theorem getElem?_crossBlocks (last bg : G) : ∀ (i : ℕ) (l : List (Block G ι)) (hi : i + 1 < l.length)
    (k : ℕ), (crossBlocks d i l last bg).1[k]? =
      if k = i then some (crossLeft d l[i] l[i + 1])
      else if k = i + 1 then some (crossRight d l[i] l[i + 1])
      else if k = i + 2 then l[k]?.map fun s => { s with gap := crossNext l[i] s.leg }
      else l[k]?
  | 0, [a, b], _, k => by
    rcases k with _ | _ | _ | k <;> simp [crossBlocks]
  | 0, a :: b :: s :: l, _, k => by
    rcases k with _ | _ | _ | k <;> simp [crossBlocks]
  | i + 1, s :: l, hi, k => by
    rcases k with _ | k
    · simp [crossBlocks]
    · simp [crossBlocks, getElem?_crossBlocks last bg i l (by simpa using hi) k]
  | 0, [], hi, _ => by simp at hi
  | 0, [_], hi, _ => by simp at hi
  | i + 1, [], hi, _ => by simp at hi

omit h in
/-- The edge across the last gap of a crossed row. -/
theorem snd_crossBlocks (last bg : G) : ∀ (i : ℕ) (l : List (Block G ι)) (hi : i + 1 < l.length),
    (crossBlocks d i l last bg).2 = if i + 2 = l.length then crossNext l[i] bg else last
  | 0, [a, b], _ => by simp [crossBlocks]
  | 0, a :: b :: s :: l, _ => by simp [crossBlocks]
  | i + 1, s :: l, hi => by
    simp [crossBlocks, snd_crossBlocks last bg i l (by simpa using hi)]
  | 0, [], hi => by simp at hi
  | 0, [_], hi => by simp at hi
  | i + 1, [], hi => by simp at hi

/-- **The crossed row.** -/
theorem IsEdgeDegree.rowOf_cross {lab' : Fin n → ι} {D' : Index n → Fin 3 → Fin 3 → G}
    (hlab : lab' = lab ∘ adjSwap n i)
    (hout : ∀ x, (∀ j, windowIndex i j ≠ x) → D' x = D x)
    (hwin : ∀ j p l, p < l → D' (windowIndex i j) p l =
      windowDegree d (D (.inr (.inl ((slotBefore i).castSucc, false))) 0 2)
        (D (.inr (.inl ((slotBefore i).castSucc, true))) 1 2)
        (crossLeft d (blockOf lab D (slotBefore i)) (blockOf lab D (slotAfter i)))
        (crossRight d (blockOf lab D (slotBefore i)) (blockOf lab D (slotAfter i)))
        (crossNext (blockOf lab D (slotBefore i))
          (D (.inr (.inl ((slotAfter i).succ, false))) 0 1))
        (D (.inr (.inl ((slotAfter i).succ, false))) 0 1)
        (D (.inr (.inl ((slotAfter i).succ, true))) 0 2) j p l) :
    rimOf D' = rimOf D ∧
      rowOf lab' D' = Row.cross d (rimOf D) i.val (rowOf lab D) := by
  have hin := i.isLt
  have hc : ∀ x, (column x < 4 * i.val ∨ 4 * i.val + 10 ≤ column x) → D' x = D x := fun x hx =>
    hout x fun j e => by rw [← e, column_windowIndex] at hx; omega
  have hg : ∀ (g : Fin (n + 1)) b, g.val < i.val ∨ i.val + 2 < g.val →
      D' (.inr (.inl (g, b))) = D (.inr (.inl (g, b))) := fun g b hg => hc _ (by
    cases b <;> simp [column] <;> omega)
  -- the four sides of the corners that may be in the window
  have hwt : (rimOf D').wt = (rimOf D).wt := by
    rcases Nat.eq_zero_or_pos i.val with h₀ | h₀
    · show D' (.inr (.inl (0, true))) 1 2 = D (.inr (.inl (0, true))) 1 2
      rw [show (0 : Fin (n + 1)) = (slotBefore i).castSucc from Fin.ext h₀.symm]
      exact hwin 1 1 2 (by decide)
    · exact congrFun (congrFun (hg 0 true (Or.inl h₀)) 1) 2
  have hbg : (rimOf D').bg = (rimOf D).bg := by
    rcases (show i.val + 2 ≤ n by omega).eq_or_lt with h₀ | h₀
    · show D' (.inr (.inl (Fin.last n, false))) 0 1 = D (.inr (.inl (Fin.last n, false))) 0 1
      rw [← show (slotAfter i).succ = Fin.last n from Fin.ext h₀]
      exact hwin 8 0 1 (by decide)
    · exact congrFun (congrFun (hg (Fin.last n) false (Or.inr h₀)) 0) 1
  have hend : ∀ b, D' (.inr (.inr b)) = D (.inr (.inr b)) := fun b =>
    hc _ (Or.inr (by cases b <;> simp [column] <;> omega))
  have hr : rimOf D' = rimOf D := by
    simp only [rimOf] at hwt hbg ⊢
    rw [hend, hend, hwt, hbg]
  refine ⟨hr, ?_⟩
  -- the blocks
  have hl : (List.ofFn (blockOf lab D)).length = n := List.length_ofFn
  have hi : i.val + 1 < (List.ofFn (blockOf lab D)).length := by omega
  have hA : (List.ofFn (blockOf lab D))[i.val]'(by omega) = blockOf lab D (slotBefore i) :=
    List.getElem_ofFn _
  have hB : (List.ofFn (blockOf lab D))[i.val + 1]'hi = blockOf lab D (slotAfter i) :=
    List.getElem_ofFn _
  have hlabL : lab' (slotBefore i) = lab (slotAfter i) := by
    rw [hlab, Function.comp_apply]
    exact congrArg lab (Fin.ext (Braid.adjSwap_val_left i rfl))
  have hlabR : lab' (slotAfter i) = lab (slotBefore i) := by
    rw [hlab, Function.comp_apply]
    exact congrArg lab (Fin.ext (Braid.adjSwap_val_right i rfl))
  have hlabO : ∀ k : Fin n, k.val ≠ i.val → k.val ≠ i.val + 1 → lab' k = lab k := fun k h₁ h₂ => by
    rw [hlab, Function.comp_apply]
    exact congrArg lab (Fin.ext (Braid.adjSwap_val_other i h₁ h₂))
  refine Row.mk.injEq .. |>.mpr ⟨List.ext_getElem? fun k => ?_, ?_⟩
  · show _ = (crossBlocks d i.val (List.ofFn (blockOf lab D)) _ _).1[k]?
    rw [getElem?_crossBlocks _ _ _ _ hi, hA, hB]
    rcases Nat.lt_or_ge k n with hk | hk
    · simp only [List.getElem?_ofFn, hk, dif_pos, Option.map_some]
      split_ifs with h₁ h₂ h₃
      · subst h₁
        rw [show (⟨i.val, hk⟩ : Fin n) = slotBefore i from rfl]
        refine congrArg some ?_
        simp only [blockOf]
        rw [show D' (.inr (.inl ((slotBefore i).castSucc, false))) 1 2 = _ from
            hwin 0 1 2 (by decide),
          show D' (.inl (slotBefore i, false)) 0 1 = _ from hwin 2 0 1 (by decide),
          show D' (.inl (slotBefore i, true)) 0 2 = _ from hwin 3 0 2 (by decide),
          show D' (.inl (slotBefore i, true)) 1 2 = _ from hwin 3 1 2 (by decide), hlabL]
        rfl
      · subst h₂
        rw [show (⟨i.val + 1, hk⟩ : Fin n) = slotAfter i from rfl]
        refine congrArg some ?_
        simp only [blockOf]
        rw [show D' (.inr (.inl ((slotAfter i).castSucc, false))) 1 2 = _ from
            hwin 4 1 2 (by decide),
          show D' (.inl (slotAfter i, false)) 0 1 = _ from hwin 6 0 1 (by decide),
          show D' (.inl (slotAfter i, true)) 0 2 = _ from hwin 7 0 2 (by decide),
          show D' (.inl (slotAfter i, true)) 1 2 = _ from hwin 7 1 2 (by decide), hlabR]
        rfl
      · refine congrArg some ?_
        have hk2 : (slotAfter i).succ = (⟨k, hk⟩ : Fin n).castSucc := Fin.ext h₃.symm
        have hs : ∀ b, D' (.inl (⟨k, hk⟩, b)) = D (.inl (⟨k, hk⟩, b)) := fun b =>
          hc _ (Or.inr (by cases b <;> simp [column] <;> omega))
        have hgap : D' (.inr (.inl ((slotAfter i).succ, false))) 1 2 =
            crossNext (blockOf lab D (slotBefore i))
              (D (.inr (.inl ((slotAfter i).succ, false))) 0 1) := hwin 8 1 2 (by decide)
        rw [hk2, show D (.inr (.inl ((⟨k, hk⟩ : Fin n).castSucc, false))) 0 1 = _ from
          h.gap_leg _] at hgap
        simp only [blockOf, hs, hlabO ⟨k, hk⟩ h₁ h₂] at hgap ⊢
        rw [show D' (.inr (.inl ((⟨k, hk⟩ : Fin n).castSucc, false))) 1 2 = _ from hgap]
      · refine congrArg some ?_
        have hs : ∀ b, D' (.inl (⟨k, hk⟩, b)) = D (.inl (⟨k, hk⟩, b)) := fun b =>
          hc _ (by cases b <;> simp [column] <;> omega)
        simp only [blockOf, hs, hlabO ⟨k, hk⟩ h₁ h₂,
          hg (⟨k, hk⟩ : Fin n).castSucc false (by simp; omega)]
    · simp only [List.getElem?_ofFn, hk.not_gt, dif_neg, not_false_eq_true, Option.map_none]
      split_ifs <;> first | omega | rfl
  · show _ = (crossBlocks d i.val (List.ofFn (blockOf lab D)) _ _).2
    rw [snd_crossBlocks _ _ _ _ hi, hA, hl]
    split_ifs with h₀
    · have hlast : D' (.inr (.inl ((slotAfter i).succ, false))) 1 2 =
          crossNext (blockOf lab D (slotBefore i))
            (D (.inr (.inl ((slotAfter i).succ, false))) 0 1) := hwin 8 1 2 (by decide)
      rw [show (slotAfter i).succ = Fin.last n from Fin.ext h₀] at hlast
      exact hlast
    · exact congrFun (congrFun (hg (Fin.last n) false (Or.inr (by simp; omega))) 1) 2

end DefectTQFT.BookPage

end
