/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapTarget
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.PageCoupons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlocksJoined

/-!
# The excursions of a book absorb at their target the contraction of each gap

The first letter of the excursions of a book at a window that reaches a gap has the left slit above,
so it absorbs after it the contraction of the lines of the gap, and the letters before it do not
meet that gap.  So the operator of the excursions absorbs this contraction, in the order of the
sweep.

## Main results

* `FieldTheoryResults.Orbifold.lettersOp_gapsContract`: **the excursions absorb the contraction**.
* `FieldTheoryResults.Orbifold.blockOp_gapsContract`: that contraction as an operator on a block.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord excursion allLetters)
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The excursions before those at a window concern the windows before it, and the first excursion
there begins with the left slit above. -/
theorem exists_excursion_split {n : ℕ} (i : Fin (n - 1)) :
    ∃ A B : List (Fin (n - 1) × Bool),
      excursion (allLetters n) = A ++ (i, true) :: B ∧ ∀ a ∈ A, a.1.val < i.val := by
  have hi : i.val < (List.finRange (n - 1)).length := by simp
  have h : List.finRange (n - 1) =
      (List.finRange (n - 1)).take i ++ i :: (List.finRange (n - 1)).drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange (n - 1)),
      List.drop_eq_getElem_cons hi, List.getElem_finRange]
    simp
  refine ⟨excursion (((List.finRange (n - 1)).take i).flatMap fun j => [(j, true), (j, false)]),
    (i, false) :: (i, false) :: (i, true) :: excursion
      (((List.finRange (n - 1)).drop (i + 1)).flatMap fun j => [(j, true), (j, false)]), ?_, ?_⟩
  · conv_lhs => rw [allLetters, h]
    simp [excursion, List.flatMap_append]
  · intro a ha
    simp only [excursion, List.mem_flatMap] at ha
    obtain ⟨b, ⟨j, hj, hb⟩, ha⟩ := ha
    obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hj
    simp only [List.getElem_finRange, List.mem_cons, List.not_mem_nil, or_false] at hb ha
    simp only [lt_min_iff] at hm
    rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> exact hm.1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {n : ℕ}

/-- The contraction at a gap, behind the left corner. -/
abbrev sweepContract (sl : Fin n → C) (j : ℕ) :
    listObj sweepObj (sweepWord D.T sl) ⟶ listObj sweepObj (sweepWord D.T sl) :=
  (D.Tᘁ : C) ◁ gapsContract D sl j

/-- A letter that does not reach a gap carries its contraction along. -/
theorem exists_letter_gapsContract (a : Fin (n - 1) × Bool) (u v : Fin n → C)
    (h : u = v ∘ adjSwap n a.1) (j : ℕ) (hj : j < a.1.val ∨ a.1.val + 2 < j) :
    ∃ L, ((castIso signedObj (congrArg (rowWord D.T) h)).hom ≫
        letterOp θ D.T a v (windowCoupons D a.2)) ≫ sweepMap D.T v = sweepMap D.T u ≫ L ∧
      L ≫ sweepContract D v j = sweepContract D u j ≫ L := by
  obtain ⟨i, _ | _⟩ := a
  · subst h
    refine ⟨(D.Tᘁ : C) ◁ gapsLetterBar D i fun _ => rfl, ?_, ?_⟩
    · simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
      exact (letterOpBelow_sweepMap D.T θ i v _).trans
        (congrArg (_ ≫ ·) (letterSweepBar_eq D i v))
    · exact (MonoidalCategory.whiskerLeft_comp ..).symm.trans ((congrArg _
        (gapsLetterBar_gapsContract_comm D i _ v (fun _ => rfl) j hj)).trans
          (MonoidalCategory.whiskerLeft_comp ..))
  · subst h
    refine ⟨(D.Tᘁ : C) ◁ gapsLetter D i fun _ => rfl, ?_, ?_⟩
    · simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
      exact (letterOp_sweepMap θ D.T i v _).trans (congrArg (_ ≫ ·) (letterSweep_eq D i v))
    · exact (MonoidalCategory.whiskerLeft_comp ..).symm.trans ((congrArg _
        (gapsLetter_gapsContract_comm D i _ v (fun _ => rfl) j hj)).trans
          (MonoidalCategory.whiskerLeft_comp ..))

/-- A letter with the left slit above absorbs the contraction of a gap of its window. -/
theorem letter_gapsContract (a : Fin (n - 1) × Bool) (ha : a.2 = true) (u v : Fin n → C)
    (h : u = v ∘ adjSwap n a.1) (j : ℕ) (h₁ : a.1.val ≤ j) (h₂ : j ≤ a.1.val + 2) :
    ((castIso signedObj (congrArg (rowWord D.T) h)).hom ≫
        letterOp θ D.T a v (windowCoupons D a.2)) ≫ sweepMap D.T v ≫ sweepContract D v j =
      ((castIso signedObj (congrArg (rowWord D.T) h)).hom ≫
        letterOp θ D.T a v (windowCoupons D a.2)) ≫ sweepMap D.T v := by
  obtain ⟨i, _ | _⟩ := a
  · simp at ha
  · subst h
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
    have e : letterOp θ D.T (i, true) v (windowCoupons D true) ≫ sweepMap D.T v =
        sweepMap D.T (v ∘ adjSwap n i) ≫ (D.Tᘁ : C) ◁ gapsLetter D i fun _ => rfl :=
      (letterOp_sweepMap θ D.T i v _).trans (congrArg (_ ≫ ·) (letterSweep_eq D i v))
    refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) e).trans ?_).trans e.symm)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (MonoidalCategory.whiskerLeft_comp ..).symm.trans
      (congrArg _ (gapsLetter_gapsContract D i _ v (fun _ => rfl) j h₁ h₂))

variable {w : List (Fin (n - 1) × Bool)}

/-- The first letters carry the contraction of a gap along when none of them reaches it. -/
theorem exists_lettersOp_gapsContract (sl : Fin n → C) (j : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ (bookWord w).length),
      (∀ l (hl : l < m), j < ((bookWord w)[l]'(hl.trans_le hm)).1.val ∨
        ((bookWord w)[l]'(hl.trans_le hm)).1.val + 2 < j) →
      ∃ L, lettersOp θ D.T sl (pageFlips D w) m hm ≫ sweepMap D.T sl =
          sweepMap D.T (stageSlots w sl m) ≫ L ∧
        L ≫ sweepContract D sl j = sweepContract D (stageSlots w sl m) j ≫ L
  | 0, _, _ => by
    have gen : ∀ (u : Fin n → C) (h : u = sl), ∃ L,
        (castIso signedObj (congrArg (rowWord D.T) h)).hom ≫ sweepMap D.T sl =
            sweepMap D.T u ≫ L ∧
          L ≫ sweepContract D sl j = sweepContract D u j ≫ L := by
      rintro u rfl
      exact ⟨𝟙 _, by simp, by simp⟩
    exact gen _ (stageSlots_zero sl)
  | m + 1, hm, hfar => by
    obtain ⟨L, hL, hC⟩ := exists_lettersOp_gapsContract sl j m (Nat.le_of_succ_le hm)
      fun l hl => hfar l (by omega)
    obtain ⟨L', hL', hC'⟩ := exists_letter_gapsContract D (bookWord w)[m]
      (stageSlots w sl (m + 1)) (stageSlots w sl m) (stageSlots_succ sl hm) j
      (hfar m (Nat.lt_succ_self m))
    refine ⟨L' ≫ L, ?_, ?_⟩
    · rw [lettersOp, letterCoupons_pageFlips D hm, Category.assoc, hL, ← Category.assoc, hL',
        Category.assoc]
    · rw [Category.assoc, hC, reassoc_of% hC']

/-- **The excursions of a book absorb at their target the contraction of each gap.** -/
theorem lettersOp_gapsContract (hn : 2 ≤ n) (sl : Fin n → C) (j : ℕ) (hj : j ≤ n)
    (hJ : (excursion (allLetters n)).length ≤ (bookWord w).length) :
    lettersOp θ D.T sl (pageFlips D w) _ hJ ≫ sweepMap D.T sl ≫ sweepContract D sl j =
      lettersOp θ D.T sl (pageFlips D w) _ hJ ≫ sweepMap D.T sl := by
  obtain ⟨A, B, hAB, hA⟩ := exists_excursion_split (n := n) ⟨j - 2, by omega⟩
  have hlen : A.length + 1 ≤ (excursion (allLetters n)).length := by simp [hAB]
  have hword : bookWord w = A ++ ((⟨j - 2, by omega⟩, true) :: (B ++ w)) := by
    simp [bookWord, hAB]
  have hget : (bookWord w)[A.length]'(by omega) = (⟨j - 2, by omega⟩, true) := by
    simp only [hword]
    simp
  obtain ⟨L, hL, hC⟩ := exists_lettersOp_gapsContract (w := w) D sl j A.length (by omega)
    fun l hl => by
    have hm := hA A[l] (List.getElem_mem hl)
    simp only [hword, List.getElem_append_left hl]
    simp only at hm
    omega
  have hletter := letter_gapsContract D (bookWord w)[A.length] (by rw [hget])
    (stageSlots w sl (A.length + 1)) (stageSlots w sl A.length) (stageSlots_succ sl (by omega)) j
    (by rw [hget]; exact Nat.sub_le _ _) (by rw [hget]; simp only; omega)
  suffices key : ∀ m (hm : m ≤ (bookWord w).length), A.length + 1 ≤ m →
      lettersOp θ D.T sl (pageFlips D w) m hm ≫ sweepMap D.T sl ≫ sweepContract D sl j =
        lettersOp θ D.T sl (pageFlips D w) m hm ≫ sweepMap D.T sl from key _ hJ hlen
  intro m hm hle
  induction m, hle using Nat.le_induction with
  | base =>
    rw [lettersOp, letterCoupons_pageFlips D hm]
    simp only [Category.assoc] at hletter ⊢
    rw [reassoc_of% hL, hC, hL, reassoc_of% hletter]
  | succ m hle ih =>
    rw [lettersOp]
    simp only [Category.assoc, ih (Nat.le_of_succ_le hm)]

/-- **The contraction at a gap is an operator on a block** of the sweep. -/
theorem blockOp_gapsContract {sl : Fin n → C} {j : ℕ} {pre post : List (SweepLetter C)}
    (hW : sweepWord D.T sl = pre ++ (gapWord D.T ++ post)) (hp : pre.length = 5 * j + 1) :
    (castIso sweepObj hW).hom ≫ blockOp sweepObj pre (a := gapWord D.T) (b := gapWord D.T)
          (by exact couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) (𝟙_ C))
          post ≫ (castIso sweepObj hW.symm).hom =
      sweepContract D sl j := by
  obtain _ | ⟨x, p⟩ := pre
  · simp at hp
  obtain ⟨rfl, hg⟩ := List.cons.inj hW
  have hp' : p.length = 5 * j := by simpa using hp
  have key : ∀ {n : ℕ} (sl : Fin n → C) (j : ℕ) {p post : List (SweepLetter C)}
      (hg : gapsWord D.T sl = p ++ (gapWord D.T ++ post)), p.length = 5 * j →
      (castIso sweepObj hg).hom ≫ blockOp sweepObj p (a := gapWord D.T) (b := gapWord D.T)
          (by exact couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) (𝟙_ C))
          post ≫ (castIso sweepObj hg.symm).hom =
        gapsContract D sl j := by
    intro n sl j
    induction j generalizing n with
    | zero =>
      intro p post hg hp
      obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp
      obtain rfl : post = gapsTail D.T sl := by simpa [gapsWord] using hg.symm
      rw [gapsContract]
      refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
      change (appIso sweepObj (gapWord D.T) (gapsTail D.T sl)).hom ≫ _ ≫
        (appIso sweepObj (gapWord D.T) (gapsTail D.T sl)).inv = _
      simp [couponFront, listObj, sweepObj]
      monoidal
    | succ j ih =>
      intro p post hg hp
      obtain _ | n := n
      · have := congrArg List.length hg
        simp [gapsWord, gapsTail] at this
        omega
      obtain ⟨q, hq⟩ : ∃ q, p = (gapWord D.T ++ slotWord D.T (sl 0)) ++ q := by
        have hpre : p.take 5 = gapWord D.T ++ slotWord D.T (sl 0) := by
          have := congrArg (List.take 5) hg
          simpa [gapsWord, gapsTail, List.take_append_of_le_length (show 5 ≤ p.length by omega)]
            using this.symm
        exact ⟨p.drop 5, by rw [← hpre, List.take_append_drop]⟩
      subst hq
      have hg' : gapsWord D.T (fun s => sl s.succ) = q ++ (gapWord D.T ++ post) := by
        simpa [gapsWord, gapsTail] using hg
      rw [gapsContract,
        ← ih (fun s => sl s.succ) hg' (by simp at hp; omega)]
      exact castIso_listWhiskerLeft (gapWord D.T ++ slotWord D.T (sl 0)) hg' _ hg'.symm hg hg.symm
  rw [sweepContract, ← key sl j hg hp']
  exact castIso_listWhiskerLeft [(0, (D.T, false))] hg _ hg.symm hW hW.symm

end FieldTheoryResults.Orbifold

end
