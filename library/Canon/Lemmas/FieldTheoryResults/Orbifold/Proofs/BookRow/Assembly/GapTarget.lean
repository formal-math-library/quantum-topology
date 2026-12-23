/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.TargetAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeRow

/-!
# Contractions at the gaps of the sweep behind a letter

In the order of the sweep a letter with the left slit above absorbs after it the contraction of the
lines of each gap of its window, and a letter does not meet that of any other gap.

## Main definitions

* `FieldTheoryResults.Orbifold.gapsContract`: the contraction at one gap of the sweep.

## Main results

* `FieldTheoryResults.Orbifold.gapsLetter_gapsContract`: the gaps of the window.
* `FieldTheoryResults.Orbifold.gapsLetter_gapsContract_comm`, `gapsLetterBar_gapsContract_comm`: the others.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The contraction of the two lines of a gap**, at the gap with the given number in the order of
the sweep; behind the last gap it is nothing. -/
def gapsContract : ∀ {n : ℕ} (sl : Fin n → C), ℕ →
    (listObj sweepObj (gapsWord D.T sl) ⟶ listObj sweepObj (gapsWord D.T sl))
  | _, sl, 0 => by
    exact couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1)))
      (listObj sweepObj (gapsTail D.T sl))
  | 0, _, _ + 1 => 𝟙 _
  | _ + 1, sl, j + 1 => by
    exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
      gapsContract (fun s => sl s.succ) j

/-- The contraction at a later gap stands behind the first. -/
theorem exists_gapsContract_succ : ∀ {n : ℕ} (sl : Fin n → C) (j : ℕ),
    ∃ f : listObj sweepObj (gapsTail D.T sl) ⟶ listObj sweepObj (gapsTail D.T sl),
      gapsContract D sl (j + 1) = (by exact D.T ◁ (D.Tᘁ : C) ◁ f)
  | 0, sl, _ => ⟨𝟙 _, by
      rw [gapsContract]
      exact ((congrArg (D.T ◁ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
        (MonoidalCategory.whiskerLeft_id _ _)).symm⟩
  | _ + 1, sl, j => ⟨(by
      exact D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ gapsContract D (fun s => sl s.succ) j), rfl⟩

/-- What stands behind a window passes the programme of a letter. -/
theorem turnedProgramme_behind (S S' : C) {R : C} {f : R ⟶ R}
    {g : D.T ⊗ ((D.Tᘁ : C) ⊗ R) ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ R)} (hg : g = D.T ◁ (D.Tᘁ : C) ◁ f) :
    turnedProgramme D S S' R ≫
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g =
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ g ≫
        turnedProgramme D S S' R := by
  subst hg
  exact (BookPicture.comp_square (BookPicture.saddleProgrammeBack_naturality _ _ _ _ _ _ _ f)
    (BookPicture.flipProgrammeBack_naturality _ _ _ _ _ _ _ _ _ _ _ _ f)).symm

/-- And the programme of the letter back. -/
theorem turnedProgrammeBar_behind (S S' : C) {R : C} {f : R ⟶ R}
    {g : D.T ⊗ ((D.Tᘁ : C) ⊗ R) ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ R)} (hg : g = D.T ◁ (D.Tᘁ : C) ◁ f) :
    turnedProgrammeBar D S S' R ≫
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ g =
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g ≫
        turnedProgrammeBar D S S' R := by
  subst hg
  exact (BookPicture.comp_square (BookPicture.flipProgramme_naturality _ _ _ _ _ _ _ _ _ _ _ _ f)
    (BookPicture.saddleProgramme_naturality _ _ _ _ _ _ _ f)).symm

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- A window behind more letters, with the transports there. -/
theorem castIso_listWhiskerLeft {L : Type*} {o : L → C} (pre : List L) {u v v' x : List L}
    (a : u = v) (G : listObj o v ⟶ listObj o v') (b : v' = x) (a' : pre ++ u = pre ++ v)
    (b' : pre ++ v' = pre ++ x) :
    (castIso o a').hom ≫ listWhiskerLeft o pre G ≫ (castIso o b').hom =
      listWhiskerLeft o pre ((castIso o a).hom ≫ G ≫ (castIso o b).hom) := by
  subst a b
  simp

/-- A letter behind the first gap and slot. -/
theorem gapsLetter_succ {n i : ℕ} (hi : i + 1 < n + 2 - 1) {t : Fin (n + 1) → C}
    {sl : Fin (n + 2) → C} (h : ∀ s, (Fin.cons (sl 0) t : Fin (n + 2) → C) s =
      sl (adjSwap (n + 2) ⟨i + 1, hi⟩ s))
    (h' : ∀ s, t s = sl (adjSwap (n + 1) ⟨i, by omega⟩ s).succ) :
    gapsLetter D (n := n + 2) ⟨i + 1, hi⟩ h =
      (by exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
            gapsLetter D (n := n + 1) ⟨i, by omega⟩ h') :=
  castIso_listWhiskerLeft (gapWord D.T ++ slotWord D.T (sl 0)) _ _ _ _ _

/-- A letter back behind the first gap and slot. -/
theorem gapsLetterBar_succ {n i : ℕ} (hi : i + 1 < n + 2 - 1) {t : Fin (n + 1) → C}
    {sl : Fin (n + 2) → C} (h : ∀ s, (Fin.cons (sl 0) t : Fin (n + 2) → C) s =
      sl (adjSwap (n + 2) ⟨i + 1, hi⟩ s))
    (h' : ∀ s, t s = sl (adjSwap (n + 1) ⟨i, by omega⟩ s).succ) :
    gapsLetterBar D (n := n + 2) ⟨i + 1, hi⟩ h =
      (by exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
            gapsLetterBar D (n := n + 1) ⟨i, by omega⟩ h') :=
  castIso_listWhiskerLeft (gapWord D.T ++ slotWord D.T (sl 0)) _ _ _ _ _

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The row before a letter at the first window. -/
theorem slots_of_first {n : ℕ} (hi : 0 < n + 2 - 1) {sl' sl : Fin (n + 2) → C}
    (h : ∀ s, sl' s = sl (adjSwap (n + 2) ⟨0, hi⟩ s)) :
    sl' = Fin.cons (sl (Fin.succ 0)) (Fin.cons (sl 0) fun s => sl s.succ.succ) := by
  funext s
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => ?_) s) s
  · exact (h 0).trans (congrArg sl (Equiv.swap_apply_left _ _))
  · exact (h (Fin.succ 0)).trans (congrArg sl (Equiv.swap_apply_right _ _))
  · exact (h s.succ.succ).trans
      (congrArg sl (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The row before a letter at a later window. -/
theorem slots_of_later {n i : ℕ} (hi : i + 1 < n + 2 - 1) {sl' sl : Fin (n + 2) → C}
    (h : ∀ s, sl' s = sl (adjSwap (n + 2) ⟨i + 1, hi⟩ s)) :
    ∃ t : Fin (n + 1) → C, sl' = Fin.cons (sl 0) t ∧
      ∀ s, t s = sl (adjSwap (n + 1) ⟨i, by omega⟩ s).succ := by
  refine ⟨fun s => sl' s.succ, ?_, fun s =>
    (h s.succ).trans (congrArg sl (adjSwap_succ_apply i (by omega) s))⟩
  funext s
  refine Fin.cases ?_ (fun s => rfl) s
  exact (h 0).trans
    (congrArg sl (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))

/-- **A letter with the left slit above absorbs after it the contraction at each gap of its
window.** -/
theorem gapsLetter_gapsContract : ∀ {n : ℕ} (i : Fin (n - 1)) (sl' sl : Fin n → C)
    (h : ∀ s, sl' s = sl (adjSwap n i s)) (j : ℕ), i.val ≤ j → j ≤ i.val + 2 →
    gapsLetter D i h ≫ gapsContract D sl j = gapsLetter D i h
  | 0, i, _, _, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, sl', sl, h, j, _, hj => by
    obtain rfl := slots_of_first hi h
    have e : gapsLetter D (n := n + 2) ⟨0, hi⟩ h =
        (by exact turnedProgramme D ((sl (Fin.succ 0))ᘁ : C) ((sl 0)ᘁ : C)
              (listObj sweepObj (gapsTail D.T fun s : Fin n => sl s.succ.succ))) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [e]
    match j, hj with
    | 0, _ => exact turnedProgramme_absorb_first D _ _ _
    | 1, _ => exact turnedProgramme_absorb_middle D _ _ _
    | 2, _ =>
      simp only [gapsContract]
      exact turnedProgramme_absorb_last D ((sl (Fin.succ 0))ᘁ : C) ((sl 0)ᘁ : C)
        (listObj sweepObj (gapsTail D.T fun s : Fin n => sl s.succ.succ))
  | n + 2, ⟨i + 1, hi⟩, sl', sl, h, j, hij, hj => by
    obtain ⟨t, rfl, h'⟩ := slots_of_later hi h
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by simp only at hij; omega⟩
    have ih := gapsLetter_gapsContract (n := n + 1) ⟨i, by omega⟩ t (fun s => sl s.succ) h' j
      (by simp only at hij ⊢; omega) (by simp only at hj ⊢; omega)
    rw [gapsLetter_succ D hi h h']
    have w : ∀ {X Y : C} {f : X ⟶ Y} {g : Y ⟶ Y} (S : C), f ≫ g = f →
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g =
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f := fun S e => by
      simp only [← MonoidalCategory.whiskerLeft_comp, e]
    exact w _ ih

/-- **A letter with the left slit above does not meet the other gaps.** -/
theorem gapsLetter_gapsContract_comm : ∀ {n : ℕ} (i : Fin (n - 1)) (sl' sl : Fin n → C)
    (h : ∀ s, sl' s = sl (adjSwap n i s)) (j : ℕ), j < i.val ∨ i.val + 2 < j →
    gapsLetter D i h ≫ gapsContract D sl j = gapsContract D sl' j ≫ gapsLetter D i h
  | 0, i, _, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, sl', sl, h, j, hj => by
    obtain rfl := slots_of_first hi h
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by simp only at hj; omega⟩
    obtain ⟨f, hf⟩ := exists_gapsContract_succ D (fun s : Fin n => sl s.succ.succ) j
    have e : gapsLetter D (n := n + 2) ⟨0, hi⟩ h =
        (by exact turnedProgramme D ((sl (Fin.succ 0))ᘁ : C) ((sl 0)ᘁ : C)
              (listObj sweepObj (gapsTail D.T fun s : Fin n => sl s.succ.succ))) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [e]
    exact turnedProgramme_behind D ((sl (Fin.succ 0))ᘁ : C) ((sl 0)ᘁ : C) hf
  | n + 2, ⟨i + 1, hi⟩, sl', sl, h, j, hj => by
    obtain ⟨t, rfl, h'⟩ := slots_of_later hi h
    rw [gapsLetter_succ D hi h h']
    match j, hj with
    | 0, _ => exact whisker_couponFront _ _
    | j + 1, hj =>
      have ih := gapsLetter_gapsContract_comm (n := n + 1) ⟨i, by omega⟩ t (fun s => sl s.succ)
        h' j (by simp only at hj ⊢; omega)
      have w : ∀ {X Y : C} {f : X ⟶ Y} {g : Y ⟶ Y} {g' : X ⟶ X} (S : C), f ≫ g = g' ≫ f →
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
            D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g =
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g' ≫
            D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f := fun S e => by
        simp only [← MonoidalCategory.whiskerLeft_comp, e]
      exact w _ ih

/-- **A letter with the left slit below does not meet the other gaps.** -/
theorem gapsLetterBar_gapsContract_comm : ∀ {n : ℕ} (i : Fin (n - 1)) (sl' sl : Fin n → C)
    (h : ∀ s, sl' s = sl (adjSwap n i s)) (j : ℕ), j < i.val ∨ i.val + 2 < j →
    gapsLetterBar D i h ≫ gapsContract D sl j = gapsContract D sl' j ≫ gapsLetterBar D i h
  | 0, i, _, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, sl', sl, h, j, hj => by
    obtain rfl := slots_of_first hi h
    obtain ⟨j, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by simp only at hj; omega⟩
    obtain ⟨f, hf⟩ := exists_gapsContract_succ D (fun s : Fin n => sl s.succ.succ) j
    have e : gapsLetterBar D (n := n + 2) ⟨0, hi⟩ h =
        (by exact turnedProgrammeBar D ((sl 0)ᘁ : C) ((sl (Fin.succ 0))ᘁ : C)
              (listObj sweepObj (gapsTail D.T fun s : Fin n => sl s.succ.succ))) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [e]
    exact turnedProgrammeBar_behind D ((sl 0)ᘁ : C) ((sl (Fin.succ 0))ᘁ : C) hf
  | n + 2, ⟨i + 1, hi⟩, sl', sl, h, j, hj => by
    obtain ⟨t, rfl, h'⟩ := slots_of_later hi h
    rw [gapsLetterBar_succ D hi h h']
    match j, hj with
    | 0, _ => exact whisker_couponFront _ _
    | j + 1, hj =>
      have ih := gapsLetterBar_gapsContract_comm (n := n + 1) ⟨i, by omega⟩ t (fun s => sl s.succ)
        h' j (by simp only at hj ⊢; omega)
      have w : ∀ {X Y : C} {f : X ⟶ Y} {g : Y ⟶ Y} {g' : X ⟶ X} (S : C), f ≫ g = g' ≫ f →
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
            D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g =
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g' ≫
            D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f := fun S e => by
        simp only [← MonoidalCategory.whiskerLeft_comp, e]
      exact w _ ih

end FieldTheoryResults.Orbifold

end
