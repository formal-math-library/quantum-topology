/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Excursion.WindowExcursion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapTarget

/-!
# The excursions of all windows are the row closed and opened

In the order of the sweep the excursion of a window is a segment closed and opened beside the
next, so the excursions of all windows, one behind the other, are the gaps and segments closed and
opened, which is an idempotent.

## Main definitions

* `FurtherProofs.Orbifold.windowLetters`, `gapsWindows`: the excursions in the order of the
  sweep.

## Main results

* `FurtherProofs.Orbifold.gapsWindows_eq`: **the excursions of all windows.**
* `FurtherProofs.Orbifold.gapsCloseOpen_idem`: closing and opening is idempotent.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous MonObj ComonObj DefectTQFT
open Braid.BraidGroup (adjSwap)
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open FieldTheoryResults.Orbifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The four letters of the excursion of a window, in the order of the sweep. -/
def windowLetters {n : ℕ} (i : Fin (n - 1)) {sl' sl : Fin n → C}
    (h : ∀ s, sl' s = sl (adjSwap n i s)) (h' : ∀ s, sl s = sl' (adjSwap n i s)) :
    listObj sweepObj (gapsWord D.T sl) ⟶ listObj sweepObj (gapsWord D.T sl) :=
  gapsLetter D i h' ≫ gapsLetterBar D i h ≫ gapsLetterBar D i h' ≫ gapsLetter D i h

/-- The excursion of the first window. -/
theorem windowLetters_zero {n : ℕ} (hi : 0 < n + 2 - 1) {sl' sl : Fin (n + 2) → C}
    (h : ∀ s, sl' s = sl (adjSwap (n + 2) ⟨0, hi⟩ s))
    (h' : ∀ s, sl s = sl' (adjSwap (n + 2) ⟨0, hi⟩ s)) :
    windowLetters D ⟨0, hi⟩ h h' =
      (by exact windowExcursion D ((sl 0)ᘁ : C) ((sl (Fin.succ 0))ᘁ : C)
            (listObj sweepObj (gapsTail D.T fun s : Fin n => sl s.succ.succ))) := by
  obtain rfl := slots_of_first hi h
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, sl = Fin.cons a (Fin.cons b t) :=
    ⟨sl 0, sl (Fin.succ 0), fun s => sl s.succ.succ, by
      funext s; exact Fin.cases rfl (fun s => Fin.cases rfl (fun _ => rfl) s) s⟩
  let R := listObj sweepObj (gapsTail D.T t)
  have e₁ : gapsLetter D (n := n + 2) ⟨0, hi⟩ h' =
      (by exact turnedProgramme D (aᘁ : C) (bᘁ : C) R) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have e₂ : gapsLetterBar D (n := n + 2) ⟨0, hi⟩ h =
      (by exact turnedProgrammeBar D (aᘁ : C) (bᘁ : C) R) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have e₃ : gapsLetterBar D (n := n + 2) ⟨0, hi⟩ h' =
      (by exact turnedProgrammeBar D (bᘁ : C) (aᘁ : C) R) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have e₄ : gapsLetter D (n := n + 2) ⟨0, hi⟩ h =
      (by exact turnedProgramme D (bᘁ : C) (aᘁ : C) R) :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg₂ (· ≫ ·) e₁ (congrArg₂ (· ≫ ·) e₂ (congrArg₂ (· ≫ ·) e₃ e₄))

/-- The excursion of a window behind the first gap and slot. -/
theorem windowLetters_succ {n i : ℕ} (hi : i + 1 < n + 2 - 1) {sl' sl : Fin (n + 2) → C}
    (h : ∀ s, sl' s = sl (adjSwap (n + 2) ⟨i + 1, hi⟩ s))
    (h' : ∀ s, sl s = sl' (adjSwap (n + 2) ⟨i + 1, hi⟩ s)) {t : Fin (n + 1) → C}
    (ht : ∀ s, t s = sl (adjSwap (n + 1) ⟨i, by omega⟩ s).succ)
    (ht' : ∀ s, sl s.succ = t (adjSwap (n + 1) ⟨i, by omega⟩ s)) :
    windowLetters D ⟨i + 1, hi⟩ h h' =
      (by exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
            windowLetters D (n := n + 1) (sl := fun s => sl s.succ) ⟨i, by omega⟩ ht ht') := by
  obtain ⟨t₀, rfl, h₀⟩ := slots_of_later hi h
  obtain rfl : t = t₀ := funext fun s => (ht s).trans (h₀ s).symm
  obtain ⟨a, u, rfl⟩ : ∃ a u, sl = Fin.cons a u :=
    ⟨sl 0, fun s => sl s.succ, (Fin.cons_self_tail sl).symm⟩
  have e₁ := gapsLetter_succ D (sl := Fin.cons a t) (t := u) hi h' ht'
  have e₂ := gapsLetterBar_succ D (sl := Fin.cons a u) (t := t) hi h ht
  have e₃ := gapsLetterBar_succ D (sl := Fin.cons a t) (t := u) hi h' ht'
  have e₄ := gapsLetter_succ D (sl := Fin.cons a u) (t := t) hi h ht
  refine (congrArg₂ (· ≫ ·) e₁ (congrArg₂ (· ≫ ·) e₂ (congrArg₂ (· ≫ ·) e₃ e₄))).trans ?_
  have w : ∀ {A B B' E G : C} (S : C) (f : A ⟶ B) (f' : B ⟶ B') (g : B' ⟶ E) (g' : E ⟶ G),
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f' ≫
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g ≫
            D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g' =
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (f ≫ f' ≫ g ≫ g') := fun S f f' g g' => by
    simp only [MonoidalCategory.whiskerLeft_comp]
  exact w _ _ _ _ _

/-- **The excursions of the first windows**, the last one first. -/
def gapsWindows {n : ℕ} (sl : Fin n → C) :
    ∀ m, m ≤ n - 1 → (listObj sweepObj (gapsWord D.T sl) ⟶ listObj sweepObj (gapsWord D.T sl))
  | 0, _ => 𝟙 _
  | m + 1, hm =>
    windowLetters D ⟨m, by omega⟩ (sl' := sl ∘ adjSwap n ⟨m, by omega⟩) (sl := sl) (fun _ => rfl)
        (fun s => by simp [adjSwap]) ≫
      gapsWindows sl m (Nat.le_of_succ_le hm)

/-- The excursions but the first are those behind the first gap and slot. -/
theorem gapsWindows_succ {n : ℕ} (sl : Fin (n + 2) → C) : ∀ m (hm : m + 1 ≤ n + 2 - 1),
    gapsWindows D sl (m + 1) hm =
      (by exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
            gapsWindows D (fun s => sl s.succ) m (by omega)) ≫
        (by exact windowExcursion D ((sl 0)ᘁ : C) ((sl (Fin.succ 0))ᘁ : C)
              (listObj sweepObj (gapsTail D.T fun s : Fin n => sl s.succ.succ)))
  | 0, hm => by
    simp only [gapsWindows]
    rw [windowLetters_zero]
    refine (Category.comp_id _).trans ?_
    have w : ∀ A S : C, D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ 𝟙 A = 𝟙 _ := fun A S => by
      simp only [MonoidalCategory.whiskerLeft_id]
    exact ((congrArg (· ≫ _) (w _ _)).trans (Category.id_comp _)).symm
  | m + 1, hm => by
    rw [gapsWindows, gapsWindows_succ sl m (Nat.le_of_succ_le hm),
      windowLetters_succ D (n := n) (i := m)
        (t := fun s => sl (adjSwap (n + 1) ⟨m, by omega⟩ s).succ)
        _ _ _ (fun _ => rfl) (fun s => by simp [adjSwap])]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    have w : ∀ {A B E : C} (S : C) (f : A ⟶ B) (g : B ⟶ E),
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ g =
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (f ≫ g) := fun S f g => by
      simp only [MonoidalCategory.whiskerLeft_comp]
    exact w _ _ _

variable [IsIdempotentComplete C]

/-- The map back from a pipe to its segment is left linear. -/
theorem segmentUnmap_left (S : C) :
    D.A ◁ segmentUnmap D S ≫
        actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) =
      (pipeObject D S).bimodule.actLeft ≫ segmentUnmap D S := by
  let act := actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C)
  have hinv : D.A ◁ (outerWeight D).inv ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ (outerWeight D).inv := by
    rw [← cancel_mono (outerWeight D).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← actLeft_outerWeight, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  have hg := actFirstLeft_outer D hinv ((α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫
    (D.T ⊗ S) ◁ dualFlip D D.vertex ≫ (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv ≫
      innerPipe D S ◁ (D.sheetWeight 0).homᘁ)
  have hi : D.A ◁ pipeIncl D S ≫ act =
      (pipeObject D S).bimodule.actLeft ≫ pipeIncl D S := by
    have h := (partSlide_pipe D S).product_left (pipeProj_incl D S)
    have e : D.A ◁ (pipeProj D S ≫ pipeIncl D S) ≫ act =
        act ≫ pipeProj D S ≫ pipeIncl D S := h
    change _ = (D.A ◁ pipeIncl D S ≫ act ≫ pipeProj D S) ≫ pipeIncl D S
    simp only [Category.assoc]
    rw [← e, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% pipeIncl_proj D S]
  have e : segmentUnmap D S = pipeIncl D S ≫ ((outerWeight D).inv ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫
      (α_ D.T (innerPipe D S) (D.Tᘁ : C)).hom ≫ D.T ◁ ((α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫
        (D.T ⊗ S) ◁ dualFlip D D.vertex ≫ (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv ≫
          innerPipe D S ◁ (D.sheetWeight 0).homᘁ) ≫
        (α_ D.T (innerPipe D S) (D.Tᘁ : C)).inv) := by
    simp only [segmentUnmap, segmentIncl, onTail, MonoidalCategory.tensorHom_def]
    calc
      _ = pipeIncl D S ≫ (𝟙 _ ⊗≫ (D.T ◁ ((D.T ⊗ S) ◁ dualFlip D D.vertex) ≫
          (outerWeight D).inv ▷ ((D.T ⊗ S) ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)))) ⊗≫
            (D.T ⊗ innerPipe D S) ◁ (D.sheetWeight 0).homᘁ ⊗≫ 𝟙 _) := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have key : ∀ {P Q R : C} {m : P ⟶ Q} {p : Q ⟶ R} {lP : D.A ⊗ P ⟶ P} {lQ : D.A ⊗ Q ⟶ Q}
      {lR : D.A ⊗ R ⟶ R}, D.A ◁ m ≫ lQ = lP ≫ m → D.A ◁ p ≫ lR = lQ ≫ p →
      D.A ◁ (m ≫ p) ≫ lR = lP ≫ m ≫ p := fun hm hp => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hp, reassoc_of% hm]
  rw [e]
  exact key hi hg

/-- A segment closed and opened is left linear. -/
theorem segmentClosed_left (S : C) :
    D.A ◁ segmentClosed D S ≫
        actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) =
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) ≫
        segmentClosed D S := by
  simp only [segmentClosed, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [segmentUnmap_left, reassoc_of% segmentMap_left D S]

omit [IsIdempotentComplete C] in
/-- The coaction of a first line is a section of its action. -/
theorem coLeft_first (R : C) :
    coLeft (A := D.A) (actFirstLeft D.bimodule.actLeft R) ≫ actFirstLeft D.bimodule.actLeft R =
      𝟙 _ := by
  let l := actFirstLeft D.bimodule.actLeft R
  exact coLeft_act (l := l) D.comul_mul
    (by simp [l, actFirstLeft, ← comp_whiskerRight, D.bimodule.one_actLeft])
    (mul_actFirstLeft D.bimodule.mul_actLeft _)

variable (S : C) {R : C}

/-- A closed and opened segment beside any map is left linear. -/
theorem segmentThrough_left (Y : D.T ⊗ R ⟶ D.T ⊗ R) :
    D.A ◁ segmentThrough D S (segmentClosed D S) Y ≫
        actFirstLeft D.bimodule.actLeft _ =
      actFirstLeft D.bimodule.actLeft _ ≫ segmentThrough D S (segmentClosed D S) Y := by
  let a := fun V : C => actFirstLeft
    (actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C)) V
  have hy : D.A ◁ (segmentClosed D S ⊗ₘ Y) ≫ a (D.T ⊗ R) =
      a (D.T ⊗ R) ≫ (segmentClosed D S ⊗ₘ Y) := by
    simp only [a, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [actFirstLeft_natural_snd, reassoc_of% actFirstLeft_natural_fst (segmentClosed_left D S)]
  have hinv : D.A ◁ (strandsIso D S (D.T ⊗ R)).inv ≫ actFirstLeft D.bimodule.actLeft _ =
      a (D.T ⊗ R) ≫ (strandsIso D S (D.T ⊗ R)).inv := by
    rw [← cancel_mono (strandsIso D S (D.T ⊗ R)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← strandsIso_left,
      MonoidalCategory.whiskerLeft_inv_hom_assoc]
  have key : ∀ {a b c d e g : C} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e}
      {f₅ : e ⟶ g} {la : D.A ⊗ a ⟶ a} {lb : D.A ⊗ b ⟶ b} {lc : D.A ⊗ c ⟶ c}
      {ld : D.A ⊗ d ⟶ d} {le : D.A ⊗ e ⟶ e} {lg : D.A ⊗ g ⟶ g},
      D.A ◁ f₁ ≫ lb = la ≫ f₁ → D.A ◁ f₂ ≫ lc = lb ≫ f₂ → D.A ◁ f₃ ≫ ld = lc ≫ f₃ →
      D.A ◁ f₄ ≫ le = ld ≫ f₄ → D.A ◁ f₅ ≫ lg = le ≫ f₅ →
      D.A ◁ (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ≫ lg = la ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ :=
    fun h₁ h₂ h₃ h₄ h₅ => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h₅, reassoc_of% h₄, reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₁]
  exact key (actFirstLeft_natural_snd ..) (strandsIso_left D S _) hy hinv
    (actFirstLeft_natural_snd ..)

/-- A segment closed and opened beside a linear map, through the closed segment. -/
theorem exists_segmentThrough_eq {Y : D.T ⊗ R ⟶ D.T ⊗ R}
    (hY : D.A ◁ Y ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ Y) :
    ∃ (Z : D.CrossingObject) (W : C) (q : D.T ⊗ R ⟶ Z.X ⊗ W)
      (O : (pipeObject D S ⊗ Z).X ⊗ W ⟶
        D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R)))))),
      D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft W = actFirstLeft D.bimodule.actLeft R ≫ q ∧
      segmentThrough D S (segmentClosed D S) Y =
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R ≫
          glueStrands D (segmentMap D S) (Y ≫ q) ≫ O ∧
      ∀ X : D.T ⊗ R ⟶ D.T ⊗ R,
        D.A ◁ X ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ X →
        segmentThrough D S (segmentClosed D S) (X ≫ Y) =
          D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R ≫
            glueStrands D (segmentMap D S) (X ≫ Y ≫ q) ≫ O := by
  obtain ⟨Z, q, o, hq, ho⟩ := exists_leftSection D R
  let O := CrossingObject.pairIncl (pipeObject D S) Z ▷ (D.T ⊗ R) ≫ (α_ _ _ _).hom ≫
    segmentUnmap D S ▷ _ ≫ (strandsIso D S _).inv ≫
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ o ≫ couponFront (flipRight D) R)
  have main : ∀ X : D.T ⊗ R ⟶ D.T ⊗ R,
      D.A ◁ X ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ X →
      segmentThrough D S (segmentClosed D S) X =
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R ≫
          glueStrands D (segmentMap D S) (X ≫ q) ≫ O := fun X hX => by
    have hXq : D.A ◁ (X ≫ q) ≫ actFirstLeft Z.bimodule.actLeft (D.T ⊗ R) =
        actFirstLeft D.bimodule.actLeft R ≫ X ≫ q := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hq, reassoc_of% hX]
    have e := segmentClose_open D (S := S) hXq o
    rw [Category.assoc X q o, ho, Category.comp_id, Category.assoc] at e
    exact e.symm
  refine ⟨Z, D.T ⊗ R, q, O, hq, main Y hY, fun X hX => ?_⟩
  rw [main (X ≫ Y) (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hY,
    reassoc_of% hX]), Category.assoc]

/-- **Closed segments one after the other.** -/
theorem segmentThrough_comp {X Y : D.T ⊗ R ⟶ D.T ⊗ R}
    (hX : D.A ◁ X ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ X)
    (hY : D.A ◁ Y ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ Y) :
    segmentThrough D S (segmentClosed D S) X ≫ segmentThrough D S (segmentClosed D S) Y =
      segmentThrough D S (segmentClosed D S) (X ≫ Y) := by
  obtain ⟨Z, W, q, O, hq, hY', hXY⟩ := exists_segmentThrough_eq D S hY
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T, f = flipLeft D := ⟨_, rfl⟩
  obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C), f = flipRight D := ⟨_, rfl⟩
  have hK : rT ≫ lT = contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
    subst hlT hrT; exact gapFlipBar_comp D
  have hYq : D.A ◁ (Y ≫ q) ≫ actFirstLeft Z.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ Y ≫ q := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hq, reassoc_of% hY]
  have hm : segmentClosed D S ≫ segmentMap D S = segmentMap D S := by
    simp only [segmentClosed, Category.assoc, segmentUnmap_map, Category.comp_id]
  have mid : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront rT R ≫
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫ glueStrands D (segmentMap D S) (Y ≫ q) =
        glueStrands D (segmentMap D S) (Y ≫ q) := by
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_comp, hK]
    exact couponFront_glueStrands D (segmentMap_right D S) hYq
  rw [hY', hXY X hX, segmentThrough, ← hlT, ← hrT]
  simp only [Category.assoc]
  rw [reassoc_of% mid]
  simp only [glueStrands, Category.assoc, Iso.inv_hom_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc, hm]

/-- A map between the flips at a gap moves into a closed segment before it. -/
theorem gapThrough_segmentThrough {Z Y : D.T ⊗ R ⟶ D.T ⊗ R}
    (hZ : D.A ◁ Z ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ Z)
    (hY : D.A ◁ Y ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ Y) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ gapThrough D Z ≫
        gapThrough D (segmentThrough D S (segmentClosed D S) Y) =
      gapThrough D (segmentThrough D S (segmentClosed D S) (Z ≫ Y)) := by
  obtain ⟨Z₀, W, q, O, hq, hY', hXY⟩ := exists_segmentThrough_eq D S hY
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T, f = flipLeft D := ⟨_, rfl⟩
  obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C), f = flipRight D := ⟨_, rfl⟩
  have hK : rT ≫ lT = contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
    subst hlT hrT; exact gapFlipBar_comp D
  have hYq : D.A ◁ (Y ≫ q) ≫ actFirstLeft Z₀.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ Y ≫ q := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hq, reassoc_of% hY]
  have mid : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront rT R ≫
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫ glueStrands D (segmentMap D S) (Y ≫ q) =
        glueStrands D (segmentMap D S) (Y ≫ q) := by
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_comp, hK]
    exact couponFront_glueStrands D (segmentMap_right D S) hYq
  have inner : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ gapThrough D Z ≫
      segmentThrough D S (segmentClosed D S) Y =
      segmentThrough D S (segmentClosed D S) (Z ≫ Y) := by
    rw [hY', hXY Z hZ, gapThrough, ← hlT, ← hrT]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% mid, whisker_glueStrands_assoc]
  conv_lhs => rw [gapThrough.eq_1 D (segmentThrough D S (segmentClosed D S) Y)]
  rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, inner, ← gapThrough]

/-- The closing and opening of the segments of a sweep. -/
theorem segmentsClose_open : ∀ {n : ℕ} (sl : Fin n → C),
    (D.A ◁ (segmentsClose D sl ≫ segmentsOpen D sl) ≫
        actFirstLeft D.bimodule.actLeft (listObj sweepObj (gapsTail D.T sl)) =
      actFirstLeft D.bimodule.actLeft (listObj sweepObj (gapsTail D.T sl)) ≫
        segmentsClose D sl ≫ segmentsOpen D sl) ∧
    (segmentsClose D sl ≫ segmentsOpen D sl) ≫ segmentsClose D sl ≫ segmentsOpen D sl =
      segmentsClose D sl ≫ segmentsOpen D sl
  | 0, sl => by
    have e : segmentsClose D sl ≫ segmentsOpen D sl = 𝟙 _ := coLeft_first D _
    rw [e]
    simp
  | n + 1, sl => by
    obtain ⟨hl, hi⟩ := segmentsClose_open fun s : Fin n => sl s.succ
    have e : segmentsClose D sl ≫ segmentsOpen D sl =
        (by exact segmentThrough D ((sl 0)ᘁ : C) (segmentClosed D ((sl 0)ᘁ : C))
              (segmentsClose D (fun s => sl s.succ) ≫ segmentsOpen D fun s => sl s.succ)) :=
      segmentClose_open D (segmentsClose_left D fun s : Fin n => sl s.succ)
        (segmentsOpen D fun s : Fin n => sl s.succ)
    rw [e]
    refine ⟨segmentThrough_left D _ _, ?_⟩
    exact (segmentThrough_comp D _ hl hl).trans (congrArg _ hi)

/-- The gaps closed and opened. -/
theorem gapsCloseOpen_eq {n : ℕ} (sl : Fin n → C) :
    gapsClose D sl ≫ gapsOpen D sl =
      (by exact gapThrough D (segmentsClose D sl ≫ segmentsOpen D sl)) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)

/-- **Closing and opening the gaps is idempotent.** -/
theorem gapsCloseOpen_idem {n : ℕ} (sl : Fin n → C) :
    (gapsClose D sl ≫ gapsOpen D sl) ≫ gapsClose D sl ≫ gapsOpen D sl =
      gapsClose D sl ≫ gapsOpen D sl := by
  have key : ∀ {R : C} (X : D.T ⊗ R ⟶ D.T ⊗ R),
      D.A ◁ X ≫ actFirstLeft D.bimodule.actLeft R = actFirstLeft D.bimodule.actLeft R ≫ X →
      X ≫ X = X → gapThrough D X ≫ gapThrough D X = gapThrough D X := fun {R} X hX hXX => by
    obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T, f = flipLeft D := ⟨_, rfl⟩
    obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C), f = flipRight D := ⟨_, rfl⟩
    have hK : rT ≫ lT = contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
      subst hlT hrT; exact gapFlipBar_comp D
    have hl : lT ≫ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft = lT :=
      hlT ▸ leftTurn_gap_contraction D
    simp only [gapThrough, ← hlT, ← hrT, Category.assoc]
    rw [couponFront_comp_assoc rT, hK, reassoc_of% couponFront_contraction_natural _ hX,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hXX]
    rw [← reassoc_of% couponFront_contraction_natural (dualActLeft D.bimodule.actLeft) hX,
      couponFront_comp_assoc, hl]
  obtain ⟨hl, hi⟩ := segmentsClose_open D sl
  rw [gapsCloseOpen_eq]
  exact key _ hl hi

/-- **The excursions of all windows are the gaps closed and opened.** -/
theorem gapsWindows_eq {n : ℕ} (sl : Fin (n + 2) → C) :
    gapsWindows D sl (n + 1) le_rfl = gapsClose D sl ≫ gapsOpen D sl := by
  have step : ∀ {m : ℕ} (u : Fin (m + 1) → C),
      segmentsClose D u ≫ segmentsOpen D u =
        (by exact segmentThrough D ((u 0)ᘁ : C) (segmentClosed D ((u 0)ᘁ : C))
              (segmentsClose D (fun s => u s.succ) ≫ segmentsOpen D fun s => u s.succ)) :=
    fun {m} u => segmentClose_open D (segmentsClose_left D fun s : Fin m => u s.succ)
      (segmentsOpen D fun s : Fin m => u s.succ)
  induction n with
  | zero =>
    rw [gapsCloseOpen_eq, step sl, step fun s => sl s.succ]
    refine (gapsWindows_succ D sl 0 le_rfl).trans ?_
    have hx : segmentsClose D (fun s : Fin 0 => sl s.succ.succ) ≫
        segmentsOpen D (fun s : Fin 0 => sl s.succ.succ) = 𝟙 _ := coLeft_first D _
    rw [hx]
    refine Eq.trans ?_ (windowExcursion_eq D _ _ _)
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    have w : ∀ A S : C, D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ 𝟙 A = 𝟙 _ := fun A S => by
      simp only [MonoidalCategory.whiskerLeft_id]
    exact w _ _
  | succ m ih =>
    let S : C := (sl 0)ᘁ
    let S' : C := (sl (Fin.succ 0))ᘁ
    let R := listObj sweepObj (gapsTail D.T fun s : Fin (m + 1) => sl s.succ.succ)
    let X := segmentsClose D (fun s : Fin (m + 1) => sl s.succ.succ) ≫
      segmentsOpen D fun s : Fin (m + 1) => sl s.succ.succ
    have hX : D.A ◁ X ≫ actFirstLeft D.bimodule.actLeft R =
        actFirstLeft D.bimodule.actLeft R ≫ X := (segmentsClose_open D _).1
    have ih' : gapsWindows D (fun s : Fin (m + 2) => sl s.succ) (m + 1) le_rfl =
        (by exact gapThrough D (segmentThrough D S' (segmentClosed D S') X)) :=
      (ih fun s : Fin (m + 2) => sl s.succ).trans
        ((gapsCloseOpen_eq D _).trans (congrArg _ (step fun s : Fin (m + 2) => sl s.succ)))
    have comb : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁
        gapThrough D (segmentThrough D S' (segmentClosed D S') X) ≫ windowExcursion D S S' R =
        gapThrough D (segmentThrough D S (segmentClosed D S)
          (segmentThrough D S' (segmentClosed D S') X)) := by
      rw [windowExcursion_eq, gapThrough_segmentThrough D S (segmentThrough_left D S' X)
        (segmentThrough_left D S' _), segmentThrough_comp D S' hX
          (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]),
        Category.comp_id]
    rw [gapsCloseOpen_eq, step sl, step fun s => sl s.succ]
    refine (gapsWindows_succ D sl (m + 1) le_rfl).trans ?_
    refine Eq.trans (congrArg (· ≫ _) ?_) comb
    exact congrArg (fun t => D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ t) ih'

end FurtherProofs.Orbifold

end
