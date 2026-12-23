/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterRow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeSweep

/-!
# A letter with the left slit below on a closed row

Before a closed window such a letter followed by the letter back is nothing, and the letter back
crosses the two pipes.  So the operator of a letter with the left slit below carries the closed
row to the inverse crossing of its two slots in `C_A`.

## Main results

* `FieldTheoryResults.Orbifold.letterOpBelow_rowClose`: the letter on the closed row.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Autonomous
open Braid.BraidGroup (adjSwap)
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The programme of a window between the gaps and segments of the sweep, the left slit below. -/
def gapsLetterBar {n : ℕ} (i : Fin (n - 1)) {sl' sl : Fin n → C}
    (h : ∀ s, sl' s = sl (adjSwap n i s)) :
    listObj sweepObj (gapsWord D.T sl') ⟶ listObj sweepObj (gapsWord D.T sl) :=
  (castIso sweepObj ((congrArg (gapsWord D.T) (funext h)).trans
      (gapsWord_windowEndBelow D.T i sl))).hom ≫
    listWhiskerLeft sweepObj (windowFront D.T i sl)
      (windowProgrammeBarOf D.T θ i sl (windowCoupons D false) (windowBack D.T i sl)) ≫
    (castIso sweepObj (gapsWord_windowStartBelow D.T i sl).symm).hom

/-- The programme of such a window in the sweep is behind the left corner. -/
theorem letterSweepBar_eq {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C) :
    letterSweepBar D.T θ i sl (windowCoupons D false) =
      (D.Tᘁ : C) ◁ gapsLetterBar D i (sl' := sl ∘ adjSwap n i) (sl := sl) fun _ => rfl := by
  simp only [gapsLetterBar, MonoidalCategory.whiskerLeft_comp, letterSweepBar]
  exact congrArg₂ (· ≫ ·) (castIso_cons' sweepObj _ _)
    (congrArg (_ ≫ ·) (castIso_cons' sweepObj _ _))

variable [IsIdempotentComplete C]

/-- **The programme with the left slit below carries two closed segments to the inverse crossing
of their pipes.** -/
theorem turnedProgrammeBar_crossing {S S' R W : C} {Z : D.CrossingObject}
    {q : D.T ⊗ R ⟶ Z.X ⊗ W}
    (hq : D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ q) :
    turnedProgrammeBar D S S' R ≫ windowClosed D S S' q =
      windowClosed D S' S q ≫
        (D.Tᘁ : C) ◁ (headCross false (pipeObject D S') (pipeObject D S) Z).1 ▷ W := by
  have hinv : (headCross true (pipeObject D S) (pipeObject D S') Z).1 ≫
      (headCross false (pipeObject D S') (pipeObject D S) Z).1 = 𝟙 _ := by
    have e : headCross true (pipeObject D S) (pipeObject D S') Z ≫
        headCross false (pipeObject D S') (pipeObject D S) Z = 𝟙 _ := by
      simp [headCross, cross, ← comp_whiskerRight_assoc]
    rw [← CrossingObject.comp_fst, e]
    rfl
  let X := (D.Tᘁ : C) ◁ (headCross true (pipeObject D S) (pipeObject D S') Z).1 ▷ W
  let X' := (D.Tᘁ : C) ◁ (headCross false (pipeObject D S') (pipeObject D S) Z).1 ▷ W
  have key := turnedProgramme_windowClosed D (windowAbsorbs D S S' R) hq
  calc
    _ = turnedProgrammeBar D S S' R ≫ (windowClosed D S S' q ≫ X) ≫ X' := by
      simp only [X, X', Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← comp_whiskerRight, hinv, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
      exact congrArg (_ ≫ ·) (Category.comp_id _).symm
    _ = _ := by
      rw [← key]
      simp only [Category.assoc]
      rw [reassoc_of% turnedProgrammeBar_windowClosed D q]

/-- **A letter with the left slit below carries the closed gaps and segments to the inverse
crossing of its slots.** -/
theorem gapsLetterBar_gapsClose : ∀ {n : ℕ} (i : Fin (n - 1)) (sl' sl : Fin n → C)
    (h : ∀ s, sl' s = sl (adjSwap n i s)),
    gapsLetterBar D i h ≫ gapsClose D sl = gapsClose D sl' ≫ (D.Tᘁ : C) ◁
      (slotCross i false (a := fun s => pipeObject D ((sl s)ᘁ : C))
        (b := fun s => pipeObject D ((sl' s)ᘁ : C))
        fun s => congrArg (fun x => pipeObject D (xᘁ : C)) (h s)).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C))
  | 0, i, _, _, _ => i.elim0
  | 1, i, _, _, _ => i.elim0
  | n + 2, ⟨0, hi⟩, sl', sl, h => by
    obtain ⟨s₀, s₁, t, rfl⟩ : ∃ s₀ s₁ t, sl' = Fin.cons s₀ (Fin.cons s₁ t) :=
      ⟨sl' 0, sl' (Fin.succ 0), fun s => sl' s.succ.succ, by
        funext s; exact Fin.cases rfl (fun s => Fin.cases rfl (fun _ => rfl) s) s⟩
    obtain rfl : s₀ = sl (Fin.succ 0) := (h 0).trans (congrArg sl (Equiv.swap_apply_left _ _))
    obtain rfl : s₁ = sl 0 := (h (Fin.succ 0)).trans (congrArg sl (Equiv.swap_apply_right _ _))
    obtain rfl : t = fun s => sl s.succ.succ := funext fun s => (h s.succ.succ).trans
      (congrArg sl (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
    have key := turnedProgrammeBar_crossing D (S := ((sl 0)ᘁ : C))
      (S' := ((sl (Fin.succ 0))ᘁ : C)) (segmentsClose_left D fun s : Fin n => sl s.succ.succ)
    refine Eq.trans ?_ (key.trans ?_)
    · exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))
    · refine congrArg (fun t => _ ≫ (D.Tᘁ : C) ◁ t ▷ _) (congrArg Subtype.val ?_)
      simp only [slotCross]
      refine (Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_)
      change 𝟙 _ = (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ slotsMap fun s : Fin n => 𝟙 _))
      simp only [slotsMap_id, id_tensorHom_id]
  | n + 2, ⟨i + 1, hi⟩, sl', sl, h => by
    obtain ⟨s, t, rfl⟩ : ∃ s t, sl' = Fin.cons s t :=
      ⟨sl' 0, fun s => sl' s.succ, (Fin.cons_self_tail sl').symm⟩
    obtain rfl : s = sl 0 := (h 0).trans
      (congrArg sl (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
    have h' : ∀ s, t s = sl (adjSwap (n + 1) ⟨i, by omega⟩ s).succ := fun s =>
      (h s.succ).trans (congrArg sl (adjSwap_succ_apply i (by omega) s))
    have ih := gapsLetterBar_gapsClose (n := n + 1) ⟨i, by omega⟩ t (fun s => sl s.succ) h'
    have e : gapsLetterBar D (n := n + 2) ⟨i + 1, hi⟩ h =
        (by exact D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁
          gapsLetterBar D (n := n + 1) ⟨i, by omega⟩ h') := by
      have key : ∀ (pre : List (SweepLetter C)) {u v v' w : List (SweepLetter C)} (a : u = v)
          (G : listObj sweepObj v ⟶ listObj sweepObj v') (b : v' = w) (a' : pre ++ u = pre ++ v)
          (b' : pre ++ v' = pre ++ w),
          (castIso sweepObj a').hom ≫ listWhiskerLeft sweepObj pre G ≫
              (castIso sweepObj b').hom =
            listWhiskerLeft sweepObj pre
              ((castIso sweepObj a).hom ≫ G ≫ (castIso sweepObj b).hom) := by
        intro pre u v v' w a G b a' b'
        subst a b
        simp
      exact key (gapWord D.T ++ slotWord D.T (sl 0)) _ _ _ _ _
    rw [e, gapsClose_succ]
    refine (whisker_segmentClose D ((sl 0)ᘁ : C) ih _).trans ?_
    refine congrArg₂ (fun a b => a ≫ (D.Tᘁ : C) ◁ b ▷ _)
      (gapsClose_succ D (Fin.cons (sl 0) t)).symm (congrArg Subtype.val ?_)
    simp only [slotCross]
    exact (MonoidalCategory.id_tensorHom _ _).symm

/-- **The operator of a letter with the left slit below carries the closed row to the inverse
crossing of its two slots.** -/
theorem letterOpBelow_rowClose {n : ℕ} (i : Fin (n - 1)) (sl : Fin n → C) :
    letterOp θ D.T (i, false) sl (windowCoupons D false) ≫ rowClose D sl =
      rowClose D (sl ∘ adjSwap n i) ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (slotCross i false (a := fun s => pipeObject D ((sl s)ᘁ : C))
          (b := fun s => pipeObject D (((sl ∘ adjSwap n i) s)ᘁ : C))
          fun _ => rfl).1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  have chain : ∀ {U V U' V' Z Z' : C} {L : U' ⟶ U} {a : U ⟶ V} {a' : U' ⟶ V'} {m : V' ⟶ V}
      {g : V ⟶ Z} {g' : V' ⟶ Z'} {c : Z' ⟶ Z}, L ≫ a = a' ≫ m → m ≫ g = g' ≫ c →
      L ≫ a ≫ g = (a' ≫ g') ≫ c := fun h₁ h₂ => by rw [reassoc_of% h₁, h₂, Category.assoc]
  refine chain ((letterOpBelow_sweepMap D.T θ i sl _).trans
    (congrArg (_ ≫ ·) (letterSweepBar_eq D i sl))) ?_
  exact (MonoidalCategory.whiskerLeft_comp ..).symm.trans ((congrArg _
    (gapsLetterBar_gapsClose D i _ sl fun _ => rfl)).trans (MonoidalCategory.whiskerLeft_comp ..))

end FieldTheoryResults.Orbifold

end
