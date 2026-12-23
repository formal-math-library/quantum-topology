/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WindowAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.LoopAbsorb

/-!
# A letter absorbs what closing its window leaves

With the coupons of the book, the programme of a letter with the left slit above absorbs the three
contractions left by the flips to the pipes, so it carries two closed segments to the crossing of
their pipes.

## Main results

* `FieldTheoryResults.Orbifold.windowAbsorbs`: the absorption.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M M' N N' : C}

/-- A coupon of the first two of several objects is linear when it is linear on the two. -/
theorem whiskerLeft_couponFront_actFirstLeft {l : A ⊗ M ⟶ M} {l' : A ⊗ M' ⟶ M'}
    {n : M ⊗ N ⟶ M' ⊗ N'} (hn : actFirstLeft l N ≫ n = A ◁ n ≫ actFirstLeft l' N') (R : C) :
    A ◁ couponFront n R ≫ actFirstLeft l' (N' ⊗ R) =
      actFirstLeft l (N ⊗ R) ≫ couponFront n R :=
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ n ≫ actFirstLeft l' N') ▷ R ⊗≫ 𝟙 _ := by
      simp only [couponFront, actFirstLeft]; monoidal
    _ = _ := by rw [← hn]; simp only [couponFront, actFirstLeft]; monoidal

end Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The programme of a letter with the left slit above absorbs what closing its window
leaves.** -/
theorem windowAbsorbs (S S' R : C) : WindowAbsorbs D S S' R where
  first := window_absorb_gap_left D (Aᵢ := S) (A₂ := (D.Tᘁ : C)) (A₇ := D.T) (Aⱼ := S') R
  middle := by
    obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
        f = leftTurn θ D.T (sideVertex D) := ⟨_, rfl⟩
    obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C),
        f = rightTurn θ D.T (sideVertexBar D) := ⟨_, rfl⟩
    let P := turnedProgramme D S S' R
    have slit : D.T ◁ (D.Tᘁ : C) ◁
        slitFlip (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) _ ≫
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront rT _ ≫ P =
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront rT _ ≫ P := by
      subst hrT
      have e := window_absorb_slit D (Aᵢ := S) (A₂ := (D.Tᘁ : C)) (A₇ := D.T) (Aⱼ := S') R
      exact (congrArg (_ ≫ ·) (Category.assoc ..).symm).trans ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ _) e).trans (Category.assoc ..)))
    have gap : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (lT ≫ rT) _ ≫ P = P := by
      subst hlT hrT
      exact window_absorb_gap_middle D (Aᵢ := S) (A₂ := (D.Tᘁ : C)) (A₇ := D.T) (Aⱼ := S') R
    have key : D.T ◁ (D.Tᘁ : C) ◁ (D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
        slitFlip (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) _ ≫
          D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront rT _) ≫ P = P := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [slit]
      simpa only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
        couponFront_comp] using gap
    subst hlT hrT
    exact key
  last := by
    obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
        f = leftTurn θ D.T (sideVertex D) := ⟨_, rfl⟩
    obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C),
        f = rightTurn θ D.T (sideVertexBar D) := ⟨_, rfl⟩
    let P := turnedProgramme D S S' R
    have hl : actFirstLeft (dualActRight θ (D.actAt 1)) D.T ≫ rT =
        D.A ◁ rT ≫ actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) := by
      subst hrT; exact (isCrossing_gapFlip D).left
    have slot : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft)
          ((D.Tᘁ : C) ⊗ R) ≫ P = P :=
      window_absorb_slot D (Aᵢ := S) (A₂ := (D.Tᘁ : C)) (A₇ := D.T) (Aⱼ := S') R
    have gap : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁
        (D.Tᘁ : C) ◁ couponFront (lT ≫ rT) R ≫ P = P := by
      subst hlT hrT
      exact window_absorb_gap_right D (Aᵢ := S) (A₂ := (D.Tᘁ : C)) (A₇ := D.T) (Aⱼ := S') R
    have key : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁
        ((D.Tᘁ : C) ◁ couponFront lT R ≫
          couponFront (contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)))
              _ ≫
            (D.Tᘁ : C) ◁ couponFront rT R) ≫ P = P := by
      rw [couponFront_contraction_natural _ (whiskerLeft_couponFront_actFirstLeft hl R)]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [slot]
      simpa only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
        couponFront_comp] using gap
    subst hlT hrT
    rw [dualFlip_vertexBar_vertex]
    exact key

end FieldTheoryResults.Orbifold

end
