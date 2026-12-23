/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Excursion.LetterTarget
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Excursion.SegmentFactors
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeRow

/-!
# The excursion of a window is the window closed and opened

The four letters of the excursion of a window carry the window closed onto the two pipes to
itself, and absorb at their target what closing and opening the window leaves.  So their operator
is the window closed and opened.

## Main definitions

* `FurtherProofs.Orbifold.gapThrough`, `segmentThrough`: a map between the two flips at a gap,
  and a map of the strands of a segment beside one of what stands behind it.
* `FurtherProofs.Orbifold.windowExcursion`: the four letters.

## Main results

* `FurtherProofs.Orbifold.segmentClose_open`: a segment closed and opened in front of others.
* `FurtherProofs.Orbifold.windowExcursion_eq`: **the excursion is the window closed and opened.**
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairIncl)
open DefectTQFT.BookCells (couponFront)
open FieldTheoryResults.Orbifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The flip to the left at a gap. -/
abbrev flipLeft : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T :=
  leftTurn θ D.T (sideVertex D)

/-- The flip back to the right at a gap. -/
abbrev flipRight : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C) :=
  rightTurn θ D.T (sideVertexBar D)

/-- A map of what stands behind a gap, between the two flips at it. -/
def gapThrough {R : C} (Z : D.T ⊗ R ⟶ D.T ⊗ R) :
    D.T ⊗ ((D.Tᘁ : C) ⊗ R) ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ R) :=
  couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Z ≫
    couponFront (flipRight D) R

/-- A map of the strands of a segment beside a map of what stands behind it, between the flips at
the gap that follows. -/
def segmentThrough (S : C) {R : C} (y : pipeStrands D S ⟶ pipeStrands D S)
    (Y : D.T ⊗ R ⟶ D.T ⊗ R) :
    D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))) ⟶
      D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))) :=
  D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R ≫
    (strandsIso D S (D.T ⊗ R)).hom ≫ (y ⊗ₘ Y) ≫ (strandsIso D S (D.T ⊗ R)).inv ≫
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipRight D) R

section Strands

variable (S R : C)

/-- A contraction of the first two lines before the strands of a segment. -/
theorem head_strandsIso :
    couponFront (contraction (D.actAt 0) D.bimodule.actLeft)
        (S ⊗ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ R))) ≫ (strandsIso D S R).hom =
      (strandsIso D S R).hom ≫ headContraction D S ▷ R := by
  simp only [strandsIso, headContraction, couponFront, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom]
  monoidal

/-- A coupon of the last two lines before the strands of a segment. -/
theorem onTail_strandsIso (h : (D.Tᘁ : C) ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ (D.Tᘁ : C)) :
    D.T ◁ D.T ◁ S ◁ couponFront h R ≫ (strandsIso D S R).hom =
      (strandsIso D S R).hom ≫ onTail D.T (D.T ⊗ S) h ▷ R := by
  simp only [strandsIso, onTail, couponFront, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

/-- A coupon round a slit before the strands of a segment. -/
theorem slitFlip_strandsIso (f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) :
    D.T ◁ slitFlip f S (D.Tᘁ : C) R ≫ (strandsIso D S R).hom =
      (strandsIso D S R).hom ≫ slitAround D S f ▷ R := by
  simp only [slitFlip_eq_acrossMiddle, slitAround, strandsIso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom]
  monoidal

/-- The contraction of the outer lines, passed in front, before the strands of a segment. -/
theorem outer_strandsIso :
    (D.T ◁ (D.T ◁ passFrontInv (D.Tᘁ : C) S ((D.Tᘁ : C) ⊗ R) ≫ passFrontInv (D.Tᘁ : C) D.T _) ≫
      couponFront (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) _ ≫
        D.T ◁ (passFront (D.Tᘁ : C) D.T _ ≫ D.T ◁ passFront (D.Tᘁ : C) S ((D.Tᘁ : C) ⊗ R))) ≫
          (strandsIso D S R).hom =
      (strandsIso D S R).hom ≫ outerContraction D S ▷ R := by
  have hinv : ∀ A B X : C, passFrontInv A B X = couponFront (β_ A B).inv X := fun _ _ _ => rfl
  simp only [strandsIso, outerContraction, contraction_actFirstRight, hinv, passFront_eq,
    couponFront, crossLeftwards, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
  monoidal

end Strands

section Through

variable {S R : C}

/-- What passes the flip at a gap into a map passes between the flips. -/
theorem comp_gapThrough {c : D.T ⊗ ((D.Tᘁ : C) ⊗ R) ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ R)}
    {Z Z' : D.T ⊗ R ⟶ D.T ⊗ R}
    (h : c ≫ couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Z =
      couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Z') :
    c ≫ gapThrough D Z = gapThrough D Z' := by
  simp only [gapThrough]
  rw [reassoc_of% h]

/-- The flip at a gap absorbs the contraction of its two lines. -/
theorem gap_through {R' : C} (Y : D.T ⊗ R ⟶ R') :
    couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) R ≫
        couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Y =
      couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Y := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  have above : contraction (D.actAt 0) (dualActRight θ (D.actAt 1)) ≫ lT = lT :=
    hlT ▸ (isCrossingBar_gapFlip D).above_comp
  rw [← hlT, couponFront_comp_assoc, above]

/-- What passes a gap behind a segment passes it in front of the gap before. -/
theorem behind_through {f : D.T ⊗ ((D.Tᘁ : C) ⊗ R) ⟶ D.T ⊗ ((D.Tᘁ : C) ⊗ R)}
    {Y Y' : D.T ⊗ R ⟶ D.T ⊗ R}
    (h : f ≫ couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Y =
      couponFront (flipLeft D) R ≫ (D.Tᘁ : C) ◁ Y')
    (y : pipeStrands D S ⟶ pipeStrands D S) :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫
        couponFront (flipLeft D) _ ≫ (D.Tᘁ : C) ◁ segmentThrough D S y Y =
      couponFront (flipLeft D) _ ≫ (D.Tᘁ : C) ◁ segmentThrough D S y Y' := by
  have e : ∀ X : D.T ⊗ R ⟶ D.T ⊗ R, (strandsIso D S (D.T ⊗ R)).hom ≫ (y ⊗ₘ X) =
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ X ≫ (strandsIso D S (D.T ⊗ R)).hom ≫
        y ▷ (D.T ⊗ R) := fun X => by
    rw [MonoidalCategory.tensorHom_def']
    simp only [strandsIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    monoidal
  rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => couponFront _ _ ≫ (D.Tᘁ : C) ◁ t) ?_
  simp only [segmentThrough]
  rw [reassoc_of% e Y, reassoc_of% e Y']
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    h]

variable (y : pipeStrands D S ⟶ pipeStrands D S) (Y : D.T ⊗ R ⟶ D.T ⊗ R)

/-- A coupon moved onto the strands of a segment. -/
theorem segmentThrough_of_strands {x : pipeStrands D S ⟶ pipeStrands D S}
    {c c' : _ ⟶ _}
    (hc : c ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R =
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R ≫ c')
    (hs : c' ≫ (strandsIso D S (D.T ⊗ R)).hom = (strandsIso D S (D.T ⊗ R)).hom ≫ x ▷ _) :
    c ≫ segmentThrough D S y Y = segmentThrough D S (x ≫ y) Y := by
  simp only [segmentThrough]
  rw [reassoc_of% hc, reassoc_of% hs, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

/-- **The contraction at the start of a segment** moves onto its strands. -/
theorem head_through :
    D.T ◁ couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ ≫
        couponFront (flipLeft D) _ ≫ (D.Tᘁ : C) ◁ segmentThrough D S y Y =
      couponFront (flipLeft D) _ ≫
        (D.Tᘁ : C) ◁ segmentThrough D S (headContraction D S ≫ y) Y := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  have hr : actSecondRight (dualActLeft D.bimodule.actLeft) D.T ≫ lT =
      lT ▷ D.A ≫ actSecondRight (D.actAt 0) (D.Tᘁ : C) :=
    hlT ▸ (isCrossingBar_gapFlip D).right
  rw [← segmentThrough_of_strands D y Y (whisker_couponFront _ _).symm
    (head_strandsIso D S (D.T ⊗ R)), ← hlT, reassoc_of% couponFront_contraction_second _ hr,
    MonoidalCategory.whiskerLeft_comp]

/-- **The contraction at the end of a segment** moves onto its strands. -/
theorem tail_through :
    D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ ≫
        couponFront (flipLeft D) _ ≫ (D.Tᘁ : C) ◁ segmentThrough D S y Y =
      couponFront (flipLeft D) _ ≫
        (D.Tᘁ : C) ◁ segmentThrough D S (tailContraction D S ≫ y) Y := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  have hl : actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ lT =
      D.A ◁ lT ≫ actFirstLeft (dualActRight θ (D.actAt 1)) D.T :=
    hlT ▸ (isCrossingBar_gapFlip D).left
  rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => couponFront _ _ ≫ (D.Tᘁ : C) ◁ t)
    (segmentThrough_of_strands D y Y ?_ (onTail_strandsIso D S (D.T ⊗ R) _))
  simp only [← MonoidalCategory.whiskerLeft_comp, ← hlT, couponFront_contraction_first _ hl]

/-- **The contraction round the slit of a segment** moves onto its strands. -/
theorem slit_through :
    D.T ◁ (D.Tᘁ : C) ◁
        endPast (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) D.T R ≫
        couponFront (flipLeft D) _ ≫ (D.Tᘁ : C) ◁ segmentThrough D S y Y =
      couponFront (flipLeft D) _ ≫
        (D.Tᘁ : C) ◁ segmentThrough D S (slitContraction D S ≫ y) Y := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  have h₅ : actFirstLeft (dualActRight θ (D.actAt 0)) D.T ≫
      ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) = D.A ◁ ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) ≫
        actFirstLeft (dualActRight θ (D.actAt 0)) D.T :=
    hlT ▸ leftTurn_cross_first D.isRibbon false (sideVertex_firstSecond D)
  have hp : passFrontInv D.T (D.Tᘁ : C) R ≫ couponFront lT R =
      couponFront ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) R := couponFront_comp _ _ _
  rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => couponFront _ _ ≫ (D.Tᘁ : C) ◁ t)
    (segmentThrough_of_strands D y Y ?_ (slitFlip_strandsIso D S (D.T ⊗ R) _))
  simp only [← MonoidalCategory.whiskerLeft_comp, ← hlT]
  refine congrArg (D.T ◁ ·) ?_
  simp only [endPast, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hp]
  rw [slitFlip_coupon (couponFront_contraction_first _ h₅), ← Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp, passFront_eq, couponFront_comp,
    Iso.hom_inv_id_assoc]

/-- **The contraction of the outer lines of a segment** moves onto its strands. -/
theorem outer_through :
    outerPast (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) (D.Tᘁ : C) D.T S _ ≫
        couponFront (flipLeft D) _ ≫ (D.Tᘁ : C) ◁ segmentThrough D S y Y =
      couponFront (flipLeft D) _ ≫
        (D.Tᘁ : C) ◁ segmentThrough D S (outerContraction D S ≫ y) Y := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  have h₀ : actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) =
      ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) ▷ D.A ≫ actSecondRight (D.actAt 1) (D.Tᘁ : C) :=
    hlT ▸ leftTurn_passBack D
  have e := outerPast_coupon (A := D.T)
    (k := contraction (D.actAt 1) (dualActRight θ (D.actAt 1)))
    (k' := contraction (D.actAt 1) (dualActRight θ (D.actAt 1)))
    (couponFront_contraction_second _ h₀) S (D.T ⊗ ((D.Tᘁ : C) ⊗ R))
  rw [Iso.hom_inv_id_assoc] at e
  rw [← hlT, reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (fun t => _ ≫ (D.Tᘁ : C) ◁ t)
    (segmentThrough_of_strands D y Y ?_ (outer_strandsIso D S (D.T ⊗ R)))
  have p₁ : ∀ {V V' : C} (t : V ⟶ V'),
      D.T ◁ D.T ◁ passFront (D.Tᘁ : C) S V ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ t =
        D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S ◁ t ≫ D.T ◁ D.T ◁ passFront (D.Tᘁ : C) S V' := fun t => by
    simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFront]
  have p₂ : ∀ {V V' : C} (t : V ⟶ V'),
      D.T ◁ passFront (D.Tᘁ : C) D.T (S ⊗ V) ≫ D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S ◁ t =
        D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ t ≫ D.T ◁ passFront (D.Tᘁ : C) D.T (S ⊗ V') := fun t => by
    simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFront]
  have p₃ : ∀ {V V' : C} (t : V ⟶ V'),
      D.T ◁ passFrontInv (D.Tᘁ : C) D.T (S ⊗ V) ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ t =
        D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S ◁ t ≫ D.T ◁ passFrontInv (D.Tᘁ : C) D.T (S ⊗ V') :=
    fun t => by simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFrontInv]
  have p₄ : ∀ {V V' : C} (t : V ⟶ V'),
      D.T ◁ D.T ◁ passFrontInv (D.Tᘁ : C) S V ≫ D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S ◁ t =
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ t ≫ D.T ◁ D.T ◁ passFrontInv (D.Tᘁ : C) S V' :=
    fun t => by simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFrontInv]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hlT]
  rw [p₁, reassoc_of% p₂, ← whisker_couponFront_assoc, reassoc_of% p₃, reassoc_of% p₄]

end Through

/-- The two flips at a gap and a segment left plain are the contraction at the gap. -/
theorem gapThrough_segmentThrough_id (S : C) {R : C} (Y : D.T ⊗ R ⟶ D.T ⊗ R) :
    gapThrough D (segmentThrough D S (𝟙 _) Y) =
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ gapThrough D Y ≫
        couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  obtain ⟨rT, hrT⟩ : ∃ f : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C),
      f = flipRight D := ⟨_, rfl⟩
  have hc : lT ≫ rT = contraction (D.actAt 0) (dualActRight θ (D.actAt 1)) := by
    subst hlT hrT; exact gapFlip_comp D
  have mid : (strandsIso D S (D.T ⊗ R)).hom ≫ (𝟙 _ ⊗ₘ Y) ≫ (strandsIso D S (D.T ⊗ R)).inv =
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ Y := by
    rw [id_tensorHom]
    simp only [strandsIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  simp only [gapThrough, segmentThrough, ← hlT, ← hrT, reassoc_of% mid]
  simp only [← MonoidalCategory.whiskerLeft_comp D.T (D.T ◁ _),
    ← MonoidalCategory.whiskerLeft_comp D.T (S ◁ _), ← MonoidalCategory.whiskerLeft_comp S,
    ← MonoidalCategory.whiskerLeft_comp (D.Tᘁ : C) ((D.Tᘁ : C) ◁ _),
    ← MonoidalCategory.whiskerLeft_comp (D.Tᘁ : C) (couponFront lT _)]
  rw [← whisker_couponFront_assoc, couponFront_comp, hc]

/-- **The four letters of the excursion of a window.** -/
def windowExcursion (S S' R : C) :
    D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) ⟶
      D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) :=
  turnedProgramme D S S' R ≫ turnedProgrammeBar D S S' R ≫ turnedProgrammeBar D S' S R ≫
    turnedProgramme D S' S R

variable [IsIdempotentComplete C]

/-- **A segment closed and opened in front of others.** -/
theorem segmentClose_open {S R W : C} {Z : D.CrossingObject} {q : D.T ⊗ R ⟶ Z.X ⊗ W}
    (hq : D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ q) (o : Z.X ⊗ W ⟶ D.T ⊗ R) :
    (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (flipLeft D) R ≫
        glueStrands D (segmentMap D S) q) ≫
      pairIncl (pipeObject D S) Z ▷ W ≫ (α_ _ _ _).hom ≫ segmentUnmap D S ▷ _ ≫
        (strandsIso D S _).inv ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ o ≫
          couponFront (flipRight D) R) =
      segmentThrough D S (segmentClosed D S) (q ≫ o) := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = flipLeft D := ⟨_, rfl⟩
  have hl : lT ≫ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft = lT :=
    hlT ▸ leftTurn_gap_contraction D
  let P := pipeObject D S
  let dl := dualActLeft D.bimodule.actLeft
  have e : (α_ (D.T ⊗ innerPipe D S) (D.Tᘁ : C) (D.T ⊗ R)).hom ≫
      (D.T ⊗ innerPipe D S) ◁ couponFront (contraction dl D.bimodule.actLeft) R ≫
        (α_ _ _ _).inv =
      contraction (actSecondRight dl (D.T ⊗ innerPipe D S))
        (actFirstLeft D.bimodule.actLeft R) := by
    rw [← coRight_contraction dl D.bimodule.actLeft, ← coRight_contraction,
      coRight_actSecondRight]
    simp only [couponFront, actFirstLeft]
    monoidal
  have hn := contraction_natural (f := segmentMap D S) (g := q) (segmentMap_right D S) hq
  have ha : contraction P.bimodule.actRight (actFirstLeft Z.bimodule.actLeft W) =
      (α_ P.X Z.X W).inv ≫ (pairProj P Z ≫ pairIncl P Z) ▷ W ≫ (α_ P.X Z.X W).hom := by
    rw [CrossingObject.pairProj_incl, ← couponFront_contraction]
    simp [couponFront]
  have core : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫
      (glueStrands D (segmentMap D S) q ≫ pairIncl P Z ▷ W ≫ (α_ _ _ _).hom) =
      D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫
        (strandsIso D S (D.T ⊗ R)).hom ≫ (segmentMap D S ⊗ₘ q) := by
    have g : glueStrands D (segmentMap D S) q ≫ pairIncl P Z ▷ W ≫ (α_ _ _ _).hom =
        (strandsIso D S (D.T ⊗ R)).hom ≫ (segmentMap D S ⊗ₘ q) ≫
          contraction P.bimodule.actRight (actFirstLeft Z.bimodule.actLeft W) := by
      rw [ha, comp_whiskerRight]
      simp only [glueStrands, Category.assoc]
      rfl
    rw [g, hn, ← reassoc_of% e, ← reassoc_of% whisker_strandsIso]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_comp, hl, dl]
  have last : ∀ {V : C} (u : P.X ⟶ pipeStrands D S) (t : Z.X ⊗ W ⟶ V),
      u ▷ (Z.X ⊗ W) ≫ (strandsIso D S (Z.X ⊗ W)).inv ≫
          D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ t =
        (u ⊗ₘ t) ≫ (strandsIso D S V).inv := fun u t => by
    simp only [MonoidalCategory.tensorHom_def, strandsIso, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv]
    monoidal
  simp only [segmentThrough, ← hlT, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% core, reassoc_of% last, tensorHom_comp_tensorHom_assoc]
  rfl

/-- What a left linear map can be followed back from: the coaction of the first line. -/
theorem exists_leftSection (R : C) :
    ∃ (Z : D.CrossingObject) (q : D.T ⊗ R ⟶ Z.X ⊗ (D.T ⊗ R)) (o : Z.X ⊗ (D.T ⊗ R) ⟶ D.T ⊗ R),
      D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft (D.T ⊗ R) =
        actFirstLeft D.bimodule.actLeft R ≫ q ∧ q ≫ o = 𝟙 _ := by
  let l := actFirstLeft D.bimodule.actLeft R
  refine ⟨𝟙_ D.CrossingObject, coLeft (A := D.A) l, l, ?_, coLeft_act D.comul_mul
    (by simp [l, actFirstLeft, ← comp_whiskerRight, D.bimodule.one_actLeft])
    (mul_actFirstLeft D.bimodule.mul_actLeft _)⟩
  exact (coLeft_contraction μ[D.A] l).trans
    (act_coLeft (mul_actFirstLeft D.bimodule.mul_actLeft _)).symm

variable (S S' R : C)

/-- A closed segment behind a gap is linear on the left. -/
theorem segmentClose_left {W : C} {Z : D.CrossingObject} {q : D.T ⊗ R ⟶ Z.X ⊗ W}
    (X : C) (g : X ⟶ D.T ⊗ R) :
    D.A ◁ (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ g ≫ glueStrands D (segmentMap D S) q) ≫
        actFirstLeft (pipeObject D S ⊗ Z).bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft _ ≫
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ g ≫ glueStrands D (segmentMap D S) q := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    glueStrands_left D (segmentMap_left D S), reassoc_of% actFirstLeft_natural_snd]

/-- The excursion of a window carries it closed to itself. -/
theorem windowExcursion_windowClosed {W : C} {Z : D.CrossingObject} {q : D.T ⊗ R ⟶ Z.X ⊗ W}
    (hq : D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ q) :
    windowExcursion D S S' R ≫ windowClosed D S S' q = windowClosed D S S' q := by
  have e : headCross true (pipeObject D S) (pipeObject D S') Z ≫
      headCross false (pipeObject D S') (pipeObject D S) Z = 𝟙 _ := by
    simp [headCross, cross, ← comp_whiskerRight_assoc]
  have hinv : (headCross true (pipeObject D S) (pipeObject D S') Z).1 ≫
      (headCross false (pipeObject D S') (pipeObject D S) Z).1 = 𝟙 _ := by
    rw [← CrossingObject.comp_fst, e]
    rfl
  simp only [windowExcursion, Category.assoc]
  rw [turnedProgrammeBar_windowClosed D (S := S') (S' := S) q, turnedProgrammeBar_crossing D hq,
    reassoc_of% turnedProgramme_windowClosed D (windowAbsorbs D S S' R) hq]
  simp only [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hinv, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id]
  exact Category.comp_id _

/-- **The excursion of a window is the window closed and opened.** -/
theorem windowExcursion_eq :
    windowExcursion D S S' R =
      gapThrough D (segmentThrough D S (segmentClosed D S)
        (segmentThrough D S' (segmentClosed D S') (𝟙 (D.T ⊗ R)))) := by
  let E := windowExcursion D S S' R
  let Φ := fun (y : pipeStrands D S ⟶ pipeStrands D S) (y' : pipeStrands D S' ⟶ pipeStrands D S') =>
    gapThrough D (segmentThrough D S y (segmentThrough D S' y' (𝟙 (D.T ⊗ R))))
  let yL := outerContraction D S ≫ tailContraction D S
  let yR := headContraction D S' ≫ slitContraction D S'
  have leftHead := fun y y' => comp_gapThrough D
    (head_through D (S := S) y (segmentThrough D S' y' (𝟙 (D.T ⊗ R))))
  have leftTail := fun y y' => comp_gapThrough D
    (tail_through D (S := S) y (segmentThrough D S' y' (𝟙 (D.T ⊗ R))))
  have leftSlit := fun y y' => comp_gapThrough D
    (slit_through D (S := S) y (segmentThrough D S' y' (𝟙 (D.T ⊗ R))))
  have leftOuter := fun y y' => comp_gapThrough D
    (outer_through D (S := S) y (segmentThrough D S' y' (𝟙 (D.T ⊗ R))))
  have rightHead := fun y y' => comp_gapThrough D
    (behind_through D (S := S) (head_through D (S := S') y' (𝟙 (D.T ⊗ R))) y)
  have rightTail := fun y y' => comp_gapThrough D
    (behind_through D (S := S) (tail_through D (S := S') y' (𝟙 (D.T ⊗ R))) y)
  have rightSlit := fun y y' => comp_gapThrough D
    (behind_through D (S := S) (slit_through D (S := S') y' (𝟙 (D.T ⊗ R))) y)
  have rightOuter := fun y y' => comp_gapThrough D
    (behind_through D (S := S) (outer_through D (S := S') y' (𝟙 (D.T ⊗ R))) y)
  have back : turnedProgrammeBar D S' S R ≫ turnedProgramme D S' S R ≫ Φ yL yR = Φ yL yR := by
    refine Eq.trans ?_ (window_back_absorbed D (A₂ := (D.Tᘁ : C)) (Aᵢ := S') (A₇ := D.T)
      (Aⱼ := S) (R := R) (Φ := Φ yL yR) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    · exact comp_gapThrough D (gap_through D _)
    · exact comp_gapThrough D (behind_through D (S := S)
        (behind_through D (S := S') (gap_through D (𝟙 (D.T ⊗ R))) yR) yL)
    · exact comp_gapThrough D (behind_through D (S := S) (gap_through D _) yL)
    · exact (rightSlit yL yR).trans (congrArg (Φ yL) (slit_headSlit D S'))
    · exact (rightHead yL yR).trans (congrArg (Φ yL) (head_headSlit D S'))
    · exact (leftOuter yL yR).trans (congrArg (Φ · yR) (outer_outerTail D S))
    · exact (leftTail yL yR).trans (congrArg (Φ · yR) (tail_outerTail D S))
  have absorbed : E ≫ Φ yL yR = E := by
    have last : ∀ {c : _ ⟶ _}, turnedProgramme D S' S R ≫ c = turnedProgramme D S' S R →
        E ≫ c = E := fun hc => by
      simp only [E, windowExcursion, Category.assoc, hc]
    have gaps : E ≫ Φ (𝟙 _) (𝟙 _) = E := by
      have hc : gapThrough D (𝟙 (D.T ⊗ R)) =
          couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) R := by
        simp only [gapThrough, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (couponFront_comp _ _ _).trans (congrArg (couponFront · R) (gapFlip_comp D))
      simp only [Φ, gapThrough_segmentThrough_id, hc, MonoidalCategory.whiskerLeft_comp,
        Category.assoc]
      rw [reassoc_of% last (turnedProgramme_absorb_last D S' S R),
        reassoc_of% last (turnedProgramme_absorb_middle D S' S R),
        last (turnedProgramme_absorb_first D S' S R)]
    have e : Φ yL yR = _ := (leftOuter _ yR).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% last (turnedProgramme_absorb_leftOuter D S' S R)]
    have e : Φ (tailContraction D S) yR = _ :=
      (congrArg (Φ · yR) (Category.comp_id _).symm).trans (leftTail (𝟙 _) yR).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% last (turnedProgramme_absorb_leftTail D S' S R)]
    have e : Φ (𝟙 _) yR = _ := (rightHead (𝟙 _) _).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% last (turnedProgramme_absorb_rightHead D S' S R)]
    have e : Φ (𝟙 _) (slitContraction D S') = _ :=
      (congrArg (Φ (𝟙 _)) (Category.comp_id _).symm).trans (rightSlit (𝟙 _) (𝟙 _)).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% last (turnedProgramme_absorb_rightSlit D S' S R)]
    exact gaps
  have closed : ∃ (V : C) (c : _ ⟶ V) (o : V ⟶ _), Φ (segmentClosed D S) (segmentClosed D S') =
      c ≫ o ∧ windowExcursion D S S' R ≫ c = c ∧
        turnedProgrammeBar D S' S R ≫ turnedProgramme D S' S R ≫ c = c := by
    obtain ⟨Z, q, l, hq, ho⟩ := exists_leftSection D R
    let o₁ := pairIncl (pipeObject D S') Z ▷ (D.T ⊗ R) ≫ (α_ _ _ _).hom ≫
      segmentUnmap D S' ▷ _ ≫ (strandsIso D S' _).inv ≫ D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁
        ((D.Tᘁ : C) ◁ l ≫ couponFront (flipRight D) R)
    let o₂ := pairIncl (pipeObject D S) (pipeObject D S' ⊗ Z) ▷ (D.T ⊗ R) ≫ (α_ _ _ _).hom ≫
      segmentUnmap D S ▷ _ ≫ (strandsIso D S _).inv ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁
        ((D.Tᘁ : C) ◁ o₁ ≫ couponFront (flipRight D) _)
    refine ⟨_, windowClosed D S S' q,
      (D.Tᘁ : C) ◁ o₂ ≫ couponFront (flipRight D) _, ?_,
      windowExcursion_windowClosed D S S' R hq,
      turnedProgrammeBar_windowClosed D (S := S') (S' := S) q⟩
    have inner := segmentClose_open D (S := S') hq l
    rw [ho] at inner
    have hq₁ := segmentClose_left D S' (W := D.T ⊗ R) (q := q) R _ (g := 𝟙 _)
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hq₁
    have hq₂ : D.A ◁ (D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁
          couponFront (flipLeft D) R ≫
            glueStrands D (segmentMap D S') q) ≫
        actFirstLeft (pipeObject D S' ⊗ Z).bimodule.actLeft (D.T ⊗ R) =
      actFirstLeft D.bimodule.actLeft _ ≫ D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁
          couponFront (flipLeft D) R ≫
            glueStrands D (segmentMap D S') q := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hq₁,
        reassoc_of% actFirstLeft_natural_snd]
    have outer := segmentClose_open D (S := S) hq₂ o₁
    rw [inner] at outer
    simp only [Φ, ← outer, o₂, gapThrough, windowClosed, flipLeft, flipRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
        (Category.assoc _ _ _)))).symm
  obtain ⟨V, c, o, hK, hc, hback⟩ := closed
  have front : E ≫ Φ (segmentClosed D S) (segmentClosed D S') = E ≫ Φ yL yR := by
    have hback' : turnedProgrammeBar D S' S R ≫ turnedProgramme D S' S R ≫
        Φ (segmentClosed D S) (segmentClosed D S') =
        Φ (segmentClosed D S) (segmentClosed D S') := by
      rw [hK, reassoc_of% hback]
    simp only [E, windowExcursion, Category.assoc, hback', back]
    refine congrArg (_ ≫ ·) ?_
    simp only [segmentClosed_eq_left D S, segmentClosed_eq_right D S', Category.assoc]
    have e : Φ (headContraction D S ≫ slitContraction D S ≫ yL)
        (outerContraction D S' ≫ tailContraction D S' ≫ yR) = _ := (leftHead _ _).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% turnedProgrammeBar_absorb_leftHead D S S' R]
    have e : Φ (slitContraction D S ≫ yL)
        (outerContraction D S' ≫ tailContraction D S' ≫ yR) = _ := (leftSlit _ _).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% turnedProgrammeBar_absorb_leftSlit D S S' R]
    have e : Φ yL (outerContraction D S' ≫ tailContraction D S' ≫ yR) = _ :=
      (rightOuter _ _).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% turnedProgrammeBar_absorb_rightOuter D S S' R]
    have e : Φ yL (tailContraction D S' ≫ yR) = _ := (rightTail _ _).symm
    refine (congrArg (_ ≫ ·) e).trans ?_
    rw [reassoc_of% turnedProgrammeBar_absorb_rightTail D S S' R]
  have fixed : E ≫ Φ (segmentClosed D S) (segmentClosed D S') =
      Φ (segmentClosed D S) (segmentClosed D S') := by rw [hK, reassoc_of% hc]
  exact (absorbed.symm.trans front.symm).trans fixed

end FurtherProofs.Orbifold

end
