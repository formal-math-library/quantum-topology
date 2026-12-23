/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapFlip

/-!
# The segments of a sweep close linearly

The closed segments are linear on the left, so the contraction of a dual line with the line at the
left of closed segments is one with their product.  Between two segments the product absorbs it,
and at a gap the flip to the left does.

## Main results

* `FieldTheoryResults.Orbifold.glueStrands_left`, `segmentsClose_left`: linearity on the left.
* `FieldTheoryResults.Orbifold.couponFront_glueStrands`: the product absorbs the contraction.
* `FieldTheoryResults.Orbifold.gapFlipBar_comp`, `leftTurn_gap_contraction`: the flips of a gap.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairIncl pairProj_incl pairIncl_proj
  pairProj_left)
open DefectTQFT.BookCells (couponFront)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Contraction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N Z W R : C} [FrobeniusObj A]

/-- A contraction of the first two of several objects. -/
theorem couponFront_contraction (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N) (R : C) :
    couponFront (contraction r l) R = contraction r (actFirstLeft l R) := by
  rw [← coRight_contraction r (actFirstLeft l R), ← coRight_contraction r l]
  simp only [couponFront, actFirstLeft]
  monoidal

/-- A contraction passes a linear map of the objects behind. -/
@[reassoc]
theorem couponFront_contraction_natural (r : M ⊗ A ⟶ M) {l : A ⊗ N ⟶ N} {lZ : A ⊗ Z ⟶ Z}
    {q : N ⊗ R ⟶ Z ⊗ W} (hq : A ◁ q ≫ actFirstLeft lZ W = actFirstLeft l R ≫ q) :
    couponFront (contraction r l) R ≫ M ◁ q = M ◁ q ≫ couponFront (contraction r lZ) W := by
  rw [couponFront_contraction, couponFront_contraction, ← MonoidalCategory.id_tensorHom]
  exact (contraction_natural (by simp) hq).symm

omit [FrobeniusObj A] in
/-- A left action on the first of two objects is an action. -/
theorem mul_actFirstLeft [MonObj A] {l : A ⊗ M ⟶ M}
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (N : C) :
    μ[A] ▷ (M ⊗ N) ≫ actFirstLeft l N =
      (α_ A A (M ⊗ N)).hom ≫ A ◁ actFirstLeft l N ≫ actFirstLeft l N := by
  simp only [actFirstLeft]
  calc
    _ = 𝟙 _ ⊗≫ (μ[A] ▷ M ≫ l) ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [mul_l]; monoidal

end Contraction

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The two flips at a gap, the other way**, are the contraction of the dual line and the line. -/
theorem gapFlipBar_comp :
    rightTurn θ D.T (sideVertexBar D) ≫ leftTurn θ D.T (sideVertex D) =
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft := by
  obtain ⟨-, hl, -⟩ := turnWeight_linear D
  let z := turnWeight D
  let c := contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft
  have hc : transpose D.T (D.Tᘁ : C) D.vertexBar ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex =
      c := dualLine_comp_bar D 1
  have e : ((D.Tᘁ : C) ◁ z.hom ≫ transpose D.T (D.Tᘁ : C) D.vertexBar ≫ z.inv ▷ (D.Tᘁ : C)) ≫
      z.hom ▷ (D.Tᘁ : C) ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ (D.Tᘁ : C) ◁ z.inv =
      c := by
    simp only [Category.assoc, inv_hom_whiskerRight_assoc]
    rw [reassoc_of% hc, ← whiskerLeft_comp_contraction D hl, whiskerLeft_hom_inv_assoc]
  rw [rightTurn_sideVertexBar_eq, leftTurn_sideVertex_eq]
  exact e

/-- The flip to the left at a gap absorbs the contraction behind it. -/
theorem leftTurn_gap_contraction :
    leftTurn θ D.T (sideVertex D) ≫
        contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft =
      leftTurn θ D.T (sideVertex D) := by
  obtain ⟨-, hl, -⟩ := turnWeight_linear D
  let z := turnWeight D
  have h : dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
      contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft =
      dualStrandBar D (D.sheetBimodule 1) D.vertex := (isCrossingBar_dualLine D 1).comp_below
  have e : (z.hom ▷ (D.Tᘁ : C) ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
      (D.Tᘁ : C) ◁ z.inv) ≫ contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft =
      z.hom ▷ (D.Tᘁ : C) ≫ dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
        (D.Tᘁ : C) ◁ z.inv := by
    simp only [Category.assoc]
    rw [whiskerLeft_comp_contraction D hl, reassoc_of% h]
  rw [leftTurn_sideVertex_eq]
  exact e

/-- The strands of a segment carry the action of their first line. -/
theorem strandsIso_left (S R : C) :
    D.A ◁ (strandsIso D S R).hom ≫
        actFirstLeft (actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C)) R =
      actFirstLeft D.bimodule.actLeft _ ≫ (strandsIso D S R).hom := by
  simp only [strandsIso, actFirstLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

/-- The strands of a segment carry a coupon behind their last line. -/
theorem whisker_strandsIso (S : C) {R R' : C} (f : (D.Tᘁ : C) ⊗ R ⟶ (D.Tᘁ : C) ⊗ R') :
    D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫ (strandsIso D S R').hom =
      (strandsIso D S R).hom ≫ (α_ (D.T ⊗ innerPipe D S) (D.Tᘁ : C) R).hom ≫
        (D.T ⊗ innerPipe D S) ◁ f ≫ (α_ _ _ R').inv := by
  simp only [strandsIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

variable [IsIdempotentComplete C] {S R R' W : C} {P Z : D.CrossingObject}
  {π : pipeStrands D S ⟶ P.X}

/-- What happens behind a segment happens before the map of the others. -/
@[reassoc]
theorem whisker_glueStrands (t : R ⟶ R') (q : R' ⟶ Z.X ⊗ W) :
    D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ t ≫ glueStrands D π q =
      glueStrands D π (t ≫ q) := by
  have e : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ t ≫ (strandsIso D S R').hom =
      (strandsIso D S R).hom ≫ pipeStrands D S ◁ t := by
    simp only [strandsIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    monoidal
  simp only [glueStrands]
  rw [reassoc_of% e, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A map of the strands of a segment is before their map. -/
@[reassoc]
theorem strandsIso_glueStrands {S' : C} (h : pipeStrands D S' ⟶ pipeStrands D S)
    (q : R ⟶ Z.X ⊗ W) :
    (strandsIso D S' R).hom ≫ h ▷ R ≫ (strandsIso D S R).inv ≫ glueStrands D π q =
      glueStrands D (h ≫ π) q := by
  simp only [glueStrands, Iso.inv_hom_id_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- **Glued strands are linear on the left.** -/
theorem glueStrands_left
    (hπ : D.A ◁ π ≫ P.bimodule.actLeft =
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) ≫ π)
    (q : R ⟶ Z.X ⊗ W) :
    D.A ◁ glueStrands D π q ≫ actFirstLeft (P ⊗ Z).bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft _ ≫ glueStrands D π q := by
  have hp : D.A ◁ pairProj P Z ▷ W ≫ actFirstLeft (P ⊗ Z).bimodule.actLeft W =
      actFirstLeft (actFirstLeft P.bimodule.actLeft Z.X) W ≫ pairProj P Z ▷ W :=
    actFirstLeft_natural_fst (pairProj_left P Z) W
  have ha : D.A ◁ (α_ P.X Z.X W).inv ≫ actFirstLeft (actFirstLeft P.bimodule.actLeft Z.X) W =
      actFirstLeft P.bimodule.actLeft (Z.X ⊗ W) ≫ (α_ P.X Z.X W).inv := by
    simp only [actFirstLeft]; monoidal
  have ht : D.A ◁ (π ⊗ₘ q) ≫ actFirstLeft P.bimodule.actLeft (Z.X ⊗ W) =
      actFirstLeft (actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C)) R ≫
        (π ⊗ₘ q) := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actFirstLeft_natural_snd, reassoc_of% actFirstLeft_natural_fst hπ]
  have key : ∀ {a b c d e : C} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {f₃ : c ⟶ d} {f₄ : d ⟶ e}
      {la : D.A ⊗ a ⟶ a} {lb : D.A ⊗ b ⟶ b} {lc : D.A ⊗ c ⟶ c} {ld : D.A ⊗ d ⟶ d}
      {le : D.A ⊗ e ⟶ e}, D.A ◁ f₁ ≫ lb = la ≫ f₁ → D.A ◁ f₂ ≫ lc = lb ≫ f₂ →
      D.A ◁ f₃ ≫ ld = lc ≫ f₃ → D.A ◁ f₄ ≫ le = ld ≫ f₄ →
      D.A ◁ (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ le = la ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ := fun h₁ h₂ h₃ h₄ => by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h₄, reassoc_of% h₃, reassoc_of% h₂, reassoc_of% h₁]
  exact key (strandsIso_left D S R) ht ha hp

/-- **The product absorbs the contraction between a segment and the closed segments behind.** -/
theorem couponFront_glueStrands
    (hπ : π ▷ D.A ≫ P.bimodule.actRight =
      actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ innerPipe D S) ≫ π)
    {q : D.T ⊗ R ⟶ Z.X ⊗ W}
    (hq : D.A ◁ q ≫ actFirstLeft Z.bimodule.actLeft W =
      actFirstLeft D.bimodule.actLeft R ≫ q) :
    D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁
        couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) R ≫
      glueStrands D π q = glueStrands D π q := by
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
  have hn := contraction_natural (f := π) (g := q) hπ hq
  have ha : contraction P.bimodule.actRight (actFirstLeft Z.bimodule.actLeft W) ≫
      (α_ P.X Z.X W).inv =
      (α_ P.X Z.X W).inv ≫ contraction P.bimodule.actRight Z.bimodule.actLeft ▷ W := by
    rw [← couponFront_contraction]; simp [couponFront]
  have hp : contraction P.bimodule.actRight Z.bimodule.actLeft ≫ pairProj P Z = pairProj P Z := by
    rw [← pairProj_incl, Category.assoc, pairIncl_proj, Category.comp_id]
  simp only [glueStrands]
  rw [reassoc_of% whisker_strandsIso, reassoc_of% e, ← reassoc_of% hn, reassoc_of% ha]
  exact congrArg (fun t => _ ≫ _ ≫ _ ≫ t) ((comp_whiskerRight _ _ W).symm.trans
    (congrArg (· ▷ W) hp))

/-- **The closed segments are linear on the left.** -/
theorem segmentsClose_left : ∀ {n : ℕ} (sl : Fin n → C),
    D.A ◁ segmentsClose D sl ≫
        actFirstLeft (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).bimodule.actLeft _ =
      actFirstLeft D.bimodule.actLeft (listObj sweepObj (gapsTail D.T sl)) ≫ segmentsClose D sl
  | 0, sl => by
    let lR := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)
    have h : D.A ◁ coLeft lR ≫ (α_ D.A D.A (D.T ⊗ (D.T ⊗ 𝟙_ C))).inv ≫
        μ[D.A] ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) = lR ≫ coLeft lR :=
      (coLeft_contraction μ[D.A] lR).trans
        (act_coLeft (mul_actFirstLeft D.bimodule.mul_actLeft _)).symm
    exact h
  | n + 1, sl => by
    have key : ∀ {a b c : C} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {la : D.A ⊗ a ⟶ a} {lb : D.A ⊗ b ⟶ b}
        {lc : D.A ⊗ c ⟶ c}, D.A ◁ f₁ ≫ lb = la ≫ f₁ → D.A ◁ f₂ ≫ lc = lb ≫ f₂ →
        D.A ◁ (f₁ ≫ f₂) ≫ lc = la ≫ f₁ ≫ f₂ := fun h₁ h₂ => by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [h₂, reassoc_of% h₁]
    exact key (actFirstLeft_natural_snd D.bimodule.actLeft _)
      (glueStrands_left D (segmentMap_left D ((sl 0)ᘁ : C)) _)

end FieldTheoryResults.Orbifold

end
