/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowOpen
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentLinear

/-!
# A segment closed and opened as four contractions

The map of a segment to its pipe followed by the map back is the product of four contractions of
its strands: of the first line with the line inside, round the slit, of the outer lines, and of
the two dual lines.  The products in which a letter absorbs them are recorded.

## Main definitions

* `FurtherProofs.Orbifold.segmentClosed`: a segment closed and opened.

## Main results

* `FurtherProofs.Orbifold.segmentClosed_eq_left`, `segmentClosed_eq_right`: the products.
* `FurtherProofs.Orbifold.outer_outerTail`, `tail_outerTail`, `head_headSlit`, `slit_headSlit`:
  what the two halves absorb.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open FieldTheoryResults.Orbifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (S : C)

/-- The contraction round the slit of a segment. -/
abbrev slitContraction : pipeStrands D S ⟶ pipeStrands D S :=
  slitAround D S (contraction (D.actAt 0) (dualActRight θ (D.actAt 0)))

/-- The contraction of the two dual lines of a segment. -/
abbrev tailContraction : pipeStrands D S ⟶ pipeStrands D S :=
  onTail D.T (D.T ⊗ S)
    (contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)))

/-- The weights and the flip of the dual lines of a segment. -/
def segmentFlip : pipeStrands D S ⟶ pipeStrands D S :=
  ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).invᘁ) ≫
    onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar)

/-- The flip of the dual lines of a segment undone and the weights undone. -/
def segmentUnflip : pipeStrands D S ⟶ pipeStrands D S :=
  onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) ≫
    ((outerWeight D).inv ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).homᘁ)

/-- The gluing of the inner strands, among the strands of a segment. -/
abbrev innerGluing : pipeStrands D S ⟶ pipeStrands D S :=
  (D.T ◁ innerGlue D S) ▷ (D.Tᘁ : C)

/-- A contraction of the first line commutes with one of the two dual lines. -/
theorem headContraction_onTail (g : (D.Tᘁ : C) ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ (D.Tᘁ : C)) :
    headContraction D S ≫ onTail D.T (D.T ⊗ S) g =
      onTail D.T (D.T ⊗ S) g ≫ headContraction D S := by
  simp only [headContraction, onTail]
  calc
    _ = 𝟙 _ ⊗≫ (contraction (D.actAt 0) D.bimodule.actLeft ▷
          (S ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ≫ (D.T ⊗ D.T) ◁ S ◁ g) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The contraction of the first line passes the weights and the flip. -/
theorem headContraction_segmentFlip :
    headContraction D S ≫ segmentFlip D S = segmentFlip D S ≫ headContraction D S := by
  let c := contraction (D.actAt 0) D.bimodule.actLeft
  let ow := (outerWeight D).hom
  let s := (D.sheetWeight 0).invᘁ
  have hc : c ≫ ow ▷ D.T = ow ▷ D.T ≫ c :=
    (whiskerRight_comp_contraction D (actAt_outerWeight D 0)).symm
  have hw : headContraction D S ≫ (ow ▷ innerPipe D S ⊗ₘ s) =
      (ow ▷ innerPipe D S ⊗ₘ s) ≫ headContraction D S := by
    simp only [headContraction, MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (c ≫ ow ▷ D.T) ▷ (S ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
          (D.T ⊗ D.T) ◁ (S ◁ ((D.Tᘁ : C) ◁ s)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ow ▷ D.T ▷ (S ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
          (c ▷ (S ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ≫
            (D.T ⊗ D.T) ◁ (S ◁ ((D.Tᘁ : C) ◁ s))) ⊗≫ 𝟙 _ := by rw [hc]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [segmentFlip, reassoc_of% hw, headContraction_onTail, Category.assoc]

/-- The contraction round the slit passes the weights and the flip to the inner gluing. -/
theorem slitContraction_segmentFlip :
    slitContraction D S ≫ segmentFlip D S = segmentFlip D S ≫ innerGluing D S := by
  let K := contraction (D.actAt 0) (dualActRight θ (D.actAt 0))
  let s := (D.sheetWeight 0).invᘁ
  have hK : K ≫ D.T ◁ s = D.T ◁ s ≫ K :=
    (whiskerLeft_comp_contraction D (dualActRight_sheetWeightInv D)).symm
  have ha : ((outerWeight D).hom ▷ innerPipe D S) ▷ (D.Tᘁ : C) ≫ slitAround D S K =
      slitAround D S K ≫ ((outerWeight D).hom ▷ innerPipe D S) ▷ (D.Tᘁ : C) := by
    simp only [slitAround]
    calc
      _ = 𝟙 _ ⊗≫ ((outerWeight D).hom ▷ (D.T ⊗ ((S ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C))) ≫
          D.T ◁ acrossMiddle (S ⊗ (D.Tᘁ : C)) K) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hw : slitAround D S K ≫ ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) =
      ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫ slitAround D S K := by
    rw [MonoidalCategory.tensorHom_def', ← slitAround_whiskerLeft D S s,
      reassoc_of% slitAround_comp, hK, Category.assoc, ha, reassoc_of% slitAround_comp]
  simp only [segmentFlip, Category.assoc]
  rw [reassoc_of% hw, contraction_onTail]

/-- The contraction of the outer lines passes the weights and the flip to the outer gluing. -/
theorem outerContraction_segmentFlip :
    outerContraction D S ≫ segmentFlip D S = segmentFlip D S ≫ pipeGlue D S 0 := by
  let ow := (outerWeight D).hom
  let T' : C := (D.Tᘁ : C)
  let h := dualFlip D D.vertexBar
  let s := (D.sheetWeight 0).invᘁ
  let r := actFirstRight true (D.actAt 1) (D.T ⊗ S)
  let c := contraction r (dualActRight θ (D.actAt 1))
  have hc : c ≫ ow ▷ (D.T ⊗ S) ▷ T' = ow ▷ (D.T ⊗ S) ▷ T' ≫ c :=
    (whiskerRight_comp_contraction D
      (actFirstRight_natural_fst true (actAt_outerWeight D 1) (D.T ⊗ S))).symm
  have hw : outerContraction D S ≫ (ow ▷ innerPipe D S ⊗ₘ s) =
      (ow ▷ innerPipe D S ⊗ₘ s) ≫ outerContraction D S := by
    simp only [outerContraction, MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (c ≫ ow ▷ (D.T ⊗ S) ▷ T') ▷ T' ⊗≫ (D.T ⊗ (D.T ⊗ S) ⊗ T') ◁ s ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ ow ▷ (D.T ⊗ S) ▷ T' ▷ T' ⊗≫ (c ▷ T' ≫ ((D.T ⊗ (D.T ⊗ S)) ⊗ T') ◁ s) ⊗≫
          𝟙 _ := by rw [hc]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  let g := h ≫ (β_ T' T').inv
  have hg : actFirstLeft (dualActRight θ (D.actAt 1)) T' ≫ g =
      D.A ◁ g ≫ actFirstLeft (dualActRight θ (D.actAt 1)) T' := by
    simp only [g, h, ← halfTurn_eq_dualFlip]
    exact halfTurn_passBack D
  have hn : outerContraction D S ≫ onTail D.T (D.T ⊗ S) g =
      onTail D.T (D.T ⊗ S) g ≫ outerContraction D S := by
    simp only [outerContraction, onTail]
    calc
      _ = 𝟙 _ ⊗≫ (couponFront c (T' ⊗ 𝟙_ C) ≫
          (D.T ⊗ (D.T ⊗ S)) ◁ couponFront g (𝟙_ C)) ⊗≫ 𝟙 _ := by
        simp only [couponFront, T']; monoidal
      _ = _ := by
        rw [couponFront_contraction_first r hg (𝟙_ C)]; simp only [couponFront, T']; monoidal
  rw [segmentFlip, reassoc_of% hw, Category.assoc, pipeGlue_zero_eq,
    reassoc_of% onTail_comp D.T (D.T ⊗ S), ← reassoc_of% hn, onTail_comp]
  simp [g, h, T', ow, s]

/-- The weights and the flip absorb behind them the contraction of the two dual lines on the
first sheet. -/
theorem segmentFlip_contraction :
    segmentFlip D S ≫ onTail D.T (D.T ⊗ S)
        (contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0))) =
      segmentFlip D S := by
  have e : dualFlip D D.vertexBar ≫
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0)) =
        dualFlip D D.vertexBar := by
    rw [← transpose_transpose_contraction D.isRibbon D.symmetric]
    exact (transpose_transpose_comp (contraction (D.actAt 0) D.bimodule.actLeft)
      D.vertexBar).symm.trans (congrArg (dualFlip D) (contraction_vertexBar D))
  rw [segmentFlip, Category.assoc, onTail_comp, e]

/-- The second gluing of a pipe is the inner gluing and two contractions. -/
theorem pipeGlue_one_eq :
    pipeGlue D S 1 = innerGluing D S ≫ headContraction D S ≫ onTail D.T (D.T ⊗ S)
        (contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0))) ∧
      innerGluing D S ≫ headContraction D S = headContraction D S ≫ innerGluing D S := by
  let l := (innerBimodule D S).actLeft
  let c' := contraction (D.actAt 0) l
  have e : headContraction D S = c' ▷ (D.Tᘁ : C) := by
    simp only [headContraction, c', l, innerBimodule, pairBimodule, passBimodule,
      sheetBimodule, ← coRight_contraction, actFirstLeft]
    monoidal
  have hg : D.T ◁ innerGlue D S ≫ c' = c' ≫ D.T ◁ innerGlue D S :=
    whiskerLeft_snd_contraction_comm (P := D.sheetBimodule 0) (isPartCrossing_inner D S).left
  constructor
  · simp only [pipeGlue, Matrix.cons_val_one, Matrix.cons_val_fin_one, glue, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, innerGluing, e, comp_whiskerRight,
      Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    simp only [pairBimodule, innerBimodule, dualBimodule, sheetBimodule, onTail,
      contraction_actSecondRight]
  · simp only [innerGluing, e, ← comp_whiskerRight, hg]

/-- The second gluing behind the weights and the flip. -/
theorem segmentFlip_pipeGlue_one :
    segmentFlip D S ≫ pipeGlue D S 1 =
        slitContraction D S ≫ headContraction D S ≫ segmentFlip D S ∧
      segmentFlip D S ≫ pipeGlue D S 1 =
        headContraction D S ≫ slitContraction D S ≫ segmentFlip D S := by
  obtain ⟨h₁, h₂⟩ := pipeGlue_one_eq D S
  constructor
  · rw [h₁, ← reassoc_of% slitContraction_segmentFlip, ← reassoc_of% headContraction_segmentFlip,
      segmentFlip_contraction]
  · rw [h₁, reassoc_of% h₂, ← reassoc_of% headContraction_segmentFlip,
      ← reassoc_of% slitContraction_segmentFlip, segmentFlip_contraction]

/-- The weights and the flip done and undone are the contraction of the two dual lines. -/
theorem segmentFlip_unflip : segmentFlip D S ≫ segmentUnflip D S = tailContraction D S := by
  let T' : C := (D.Tᘁ : C)
  let s := (D.sheetWeight 0).invᘁ
  let c := contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1))
  have hs : T' ◁ s ≫ c = c ≫ T' ◁ s :=
    whiskerLeft_comp_contraction D (whiskerLeft_rightAdjointMate_dualActRight D.isRibbon
      (actAt_sheetWeight_inv D 0 1))
  have hw : ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫ tailContraction D S =
      tailContraction D S ≫ ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) := by
    simp only [tailContraction, onTail, MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T')) ⊗≫
          D.T ◁ (D.T ⊗ S) ◁ (T' ◁ s ≫ c) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T')) ≫
          D.T ◁ (D.T ⊗ S) ◁ c) ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (T' ◁ s) ⊗≫ 𝟙 _ := by rw [hs]; monoidal
      _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ⊗ S) ◁ c ⊗≫ ((outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T')) ≫
          D.T ◁ (D.T ⊗ S) ◁ (T' ◁ s)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by monoidal
  simp only [segmentFlip, segmentUnflip, Category.assoc]
  rw [reassoc_of% onTail_comp D.T (D.T ⊗ S), dualFlip_vertexBar_vertex, reassoc_of% hw,
    MonoidalCategory.tensorHom_comp_tensorHom, ← comp_whiskerRight,
    ← comp_rightAdjointMate]
  simp [tailContraction]

/-- The contraction of the two dual lines before the weights and the flip. -/
theorem tailContraction_segmentFlip :
    tailContraction D S ≫ segmentFlip D S = segmentFlip D S := by
  let T' : C := (D.Tᘁ : C)
  let s := (D.sheetWeight 0).invᘁ
  let c := contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1))
  have hs : c ≫ T' ◁ s = T' ◁ s ≫ c :=
    (whiskerLeft_comp_contraction D (whiskerLeft_rightAdjointMate_dualActRight D.isRibbon
      (actAt_sheetWeight_inv D 0 1))).symm
  simp only [segmentFlip, tailContraction, onTail, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ⊗ S) ◁ c ≫ (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T'))) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ (T' ◁ s ≫ dualFlip D D.vertexBar) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T')) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ ((c ≫ T' ◁ s) ≫ dualFlip D D.vertexBar) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [hs, Category.assoc, contraction_dualFlip_vertexBar]; monoidal

/-- The contraction round a slit commutes with that of the two dual lines. -/
theorem slitContraction_tailContraction :
    slitContraction D S ≫ tailContraction D S = tailContraction D S ≫ slitContraction D S := by
  let T' : C := (D.Tᘁ : C)
  let d := dualActRight θ (D.actAt 0)
  let g : T' ⊗ T' ⟶ T' ⊗ T' := halfTurn θ D.T (D.vertexBar ≫ (β_ D.T D.T).inv)
  let g' : T' ⊗ T' ⟶ T' ⊗ T' := halfTurn θ D.T ((β_ D.T D.T).hom ≫ D.vertex)
  let q := g ≫ g'
  have hv : actSecondRight (D.actAt 0) D.T ≫ ((β_ D.T D.T).hom ≫ D.vertex) =
      ((β_ D.T D.T).hom ≫ D.vertex) ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := by
    rw [comp_whiskerRight, Category.assoc, ← vertex_actFirstRight D, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ D.vertex) (actSecondRight_cross (ov := false) (D.actAt 0) D.T)
  have hq : actFirstLeft d T' ≫ q = D.A ◁ q ≫ actFirstLeft d T' := by
    have key : ∀ a b : T' ⊗ T' ⟶ T' ⊗ T',
        actFirstLeft d T' ≫ a = D.A ◁ a ≫ actFirstLeft d T' →
        actFirstLeft d T' ≫ b = D.A ◁ b ≫ actFirstLeft d T' →
        actFirstLeft d T' ≫ (a ≫ b) = D.A ◁ (a ≫ b) ≫ actFirstLeft d T' := fun a b ha hb => by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hb, reassoc_of% ha]
    exact key g g' (halfTurn_first D.isRibbon (vertexBar_passBack D))
      (halfTurn_first D.isRibbon hv)
  have hconj : contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)) =
      (β_ T' T').hom ≫ q ≫ (β_ T' T').inv := by
    have e₁ : g = (β_ T' T').inv ≫ dualFlip D D.vertexBar := by
      simp only [g, halfTurn_eq_transpose]
      rw [← transpose_transpose_braiding_inv, transpose_transpose_comp]
      rfl
    have e₂ : g' ≫ (β_ T' T').inv = dualFlip D D.vertex := by
      simp only [g', halfTurn_eq_transpose, dualFlip]
      rw [← transpose_transpose_braiding_inv, ← transpose_transpose_comp, Iso.inv_hom_id_assoc]
    simp only [q, Category.assoc, e₂, e₁, Iso.hom_inv_id_assoc, dualFlip_vertexBar_vertex]
  let K := contraction (actFirstRight false (D.actAt 0) S) d
  have hK := couponFront_contraction_first (actFirstRight false (D.actAt 0) S) hq (𝟙_ C)
  have eS : slitContraction D S = 𝟙 _ ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').hom ⊗≫
      D.T ◁ couponFront K (T' ⊗ 𝟙_ C) ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').inv ⊗≫ 𝟙 _ := by
    simp only [slitContraction, slitAround, acrossMiddle, K, d, contraction_actFirstRight,
      couponFront, crossLeftwards, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_left_inv, T']
    monoidal
  have eT : tailContraction D S = 𝟙 _ ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').hom ⊗≫
      D.T ◁ ((D.T ⊗ S) ◁ couponFront q (𝟙_ C)) ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').inv ⊗≫ 𝟙 _ := by
    simp only [tailContraction, hconj, onTail, couponFront]
    monoidal
  rw [eS, eT]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').hom ⊗≫
        D.T ◁ couponFront K (T' ⊗ 𝟙_ C) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ ((β_ T' T').inv ≫ (β_ T' T').hom) ⊗≫
        D.T ◁ ((D.T ⊗ S) ◁ couponFront q (𝟙_ C)) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').inv ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').hom ⊗≫
        D.T ◁ (couponFront K (T' ⊗ 𝟙_ C) ≫ (D.T ⊗ S) ◁ couponFront q (𝟙_ C)) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').inv ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').hom ⊗≫
        D.T ◁ ((D.T ⊗ S) ◁ couponFront q (𝟙_ C)) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ ((β_ T' T').inv ≫ (β_ T' T').hom) ⊗≫
        D.T ◁ couponFront K (T' ⊗ 𝟙_ C) ⊗≫
        D.T ◁ (D.T ⊗ S) ◁ (β_ T' T').inv ⊗≫ 𝟙 _ := by
      rw [hK, Iso.inv_hom_id]; monoidal
    _ = _ := by monoidal

/-- The contraction round a slit commutes with that of the first two lines. -/
theorem slitContraction_headContraction :
    slitContraction D S ≫ headContraction D S = headContraction D S ≫ slitContraction D S := by
  let T' : C := (D.Tᘁ : C)
  let I := S ⊗ T'
  let x := acrossMiddle I (contraction (D.actAt 0) (dualActRight θ (D.actAt 0)))
  have hx : D.A ◁ x ≫ actFirstLeft D.bimodule.actLeft (I ⊗ T') =
      actFirstLeft D.bimodule.actLeft (I ⊗ T') ≫ x := by
    have h := contraction_actFirstLeft_comm (D.sheetBimodule 0) (dualBimodule D (D.sheetBimodule 0))
    simp only [sheetBimodule, dualBimodule] at h
    simp only [x, acrossMiddle, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (D.A ⊗ D.T) ◁ (β_ I T').hom ⊗≫
          (D.A ◁ contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) ▷ I ⊗≫
            ((D.A ⊗ D.T) ◁ (β_ I T').inv ≫ D.bimodule.actLeft ▷ (I ⊗ T')) ⊗≫ 𝟙 _ := by
        simp only [actFirstLeft]; monoidal
      _ = 𝟙 _ ⊗≫ (D.A ⊗ D.T) ◁ (β_ I T').hom ⊗≫
          (D.A ◁ contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) ≫
            actFirstLeft D.bimodule.actLeft T') ▷ I ⊗≫
              D.T ◁ (β_ I T').inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [actFirstLeft]; monoidal
      _ = 𝟙 _ ⊗≫ ((D.A ⊗ D.T) ◁ (β_ I T').hom ≫ D.bimodule.actLeft ▷ (T' ⊗ I)) ⊗≫
          contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) ▷ I ⊗≫
            D.T ◁ (β_ I T').inv ⊗≫ 𝟙 _ := by
        rw [h]; simp only [actFirstLeft]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [actFirstLeft]; monoidal
  let c := contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (I ⊗ T'))
  have hc : D.T ◁ x ≫ c = c ≫ D.T ◁ x := whiskerLeft_comp_contraction D hx
  have e : headContraction D S = 𝟙 _ ⊗≫ c ⊗≫ 𝟙 _ := by
    simp only [headContraction, c, ← coRight_contraction, actFirstLeft, I, T']
    monoidal
  simp only [slitContraction, slitAround, e]
  calc
    _ = 𝟙 _ ⊗≫ (D.T ◁ x ≫ c) ⊗≫ 𝟙 _ := by simp only [x, I, T']; monoidal
    _ = _ := by rw [hc]; simp only [x, I, T']; monoidal

/-- The contraction round a slit is idempotent. -/
theorem slitContraction_idem :
    slitContraction D S ≫ slitContraction D S = slitContraction D S := by
  rw [slitAround_comp, contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
    (D.contraction_actAt_balanced 0 (dualActRight_mul D.isRibbon (D.actAt_mul 0)))]

/-- The contraction of the first two lines is idempotent. -/
theorem headContraction_idem :
    headContraction D S ≫ headContraction D S = headContraction D S := by
  have h : contraction (D.actAt 0) D.bimodule.actLeft ≫
      contraction (D.actAt 0) D.bimodule.actLeft = contraction (D.actAt 0) D.bimodule.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
      (D.contraction_actAt_balanced 0 D.bimodule.mul_actLeft)
  simp only [headContraction]
  calc
    _ = 𝟙 _ ⊗≫ (contraction (D.actAt 0) D.bimodule.actLeft ≫
        contraction (D.actAt 0) D.bimodule.actLeft) ▷ (S ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
          𝟙 _ := by monoidal
    _ = _ := by rw [h]

/-- The contraction of the first two lines and that round the slit absorb the former. -/
theorem head_headSlit :
    headContraction D S ≫ headContraction D S ≫ slitContraction D S =
      headContraction D S ≫ slitContraction D S := by
  rw [reassoc_of% headContraction_idem]

/-- The contraction of the first two lines and that round the slit absorb the latter. -/
theorem slit_headSlit :
    slitContraction D S ≫ headContraction D S ≫ slitContraction D S =
      headContraction D S ≫ slitContraction D S := by
  rw [reassoc_of% slitContraction_headContraction, slitContraction_idem]

/-- The contractions of the outer lines and of the dual lines absorb the former. -/
theorem outer_outerTail :
    outerContraction D S ≫ outerContraction D S ≫ tailContraction D S =
      outerContraction D S ≫ tailContraction D S := by
  simp only [← segmentFlip_unflip, reassoc_of% outerContraction_segmentFlip,
    reassoc_of% (partSlide_pipe D S).fst.idem]

/-- The contractions of the outer lines and of the dual lines absorb the latter. -/
theorem tail_outerTail :
    tailContraction D S ≫ outerContraction D S ≫ tailContraction D S =
      outerContraction D S ≫ tailContraction D S := by
  have e : outerContraction D S ≫ tailContraction D S =
      segmentFlip D S ≫ pipeGlue D S 0 ≫ segmentUnflip D S := by
    rw [← segmentFlip_unflip, reassoc_of% outerContraction_segmentFlip]
  rw [e, reassoc_of% tailContraction_segmentFlip]

variable [IsIdempotentComplete C]

/-- **A segment closed and opened.** -/
def segmentClosed : pipeStrands D S ⟶ pipeStrands D S :=
  segmentMap D S ≫ segmentUnmap D S

/-- A segment closed and opened is the two gluings between the flip and its inverse. -/
theorem segmentClosed_eq_glue :
    segmentClosed D S =
      segmentFlip D S ≫ pipeGlue D S 0 ≫ pipeGlue D S 1 ≫ segmentUnflip D S := by
  have e : segmentClosed D S =
      segmentFlip D S ≫ (pipeProj D S ≫ pipeIncl D S) ≫ segmentUnflip D S := by
    simp only [segmentClosed, segmentMap, segmentUnmap, segmentProj, segmentIncl, segmentFlip,
      segmentUnflip, Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  rw [e, pipeProj_incl, Category.assoc]

/-- **A segment closed and opened**, the halves for its place on the left of a window. -/
theorem segmentClosed_eq_left :
    segmentClosed D S = (headContraction D S ≫ slitContraction D S) ≫
      outerContraction D S ≫ tailContraction D S := by
  rw [segmentClosed_eq_glue, reassoc_of% (partSlide_pipe D S).idem_comm,
    reassoc_of% (segmentFlip_pipeGlue_one D S).2, ← reassoc_of% outerContraction_segmentFlip,
    segmentFlip_unflip, Category.assoc]

/-- **A segment closed and opened**, the halves for its place on the right of a window. -/
theorem segmentClosed_eq_right :
    segmentClosed D S = (outerContraction D S ≫ tailContraction D S) ≫
      headContraction D S ≫ slitContraction D S := by
  rw [segmentClosed_eq_glue, ← reassoc_of% outerContraction_segmentFlip,
    reassoc_of% (segmentFlip_pipeGlue_one D S).2, segmentFlip_unflip,
    slitContraction_tailContraction, reassoc_of% headContraction_onTail, Category.assoc]

end FurtherProofs.Orbifold

end
