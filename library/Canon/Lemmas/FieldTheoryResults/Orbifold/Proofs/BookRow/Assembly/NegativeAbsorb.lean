/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeLaws
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LetterWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.LoopAbsorb

/-!
# A closed window absorbs a letter after the letter back

The contractions that a letter with the left slit below and the letter back leave at a window end
at the gaps and on the strands of the two segments, where closing the window absorbs them.  So
the letter after the letter back is nothing before the closed window.

## Main definitions

* `FieldTheoryResults.Orbifold.turnedProgrammeBar`: the programme of a letter with the left slit below.

## Main results

* `FieldTheoryResults.Orbifold.turnedProgrammeBar_windowClosed`: the two programmes before a closed window.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj ComonObj DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront flipProgramme saddleProgramme)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Passing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {H G G' B B' I I' J D D' A : C}

/-- **A contraction round two objects moves along a coupon behind them** as it does beside it. -/
theorem slitFlip_coupon {c : H ⊗ G ⟶ H ⊗ G} {c' : H ⊗ G' ⟶ H ⊗ G'} {g : G ⊗ B ⟶ G' ⊗ B'}
    (h : ∀ R, couponFront c (B ⊗ R) ≫ H ◁ couponFront g R =
      H ◁ couponFront g R ≫ couponFront c' (B' ⊗ R)) (S M R : C) :
    slitFlip c S M (B ⊗ R) ≫ H ◁ S ◁ M ◁ couponFront g R =
      H ◁ S ◁ M ◁ couponFront g R ≫ slitFlip c' S M (B' ⊗ R) := by
  let P := pullTwo S M G (B ⊗ R) ≫ G ◁ pullTwo S M B R
  let P' := pullTwo S M G' (B' ⊗ R) ≫ G' ◁ pullTwo S M B' R
  let Q' := G' ◁ pullTwoInv S M B' R ≫ pullTwoInv S M G' (B' ⊗ R)
  have hQ : P' ≫ Q' = 𝟙 _ := by
    simp only [P', Q', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, pullTwo_inv,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have e : S ◁ M ◁ couponFront g R = P ≫ couponFront g (S ⊗ (M ⊗ R)) ≫ Q' := by
    have p := pullTwo_pair (I := S) (M := M) g R
    calc
      _ = S ◁ M ◁ couponFront g R ≫ P' ≫ Q' := by rw [hQ, Category.comp_id]
      _ = _ := by simp only [P, P', Category.assoc] at p ⊢; rw [reassoc_of% p]
  simp only [slitFlip, e, P, Q', MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc H (pullTwoInv S M G (B ⊗ R)),
    pullTwoInv_pullTwo, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← whisker_couponFront_assoc]
  rw [reassoc_of% h, ← whisker_couponFront_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc H (pullTwoInv S M G' (B' ⊗ R)), pullTwoInv_pullTwo,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **An endomorphism of the outer line and the fifth moves past the coupon at the gap between**
when the coupon behind the passage back carries it along. -/
theorem outerPast_coupon {k : I ⊗ J ⟶ I ⊗ J} {k' : I' ⊗ J ⟶ I' ⊗ J} {g : D ⊗ I ⟶ D' ⊗ I'}
    (h : ∀ R, D ◁ couponFront k R ≫ couponFront g (J ⊗ R) =
      couponFront g (J ⊗ R) ≫ D' ◁ couponFront k' R) (B R : C) :
    outerPast k D A B R ≫ couponFront ((β_ I D).hom ≫ g) (A ⊗ (B ⊗ (J ⊗ R))) =
      couponFront ((β_ I D).hom ≫ g) (A ⊗ (B ⊗ (J ⊗ R))) ≫
        D' ◁ (I' ◁ (A ◁ passFrontInv J B R ≫ passFrontInv J A (B ⊗ R)) ≫ couponFront k' _ ≫
          I' ◁ (passFront J A _ ≫ A ◁ passFront J B R)) := by
  let pre := A ◁ passFrontInv J B R ≫ passFrontInv J A (B ⊗ R)
  let post := passFront J A (B ⊗ R) ≫ A ◁ passFront J B R
  have p := (couponFront_passBetween k D (A ⊗ (B ⊗ R))).symm
  have e : outerPast k D A B R = passFront I D _ ≫ D ◁ I ◁ pre ≫ D ◁ couponFront k _ ≫
      D ◁ I ◁ post ≫ passFrontInv I D _ := by
    rw [whisker_passFrontInv, ← whisker_passFront_assoc, ← reassoc_of% p]
    simp only [outerPast, pre, post, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hg : ∀ X, passFrontInv I D X ≫ couponFront ((β_ I D).hom ≫ g) X = couponFront g X :=
    fun X => by
      rw [← couponFront_comp, ← passFront_eq, passFrontInv_passFront_assoc]
  rw [e]
  simp only [Category.assoc, hg]
  rw [whisker_couponFront, reassoc_of% h, whisker_couponFront_assoc, passFront_eq,
    couponFront_comp_assoc]
  simp only [pre, post, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Passing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The programme of a letter with the left slit below**, with the coupons of the book. -/
def turnedProgrammeBar (S S' R : C) :
    D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) ⟶
      D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗
        (D.T ⊗ (S' ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R))))))))))) :=
  flipProgramme (A₂ := (D.Tᘁ : C)) (Aᵢ := S) (A₇ := D.T) (Aⱼ := S') (NeutralBraiding.ofBraided C)
      (leftTurn θ D.T (windowCoupons D false 2)) (leftTurn θ D.T (windowCoupons D false 3))
      (rightTurn θ D.T (windowCoupons D false 4)) (halfTurn θ D.T (windowCoupons D false 5))
      (rightTurn θ D.T (windowCoupons D false 6)) (windowCoupons D false 7)
      (rightTurn θ D.T (windowCoupons D false 8)) trivial trivial trivial trivial R ≫
    saddleProgramme (A₀ := D.T) (A₁ := (D.Tᘁ : C)) (A₂ := (D.Tᘁ : C)) (Aᵢ := S) (A₇ := D.T)
      (Aⱼ := S') (A₈ := D.T) (A₉ := (D.Tᘁ : C)) (NeutralBraiding.ofBraided C)
      (crossTurn θ D.T (windowCoupons D false 0)) (saddleTurn θ D.T (windowCoupons D false 1))
      trivial trivial trivial trivial R

/-- The outer weight is linear for both sheets. -/
theorem actAt_outerWeight (j : Fin 2) :
    (outerWeight D).hom ▷ D.A ≫ D.actAt j = D.actAt j ≫ (outerWeight D).hom := by
  simp only [outerWeight, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [actAt_sheetWeight_inv, reassoc_of% D.actAt_leftWeight j]

/-- The passed flip to the left at a gap keeps the second sheet at the second line. -/
theorem leftTurn_passBack :
    actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫
        ((β_ D.T (D.Tᘁ : C)).inv ≫ leftTurn θ D.T (sideVertex D)) =
      ((β_ D.T (D.Tᘁ : C)).inv ≫ leftTurn θ D.T (sideVertex D)) ▷ D.A ≫
        actSecondRight (D.actAt 1) (D.Tᘁ : C) := by
  have h : actFirstRight true (D.actAt 1) (D.Tᘁ : C) ≫ leftTurn θ D.T (sideVertex D) =
      leftTurn θ D.T (sideVertex D) ▷ D.A ≫ actSecondRight (D.actAt 1) (D.Tᘁ : C) :=
    (isCrossingBar_gapFlip D).rightOther
  have gen : ∀ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      actFirstRight true (D.actAt 1) (D.Tᘁ : C) ≫ f =
        f ▷ D.A ≫ actSecondRight (D.actAt 1) (D.Tᘁ : C) →
      actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ ((β_ D.T (D.Tᘁ : C)).inv ≫ f) =
        ((β_ D.T (D.Tᘁ : C)).inv ≫ f) ▷ D.A ≫ actSecondRight (D.actAt 1) (D.Tᘁ : C) := by
    intro f hf
    have e : actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ (β_ D.T (D.Tᘁ : C)).inv =
        (β_ D.T (D.Tᘁ : C)).inv ▷ D.A ≫ actFirstRight true (D.actAt 1) (D.Tᘁ : C) := by
      rw [← cancel_mono (β_ D.T (D.Tᘁ : C)).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, actFirstRight_braiding, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
    rw [comp_whiskerRight, Category.assoc, reassoc_of% e, hf]
  exact gen _ h

/-- The negative turned coupon takes the first sheet of its first input behind to that of its
second output. -/
theorem sideVertex_firstSecond :
    actFirstRight false (D.actAt 0) D.T ≫ sideVertex D =
      sideVertex D ▷ D.A ≫ actSecondRight (D.actAt 0) D.T := by
  obtain ⟨⟨-, hr⟩, -, -⟩ := turnWeight_linear D
  simp only [sideVertex, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← reassoc_of% vertex_actFirstRight D,
    reassoc_of% actFirstRight_natural_snd]

/-- A half turned flip absorbs the contraction on the second sheet below it. -/
theorem contraction_dualFlip_vertexBar :
    contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1)) ≫
      dualFlip D D.vertexBar = dualFlip D D.vertexBar := by
  have hc : ∀ f f' : D.T ⊗ D.T ⟶ D.T ⊗ D.T,
      dualFlip D f ≫ dualFlip D f' = dualFlip D (f' ≫ f) :=
    fun f f' => (transpose_transpose_comp f' f).symm
  rw [← dualFlip_vertexBar_vertex, hc, hc, ← Category.assoc]
  exact congrArg (dualFlip D) (by rw [Category.assoc, D.vertex_vertexBar, D.vertexBar_contraction])

variable (S : C)

/-- A contraction of the first line of a segment with the line inside it. -/
def headContraction : pipeStrands D S ⟶ pipeStrands D S :=
  𝟙 _ ⊗≫ contraction (D.actAt 0) D.bimodule.actLeft ▷ (S ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫ 𝟙 _

/-- A contraction of the first line of a segment with its first dual line, on the second
sheet. -/
def outerContraction : pipeStrands D S ⟶ pipeStrands D S :=
  𝟙 _ ⊗≫ contraction (actFirstRight true (D.actAt 1) (D.T ⊗ S))
    (dualActRight θ (D.actAt 1)) ▷ (D.Tᘁ : C) ⊗≫ 𝟙 _

/-- The gluing of the outer lines of a pipe is that contraction with the dual lines passed. -/
theorem pipeGlue_zero_eq :
    pipeGlue D S 0 = onTail D.T (D.T ⊗ S) (β_ (D.Tᘁ : C) (D.Tᘁ : C)).inv ≫ outerContraction D S ≫
      onTail D.T (D.T ⊗ S) (β_ (D.Tᘁ : C) (D.Tᘁ : C)).hom := by
  simp only [pipeGlue, Matrix.cons_val_zero, glue, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, passBimodule, dualBimodule, sheetBimodule,
    outerContraction, onTail, contraction_actFirstRight, crossLeftwards, Iso.symm_hom,
    Iso.symm_inv, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_inv]
  monoidal

variable [IsIdempotentComplete C] {R W : C} {P Z : D.CrossingObject}
  (π : pipeStrands D S ⟶ P.X) (q : R ⟶ Z.X ⊗ W)

/-- A contraction of the first two lines of a segment before glued strands. -/
theorem head_glueStrands :
    couponFront (contraction (D.actAt 0) D.bimodule.actLeft) _ ≫ glueStrands D π q =
      glueStrands D (headContraction D S ≫ π) q := by
  rw [← strandsIso_glueStrands D (headContraction D S) q]
  simp only [← Category.assoc]
  refine congrArg (· ≫ glueStrands D π q) ?_
  simp only [strandsIso, headContraction, couponFront, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- A contraction of the first line and the first dual line, passed in front, before glued
strands. -/
theorem outer_glueStrands :
    (D.T ◁ (D.T ◁ passFrontInv (D.Tᘁ : C) S ((D.Tᘁ : C) ⊗ R) ≫ passFrontInv (D.Tᘁ : C) D.T _) ≫
      couponFront (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) _ ≫
        D.T ◁ (passFront (D.Tᘁ : C) D.T _ ≫ D.T ◁ passFront (D.Tᘁ : C) S ((D.Tᘁ : C) ⊗ R))) ≫
          glueStrands D π q = glueStrands D (outerContraction D S ≫ π) q := by
  have hinv : ∀ A B X : C, passFrontInv A B X = couponFront (β_ A B).inv X := fun _ _ _ => rfl
  rw [← strandsIso_glueStrands D (outerContraction D S) q]
  simp only [← Category.assoc]
  refine congrArg (· ≫ glueStrands D π q) ?_
  simp only [strandsIso, outerContraction, contraction_actFirstRight, hinv, passFront_eq,
    couponFront, crossLeftwards, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_right_inv]
  monoidal

/-- **The map of a segment absorbs the contraction of its first two lines.** -/
theorem headContraction_segmentMap : headContraction D S ≫ segmentMap D S = segmentMap D S := by
  let c := contraction (D.actAt 0) D.bimodule.actLeft
  let ow := (outerWeight D).hom
  let T' : C := (D.Tᘁ : C)
  let h := dualFlip D D.vertexBar
  have hc : c ≫ ow ▷ D.T = ow ▷ D.T ≫ c :=
    (whiskerRight_comp_contraction D (actAt_outerWeight D 0)).symm
  have hm : headContraction D S ≫ (ow ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).invᘁ) ≫
      onTail D.T (D.T ⊗ S) h =
      ((ow ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).invᘁ) ≫ onTail D.T (D.T ⊗ S) h) ≫
        headContraction D S := by
    simp only [headContraction, onTail, MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (c ≫ ow ▷ D.T) ▷ (S ⊗ (T' ⊗ T')) ⊗≫
          (D.T ⊗ D.T) ◁ (S ◁ (T' ◁ (D.sheetWeight 0).invᘁ ≫ h)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ow ▷ D.T ▷ (S ⊗ (T' ⊗ T')) ⊗≫ (c ▷ (S ⊗ (T' ⊗ T')) ≫
          (D.T ⊗ D.T) ◁ (S ◁ (T' ◁ (D.sheetWeight 0).invᘁ ≫ h))) ⊗≫ 𝟙 _ := by
        rw [hc]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  let l := (innerBimodule D S).actLeft
  let c' := contraction (D.actAt 0) l
  have e : headContraction D S = c' ▷ (D.Tᘁ : C) := by
    simp only [headContraction, c', l, innerBimodule, pairBimodule, passBimodule,
      sheetBimodule, ← coRight_contraction, actFirstLeft]
    monoidal
  have hcc : c' ≫ c' = c' :=
    contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
      (D.contraction_actAt_balanced 0 (innerBimodule D S).mul_actLeft)
  have hg : D.T ◁ innerGlue D S ≫ c' = c' ≫ D.T ◁ innerGlue D S :=
    whiskerLeft_snd_contraction_comm (P := D.sheetBimodule 0) (isPartCrossing_inner D S).left
  have e₁ : c' ▷ (D.Tᘁ : C) ≫ pipeGlue D S 1 = pipeGlue D S 1 := by
    simp only [pipeGlue, Matrix.cons_val_one, Matrix.cons_val_fin_one, glue, id_whiskerRight,
      Category.id_comp, ← Category.assoc, ← comp_whiskerRight]
    rw [← hg]
    exact congrArg (fun x => (x ▷ _ ≫ _) ≫ _) ((Category.assoc _ _ _).trans
      (congrArg (D.T ◁ innerGlue D S ≫ ·) hcc))
  have fin : headContraction D S ≫ pipeProj D S = pipeProj D S := by
    have p : pipeProj D S = pipeGlue D S 1 ≫ pipeGlue D S 0 ≫ pipeProj D S := by
      rw [← reassoc_of% (partSlide_pipe D S).idem_comm, ← Category.assoc, ← pipeProj_incl,
        Category.assoc, pipeIncl_proj, Category.comp_id]
    rw [e, p, reassoc_of% e₁]
  have gen : ∀ {V : C} (p : pipeStrands D S ⟶ V), headContraction D S ≫ p = p →
      headContraction D S ≫ (ow ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).invᘁ) ≫
          onTail D.T (D.T ⊗ S) h ≫ p =
        (ow ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).invᘁ) ≫ onTail D.T (D.T ⊗ S) h ≫ p :=
    fun p hp => by rw [reassoc_of% hm, hp]
  exact gen (pipeProj D S) fin

/-- **The map of a segment absorbs the contraction of its first line and its first dual line.** -/
theorem outerContraction_segmentMap :
    outerContraction D S ≫ segmentMap D S = segmentMap D S := by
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
  have m := couponFront_contraction_first r hg (𝟙_ C)
  have hn : outerContraction D S ≫ onTail D.T (D.T ⊗ S) g =
      onTail D.T (D.T ⊗ S) g ≫ outerContraction D S := by
    simp only [outerContraction, onTail]
    calc
      _ = 𝟙 _ ⊗≫ (couponFront c (T' ⊗ 𝟙_ C) ≫
          (D.T ⊗ (D.T ⊗ S)) ◁ couponFront g (𝟙_ C)) ⊗≫ 𝟙 _ := by
        simp only [couponFront, T']; monoidal
      _ = _ := by rw [m]; simp only [couponFront, T']; monoidal
  have tail : ∀ (a b : T' ⊗ T' ⟶ T' ⊗ T'), onTail D.T (D.T ⊗ S) a ≫ onTail D.T (D.T ⊗ S) b =
      onTail D.T (D.T ⊗ S) (a ≫ b) := fun a b => by simp only [onTail]; monoidal
  have ht : outerContraction D S ≫ onTail D.T (D.T ⊗ S) h =
      onTail D.T (D.T ⊗ S) h ≫ pipeGlue D S 0 := by
    rw [pipeGlue_zero_eq, reassoc_of% tail, ← reassoc_of% hn, tail]
    simp [g, T']
  have fin : pipeGlue D S 0 ≫ pipeProj D S = pipeProj D S := by
    have p : pipeProj D S = pipeGlue D S 0 ≫ pipeGlue D S 1 ≫ pipeProj D S := by
      rw [← Category.assoc, ← pipeProj_incl, Category.assoc, pipeIncl_proj, Category.comp_id]
    rw [p, reassoc_of% (partSlide_pipe D S).fst.idem]
  have gen : ∀ {V : C} (p : pipeStrands D S ⟶ V), pipeGlue D S 0 ≫ p = p →
      outerContraction D S ≫ (ow ▷ innerPipe D S ⊗ₘ s) ≫ onTail D.T (D.T ⊗ S) h ≫ p =
        (ow ▷ innerPipe D S ⊗ₘ s) ≫ onTail D.T (D.T ⊗ S) h ≫ p :=
    fun p hp => by rw [reassoc_of% hw, reassoc_of% ht, hp]
  exact gen (pipeProj D S) fin

/-- **The map of a segment absorbs the contraction of its two dual lines.** -/
theorem tailContraction_segmentMap :
    onTail D.T (D.T ⊗ S) (contraction (dualActLeft D.bimodule.actLeft)
      (dualActRight θ (D.actAt 1))) ≫ segmentMap D S = segmentMap D S := by
  let T' : C := (D.Tᘁ : C)
  let s := (D.sheetWeight 0).invᘁ
  let c := contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 1))
  let h := dualFlip D D.vertexBar
  have hs : c ≫ T' ◁ s = T' ◁ s ≫ c :=
    (whiskerLeft_comp_contraction D (whiskerLeft_rightAdjointMate_dualActRight D.isRibbon
      (actAt_sheetWeight_inv D 0 1))).symm
  have hm : onTail D.T (D.T ⊗ S) c ≫ ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫
      onTail D.T (D.T ⊗ S) h =
      ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫ onTail D.T (D.T ⊗ S) h := by
    simp only [onTail, MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ⊗ S) ◁ c ≫ (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T'))) ⊗≫
          D.T ◁ (D.T ⊗ S) ◁ (T' ◁ s ≫ h) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ (T' ⊗ T')) ⊗≫
          D.T ◁ (D.T ⊗ S) ◁ ((c ≫ T' ◁ s) ≫ h) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [hs, Category.assoc, show c ≫ h = h from contraction_dualFlip_vertexBar D]; monoidal
  have gen : ∀ {V : C} (p : pipeStrands D S ⟶ V),
      onTail D.T (D.T ⊗ S) c ≫ ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫
          onTail D.T (D.T ⊗ S) h ≫ p =
        ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫ onTail D.T (D.T ⊗ S) h ≫ p :=
    fun p => by rw [reassoc_of% hm]
  exact gen (pipeProj D S)

variable {S} {S' : C}

/-- **A letter with the left slit below after the letter back is nothing before a closed
window.** -/
theorem turnedProgrammeBar_windowClosed (q : D.T ⊗ R ⟶ Z.X ⊗ W) :
    turnedProgrammeBar D S S' R ≫ turnedProgramme D S S' R ≫ windowClosed D S' S q =
      windowClosed D S' S q := by
  obtain ⟨lT, hlT⟩ : ∃ f : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      f = leftTurn θ D.T (sideVertex D) := ⟨_, rfl⟩
  let tail := D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫ glueStrands D (segmentMap D S) q
  let mid := D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
    glueStrands D (segmentMap D S') tail
  have closed : windowClosed D S' S q = couponFront lT _ ≫ (D.Tᘁ : C) ◁ mid := by
    subst hlT; rfl
  have above : contraction (D.actAt 0) (dualActRight θ (D.actAt 1)) ≫ lT = lT :=
    hlT ▸ (isCrossingBar_gapFlip D).above_comp
  have hl : actFirstLeft D.bimodule.actLeft (D.Tᘁ : C) ≫ lT =
      D.A ◁ lT ≫ actFirstLeft (dualActRight θ (D.actAt 1)) D.T :=
    hlT ▸ (isCrossingBar_gapFlip D).left
  have hr : actSecondRight (dualActLeft D.bimodule.actLeft) D.T ≫ lT =
      lT ▷ D.A ≫ actSecondRight (D.actAt 0) (D.Tᘁ : C) :=
    hlT ▸ (isCrossingBar_gapFlip D).right
  have h₀ : actSecondRight (D.actAt 1) (D.Tᘁ : C) ≫ ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) =
      ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) ▷ D.A ≫ actSecondRight (D.actAt 1) (D.Tᘁ : C) :=
    hlT ▸ leftTurn_passBack D
  have h₅ : actFirstLeft (dualActRight θ (D.actAt 0)) D.T ≫
      ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) = D.A ◁ ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) ≫
        actFirstLeft (dualActRight θ (D.actAt 0)) D.T :=
    hlT ▸ leftTurn_cross_first D.isRibbon false (sideVertex_firstSecond D)
  -- what is behind the first gap
  have front : ∀ f, D.T ◁ f ≫ mid = mid →
      D.T ◁ (D.Tᘁ : C) ◁ f ≫ windowClosed D S' S q = windowClosed D S' S q := fun f hf => by
    rw [closed, whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp, hf]
  have behind : ∀ f, D.T ◁ f ≫ tail = tail →
      D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ f ≫
        windowClosed D S' S q = windowClosed D S' S q := fun f hf => by
    refine front _ ?_
    have e : D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ f ≫
        D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT _ =
        D.T ◁ S' ◁ (D.Tᘁ : C) ◁ couponFront lT _ ≫
          D.T ◁ S' ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ D.T ◁ f := by
      simp only [← MonoidalCategory.whiskerLeft_comp, whisker_couponFront]
    simp only [mid, ← MonoidalCategory.whiskerLeft_comp_assoc D.T, e]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_glueStrands, hf]
  have a₂ : couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ ≫
      windowClosed D S' S q = windowClosed D S' S q := by
    rw [closed, couponFront_comp_assoc, above]
  have a₄ : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁
      couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) _ ≫
        windowClosed D S' S q = windowClosed D S' S q := front _ <| by
    simp only [mid, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_comp, above]
  have a₃ : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S ◁
      (D.Tᘁ : C) ◁ couponFront (contraction (D.actAt 0) (dualActRight θ (D.actAt 1))) R ≫
        windowClosed D S' S q = windowClosed D S' S q := behind _ <| by
    simp only [tail, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, couponFront_comp, above]
  have a₅ : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁ (D.Tᘁ : C) ◁
      endPast (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) D.T R ≫
        windowClosed D S' S q = windowClosed D S' S q := behind _ <| by
    have e : endPast (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) D.T R ≫
        D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R =
        D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront lT R ≫
          slitFlip (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) S (D.Tᘁ : C) _ := by
      have hp : passFrontInv D.T (D.Tᘁ : C) R ≫ couponFront lT R =
          couponFront ((β_ D.T (D.Tᘁ : C)).inv ≫ lT) R := couponFront_comp _ _ _
      simp only [endPast, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hp]
      rw [slitFlip_coupon (couponFront_contraction_first _ h₅), ← Category.assoc]
      simp only [← MonoidalCategory.whiskerLeft_comp, passFront_eq, couponFront_comp,
        Iso.hom_inv_id_assoc]
    simp only [tail]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, e, MonoidalCategory.whiskerLeft_comp_assoc,
      slitFlip_glueStrands, contraction_segmentMap]
  have a₆ : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ D.T ◁
      couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ ≫
        windowClosed D S' S q = windowClosed D S' S q := front _ <| by
    have e : couponFront (contraction (D.actAt 0) D.bimodule.actLeft) _ ≫ tail = tail := by
      simp only [tail]
      rw [← whisker_couponFront_assoc, head_glueStrands, headContraction_segmentMap]
    simp only [mid, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_contraction_second _ hr]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_glueStrands, e]
  have a₈ : D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁
      couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) _ ≫
        windowClosed D S' S q = windowClosed D S' S q := front _ <| by
    simp only [mid, ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      couponFront_contraction_first _ hl]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [onTail_glueStrands, tailContraction_segmentMap]
  have a₇ : outerPast (contraction (D.actAt 1) (dualActRight θ (D.actAt 1))) (D.Tᘁ : C) D.T S' _ ≫
      windowClosed D S' S q = windowClosed D S' S q := by
    have e := outerPast_coupon (A := D.T)
      (k := contraction (D.actAt 1) (dualActRight θ (D.actAt 1)))
      (k' := contraction (D.actAt 1) (dualActRight θ (D.actAt 1)))
      (couponFront_contraction_second _ h₀) S'
      (D.T ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ ((D.Tᘁ : C) ⊗ R)))))))
    rw [Iso.hom_inv_id_assoc] at e
    rw [closed, reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp]
    refine congrArg (fun t => _ ≫ (D.Tᘁ : C) ◁ t) ?_
    simp only [mid, Category.assoc]
    have p₁ : ∀ {Y Y' : C} (t : Y ⟶ Y'),
        D.T ◁ D.T ◁ passFront (D.Tᘁ : C) S' Y ≫ D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ t =
          D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S' ◁ t ≫ D.T ◁ D.T ◁ passFront (D.Tᘁ : C) S' Y' := fun t => by
      simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFront]
    have p₂ : ∀ {Y Y' : C} (t : Y ⟶ Y'),
        D.T ◁ passFront (D.Tᘁ : C) D.T (S' ⊗ Y) ≫ D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S' ◁ t =
          D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ t ≫ D.T ◁ passFront (D.Tᘁ : C) D.T (S' ⊗ Y') :=
      fun t => by simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFront]
    have p₃ : ∀ {Y Y' : C} (t : Y ⟶ Y'),
        D.T ◁ passFrontInv (D.Tᘁ : C) D.T (S' ⊗ Y) ≫ D.T ◁ (D.Tᘁ : C) ◁ D.T ◁ S' ◁ t =
          D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S' ◁ t ≫ D.T ◁ passFrontInv (D.Tᘁ : C) D.T (S' ⊗ Y') :=
      fun t => by simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFrontInv]
    have p₄ : ∀ {Y Y' : C} (t : Y ⟶ Y'),
        D.T ◁ D.T ◁ passFrontInv (D.Tᘁ : C) S' Y ≫ D.T ◁ D.T ◁ (D.Tᘁ : C) ◁ S' ◁ t =
          D.T ◁ D.T ◁ S' ◁ (D.Tᘁ : C) ◁ t ≫ D.T ◁ D.T ◁ passFrontInv (D.Tᘁ : C) S' Y' :=
      fun t => by
      simp only [← MonoidalCategory.whiskerLeft_comp, whisker_passFrontInv]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% p₁, reassoc_of% p₂, ← whisker_couponFront_assoc, reassoc_of% p₃,
      reassoc_of% p₄]
    refine congrArg (_ ≫ ·) ?_
    simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc, outerContraction_segmentMap]
      using outer_glueStrands D S' (segmentMap D S') tail
  refine Eq.trans ?_ (window_back_absorbed D (A₂ := (D.Tᘁ : C)) (Aᵢ := S) (A₇ := D.T) (Aⱼ := S')
    a₂ a₃ a₄ a₅ a₆ a₇ a₈)
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

end FieldTheoryResults.Orbifold

end
