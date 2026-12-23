/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.StripBubble
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CloseLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedAbsorption

/-!
# What the map of a segment absorbs

A coupon round a slit of the outer dual line and the inner line of a segment is one on its
strands.  The contraction of these two lines by the first sheet moves through the flip to the
strands of a pipe to the gluing of the inner strands, so the map of the segment absorbs it.  The
two maps to a pipe that carry the crossings are the map of a segment after a flip.

## Main definitions

* `FieldTheoryResults.Orbifold.slitAround`: a coupon round the slit of a segment.
* `FieldTheoryResults.Orbifold.pipeMap`: the map to a pipe from its strands, with the outer weight.

## Main results

* `FieldTheoryResults.Orbifold.contraction_segmentMap`: the absorption.
* `FieldTheoryResults.Orbifold.onTail_pipeMap`, `slitAround_segmentMap`: the two maps to a pipe.
* `FieldTheoryResults.Orbifold.slitFlip_glueStrands`: a coupon round a slit before glued strands.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Coactions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A I T U V : C}

/-- A pair pulled left behind two is one braiding. -/
theorem pullTwo_eq_braiding (I M X R : C) :
    pullTwo I M X R = 𝟙 _ ⊗≫ (β_ (I ⊗ M) X).hom ▷ R ⊗≫ 𝟙 _ := by
  simp only [pullTwo, passFront_eq, BookCells.couponFront,
    BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- A pair put back is one braiding back. -/
theorem pullTwoInv_eq_braiding (I M X R : C) :
    pullTwoInv I M X R = 𝟙 _ ⊗≫ (β_ (I ⊗ M) X).inv ▷ R ⊗≫ 𝟙 _ := by
  have h : pullTwo I M X R ≫ (𝟙 _ ⊗≫ (β_ (I ⊗ M) X).inv ▷ R ⊗≫ 𝟙 _) = 𝟙 _ := by
    rw [pullTwo_eq_braiding]
    calc
      _ = 𝟙 _ ⊗≫ ((β_ (I ⊗ M) X).hom ≫ (β_ (I ⊗ M) X).inv) ▷ R ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  rw [← cancel_epi (pullTwo I M X R), pullTwo_inv, h]

/-- A coupon round two objects is the coupon across them. -/
theorem slitFlip_eq_acrossMiddle {H E H' E' : C} (k : H ⊗ E ⟶ H' ⊗ E') (I M R : C) :
    slitFlip k I M R = 𝟙 _ ⊗≫ acrossMiddle (I ⊗ M) k ▷ R ⊗≫ 𝟙 _ := by
  simp only [slitFlip, pullTwo_eq_braiding, pullTwoInv_eq_braiding, BookCells.couponFront,
    acrossMiddle]
  monoidal

/-- A contraction across others lets its thread through them. -/
theorem acrossMiddle_contraction [FrobeniusObj A] (r : T ⊗ A ⟶ T) (d : A ⊗ V ⟶ V) (I : C) :
    acrossMiddle I (contraction r d) =
      T ◁ (I ◁ coLeft d ≫ (α_ I A V).inv ≫ (β_ I A).hom ▷ V ≫ (α_ A I V).hom) ≫
        (α_ T A (I ⊗ V)).inv ≫ r ▷ (I ⊗ V) := by
  simp only [acrossMiddle, ← coLeft_contraction r d]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ ((β_ I V).hom ≫ coLeft d ▷ I) ⊗≫
        (r ▷ (V ⊗ I) ≫ T ◁ (β_ I V).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (I ◁ coLeft d) ⊗≫ T ◁ ((β_ I (A ⊗ V)).hom ≫ (α_ A V I).hom ≫
          A ◁ (β_ I V).inv) ⊗≫ r ▷ (I ⊗ V) ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_right, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (I ◁ coLeft d) ⊗≫ T ◁ (β_ I A).hom ▷ V ⊗≫
        T ◁ A ◁ ((β_ I V).hom ≫ (β_ I V).inv) ⊗≫ r ▷ (I ⊗ V) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

variable [RightRigidCategory C]

/-- A coaction passes a coupon whose input it passes, turned once. -/
theorem bendOutput_cross_transpose {B : C} (c : T ⟶ T ⊗ B) (f : T ⊗ T ⟶ T ⊗ T)
    (h : T ◁ c ≫ (α_ T T B).inv ≫ f ▷ B ≫ (α_ T T B).hom ≫ T ◁ (β_ T B).hom =
      f ≫ c ▷ T ≫ (α_ T B T).hom) :
    bendOutput c ▷ T ≫ crossPair (β_ T B).inv (transpose T (Tᘁ : C) f) =
      transpose T (Tᘁ : C) f ≫ T ◁ bendOutput c := by
  have hf := transpose_evaluation (X := T) (S := (Tᘁ : C)) f
  have hc := bendOutput_evaluation c
  let t := transpose T (Tᘁ : C) f
  have h' : f ≫ c ▷ T ≫ (α_ T B T).hom ≫ T ◁ (β_ T B).inv =
      T ◁ c ≫ (α_ T T B).inv ≫ f ▷ B ≫ (α_ T T B).hom := by
    rw [← reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [← cancel_mono (α_ T B (Tᘁ : C)).inv]
  refine transpose_hom_ext (X := T) ?_
  symm
  calc
    _ = 𝟙 _ ⊗≫ t ▷ T ⊗≫ T ◁ (bendOutput c ▷ T ≫ (α_ B (Tᘁ : C) T).hom ≫
        B ◁ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by simp only [t]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ T ≫ (T ⊗ (Tᘁ : C)) ◁ c) ⊗≫ T ◁ (ε_ T (Tᘁ : C) ▷ B) ⊗≫ 𝟙 _ := by
      rw [hc]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ T ◁ c ⊗≫
        (t ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C)) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ (T ◁ c ≫ (α_ T T B).inv ≫ f ▷ B ≫ (α_ T T B).hom) ⊗≫
        ε_ T (Tᘁ : C) ▷ (T ⊗ B) ⊗≫ 𝟙 _ := by
      simp only [t]; rw [hf]; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ f ⊗≫ (Tᘁ : C) ◁ c ▷ T ⊗≫
        (((Tᘁ : C) ⊗ T) ◁ (β_ T B).inv ≫ ε_ T (Tᘁ : C) ▷ (T ⊗ B)) ⊗≫ 𝟙 _ := by
      rw [← h']; monoidal
    _ = 𝟙 _ ⊗≫ (Tᘁ : C) ◁ f ⊗≫
        ((Tᘁ : C) ◁ c ≫ (α_ (Tᘁ : C) T B).inv ≫ ε_ T (Tᘁ : C) ▷ B ≫ (λ_ B).hom ≫
          (ρ_ B).inv) ▷ T ⊗≫ (β_ T B).inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (((Tᘁ : C) ◁ f) ≫ bendOutput c ▷ (T ⊗ T)) ⊗≫
        B ◁ (ε_ T (Tᘁ : C) ▷ T) ⊗≫ (β_ T B).inv ⊗≫ 𝟙 _ := by
      rw [← hc]; monoidal
    _ = 𝟙 _ ⊗≫ bendOutput c ▷ (T ⊗ T) ⊗≫
        B ◁ ((α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ f ≫ (α_ (Tᘁ : C) T T).inv ≫
          ε_ T (Tᘁ : C) ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv) ⊗≫ (β_ T B).inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ bendOutput c ▷ (T ⊗ T) ⊗≫ B ◁ (t ▷ T) ⊗≫
        ((B ⊗ T) ◁ ε_ T (Tᘁ : C) ≫ (β_ T B).inv ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← hf]; simp only [t]; monoidal
    _ = _ := by
      rw [whisker_exchange]; simp only [crossPair, t]; monoidal

end Coactions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The coaction of the first sheet passes the flip to the strands of a pipe.** -/
theorem dualFlip_vertexBar_coLeft :
    (D.Tᘁ : C) ◁ coLeft (dualActRight θ (D.actAt 0)) ≫
        crossPairBar (β_ (D.Tᘁ : C) D.A).hom (dualFlip D D.vertexBar) =
      dualFlip D D.vertexBar ≫ coLeft (dualActRight θ (D.actAt 0)) ▷ (D.Tᘁ : C) := by
  have hv : actSecondRight (D.actAt 0) D.T ≫ D.vertexBar =
      D.vertexBar ▷ D.A ≫ actFirstRight false (D.actAt 0) D.T :=
    (isCrossing_line D 0).rightOther
  have hn := coRight_natural hv.symm
  rw [coRight_actFirstRight, coRight_actSecondRight] at hn
  have h1 := bendOutput_cross_transpose (coRight (D.actAt 0)) D.vertexBar (by
    rw [← reassoc_of% hn]
    simp [BraidedCategory.crossLeftwards, ← MonoidalCategory.whiskerLeft_comp])
  rw [bendOutput_coRight D.isRibbon D.symmetric] at h1
  have h2 := congrArg (transpose D.T (D.Tᘁ : C)) h1
  rwa [transpose_whiskerRight, transpose_whiskerLeft, transpose_crossPair,
    transpose_braiding_inv] at h2

/-- An inverse weight of the first sheet on the dual line is linear for its action. -/
theorem dualActRight_sheetWeightInv :
    D.A ◁ (D.sheetWeight 0).invᘁ ≫ dualActRight θ (D.actAt 0) =
      dualActRight θ (D.actAt 0) ≫ (D.sheetWeight 0).invᘁ := by
  have e : (D.sheetWeight 0).invᘁ = actLeftBy (dualActRight θ (D.actAt 0)) D.psi.inv :=
    rightAdjointMate_actRightBy D.isRibbon (D.actAt 0) D.psi.inv
  rw [e]
  exact whiskerLeft_actLeftBy (dualActRight_mul D.isRibbon (D.actAt_mul 0))
    D.isCentralEnd_psi_inv.mul_left D.isCentralEnd_psi_inv.mul_right

variable (S : C)

/-- **A coupon round the slit of a segment.** -/
def slitAround (f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) :
    pipeStrands D S ⟶ pipeStrands D S :=
  𝟙 _ ⊗≫ D.T ◁ acrossMiddle (S ⊗ (D.Tᘁ : C)) f ⊗≫ 𝟙 _

/-- The flip round a slot is one of them. -/
theorem slitFlipAround_eq : slitFlipAround D S = slitAround D S (aroundFlip D) := by
  simp only [slitFlipAround, slitAround]
  monoidal

/-- Two coupons round a slit. -/
theorem slitAround_comp (f g : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) :
    slitAround D S f ≫ slitAround D S g = slitAround D S (f ≫ g) := by
  simp only [slitAround, acrossMiddle]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ D.T ◁ (β_ (S ⊗ (D.Tᘁ : C)) (D.Tᘁ : C)).hom ⊗≫
        D.T ◁ (f ▷ (S ⊗ (D.Tᘁ : C))) ⊗≫ D.T ◁ D.T ◁ ((β_ (S ⊗ (D.Tᘁ : C)) (D.Tᘁ : C)).inv ≫
          (β_ (S ⊗ (D.Tᘁ : C)) (D.Tᘁ : C)).hom) ⊗≫ D.T ◁ (g ▷ (S ⊗ (D.Tᘁ : C))) ⊗≫
            D.T ◁ D.T ◁ (β_ (S ⊗ (D.Tᘁ : C)) (D.Tᘁ : C)).inv ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- A map of the outer dual line is a coupon round the slit. -/
theorem slitAround_whiskerLeft (g : (D.Tᘁ : C) ⟶ (D.Tᘁ : C)) :
    slitAround D S (D.T ◁ g) = (D.T ⊗ innerPipe D S) ◁ g := by
  simp only [slitAround, acrossMiddle]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ D.T ◁ ((β_ (S ⊗ (D.Tᘁ : C)) (D.Tᘁ : C)).hom ≫
        g ▷ (S ⊗ (D.Tᘁ : C)) ≫ (β_ (S ⊗ (D.Tᘁ : C)) (D.Tᘁ : C)).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← braiding_naturality_right_assoc, Iso.hom_inv_id]; monoidal

/-- The contraction round a slit moves to the gluing of the inner strands. -/
theorem contraction_onTail :
    slitAround D S (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) ≫
        onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) =
      onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫
        (D.T ◁ innerGlue D S) ▷ (D.Tᘁ : C) := by
  let d := coLeft (dualActRight θ (D.actAt 0))
  let r := D.actAt 0
  let T' : C := (D.Tᘁ : C)
  let h := dualFlip D D.vertexBar
  have key := dualFlip_vertexBar_coLeft D
  have hg : innerGlue D S = (D.T ⊗ S) ◁ d ≫ (α_ (D.T ⊗ S) D.A T').inv ≫
      actFirstRight false r S ▷ T' := by
    simp only [innerGlue, glue, passBimodule, dualBimodule, sheetBimodule, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (coLeft_contraction _ _).symm
  have hc : D.T ◁ ((S ⊗ T') ◁ d ≫ (α_ (S ⊗ T') D.A T').inv ≫ (β_ (S ⊗ T') D.A).hom ▷ T' ≫
      (α_ D.A (S ⊗ T') T').hom) ≫ (α_ D.T D.A _).inv ≫ r ▷ ((S ⊗ T') ⊗ T') =
      𝟙 _ ⊗≫ D.T ◁ S ◁ (T' ◁ d ≫ (α_ T' D.A T').inv ≫ (β_ T' D.A).hom ▷ T' ≫
        (α_ D.A T' T').hom) ⊗≫ actFirstRight false r S ▷ (T' ⊗ T') ⊗≫ 𝟙 _ := by
    simp only [actFirstRight, BraidedCategory.crossLeftwards,
      BraidedCategory.braiding_tensor_left_hom]
    monoidal
  simp only [crossPairBar] at key
  simp only [slitAround]
  erw [acrossMiddle_contraction, hc]
  calc
    _ = 𝟙 _ ⊗≫ D.T ◁ ((D.T ⊗ S) ◁ (T' ◁ d ≫ (α_ T' D.A T').inv ≫ (β_ T' D.A).hom ▷ T' ≫
          (α_ D.A T' T').hom)) ⊗≫
        D.T ◁ (actFirstRight false r S ▷ (T' ⊗ T') ≫ (D.T ⊗ S) ◁ h) ⊗≫ 𝟙 _ := by
      simp only [onTail, h, T']; monoidal
    _ = 𝟙 _ ⊗≫ D.T ◁ ((D.T ⊗ S) ◁ (T' ◁ d ≫ (α_ T' D.A T').inv ≫ (β_ T' D.A).hom ▷ T' ≫
          (α_ D.A T' T').hom ≫ D.A ◁ h ≫ (α_ D.A T' T').inv)) ⊗≫
        D.T ◁ (actFirstRight false r S ▷ (T' ⊗ T')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [key, hg]; simp only [onTail, T']; monoidal

variable [IsIdempotentComplete C]

/-- The projection to a pipe absorbs the gluing of its inner strands. -/
theorem innerGlue_pipeProj :
    (D.T ◁ innerGlue D S) ▷ (D.Tᘁ : C) ≫ pipeProj D S = pipeProj D S := by
  have h := partSlide_pipe D S
  let g := innerGlue D S
  have hi : g ≫ g = g := (isPartCrossing_inner D S).idem
  have e : (D.T ◁ g) ▷ (D.Tᘁ : C) ≫ pipeGlue D S 1 = pipeGlue D S 1 := by
    simp only [pipeGlue, Matrix.cons_val_one, Matrix.cons_val_fin_one, glue, id_whiskerRight,
      comp_whiskerRight, Category.id_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, hi]
  have p : pipeProj D S = pipeGlue D S 1 ≫ pipeGlue D S 0 ≫ pipeProj D S := by
    rw [← reassoc_of% h.idem_comm, ← Category.assoc, ← pipeProj_incl, Category.assoc,
      pipeIncl_proj, Category.comp_id]
  rw [p, reassoc_of% e]

/-- **The map of a segment absorbs the contraction round its slit.** -/
theorem contraction_segmentMap :
    slitAround D S (contraction (D.actAt 0) (dualActRight θ (D.actAt 0))) ≫ segmentMap D S =
      segmentMap D S := by
  let K := contraction (D.actAt 0) (dualActRight θ (D.actAt 0))
  let s := (D.sheetWeight 0).invᘁ
  have hK : K ≫ D.T ◁ s = D.T ◁ s ≫ K :=
    (whiskerLeft_comp_contraction D (dualActRight_sheetWeightInv D)).symm
  have hw : slitAround D S K ≫ ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) =
      ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫ slitAround D S K := by
    rw [MonoidalCategory.tensorHom_def', ← slitAround_whiskerLeft D S s,
      reassoc_of% slitAround_comp, hK, Category.assoc]
    have ha : ((outerWeight D).hom ▷ innerPipe D S) ▷ (D.Tᘁ : C) ≫ slitAround D S K =
        slitAround D S K ≫ ((outerWeight D).hom ▷ innerPipe D S) ▷ (D.Tᘁ : C) := by
      simp only [slitAround]
      calc
        _ = 𝟙 _ ⊗≫ ((outerWeight D).hom ▷ (D.T ⊗ ((S ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C))) ≫
            D.T ◁ acrossMiddle (S ⊗ (D.Tᘁ : C)) K) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    rw [ha, reassoc_of% slitAround_comp]
  have fin : ∀ {W : C} (p : pipeStrands D S ⟶ W),
      (D.T ◁ innerGlue D S) ▷ (D.Tᘁ : C) ≫ p = p →
      slitAround D S K ≫ ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫
          onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ p =
        ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ s) ≫
          onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ p := fun p hp => by
    rw [reassoc_of% hw, reassoc_of% contraction_onTail, hp]
  exact fin (pipeProj D S) (innerGlue_pipeProj D S)

/-- **The map to a pipe from its strands**, with the outer weight. -/
def pipeMap : pipeStrands D S ⟶ (pipeObject D S).X :=
  (outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫ flipProj D S

/-- **The map of a segment is a flip and the map to the pipe from its strands.** -/
theorem onTail_pipeMap :
    onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ pipeMap D S = segmentMap D S := by
  let g := (D.sheetWeight 0).invᘁ
  have e : dualFlip D D.vertexBar ≫ dualFlip D D.vertex ≫ (D.Tᘁ : C) ◁ g ≫
      dualFlip D D.vertexBar = (D.Tᘁ : C) ◁ g ≫ dualFlip D D.vertexBar := by
    let s := (D.sheetWeight 0).inv
    have h : ∀ t : D.T ⊗ D.T ⟶ D.T ⊗ D.T,
        dualFlip D (t ≫ s ▷ D.T) = (D.Tᘁ : C) ◁ g ≫ dualFlip D t := fun t => by
      simp only [dualFlip, g, s]
      exact (congrArg (transpose D.T (D.Tᘁ : C)) (bentLeftTop_post_fst t _)).trans
        (transpose_whiskerRight _ _)
    have hc : ∀ f f' : D.T ⊗ D.T ⟶ D.T ⊗ D.T,
        dualFlip D f ≫ dualFlip D f' = dualFlip D (f' ≫ f) :=
      fun f f' => (transpose_transpose_comp f' f).symm
    rw [← h, hc, hc]
    congr 1
    rw [Category.assoc, Category.assoc, D.vertex_vertexBar,
      whiskerRight_comp_contraction D (actAt_sheetWeight_inv D 0 1), reassoc_of%
        D.vertexBar_contraction]
  have fin : ∀ {W : C} (p : pipeStrands D S ⟶ W),
      onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫
          (outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫
            onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) ≫ (D.T ⊗ innerPipe D S) ◁ g ≫
              onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ p =
        ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ g) ≫
          onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ p := fun p => by
    simp only [← Category.assoc]
    refine congrArg (· ≫ p) ?_
    simp only [onTail, MonoidalCategory.tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ (D.T ◁ (D.T ⊗ S) ◁ dualFlip D D.vertexBar ≫
          (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C)))) ⊗≫
          D.T ◁ (D.T ⊗ S) ◁ (dualFlip D D.vertex ≫ (D.Tᘁ : C) ◁ g ≫
            dualFlip D D.vertexBar) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (outerWeight D).hom ▷ ((D.T ⊗ S) ⊗ ((D.Tᘁ : C) ⊗ (D.Tᘁ : C))) ⊗≫
          D.T ◁ (D.T ⊗ S) ◁ (dualFlip D D.vertexBar ≫ dualFlip D D.vertex ≫ (D.Tᘁ : C) ◁ g ≫
            dualFlip D D.vertexBar) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [e]; monoidal
  exact fin (pipeProj D S)

/-- **The flip round a slot before the map of a segment** is the weights and the map from the
strands crossed only outside. -/
theorem slitAround_segmentMap :
    slitAround D S (crossTurnBack θ D.T (D.T ◁ θ.inv.app D.T ≫ crossVertex D)) ≫
        segmentMap D S =
      ((outerWeight D).hom ▷ innerPipe D S ⊗ₘ (sheetRatio D).homᘁ) ≫ aroundProj D S := by
  have hw : (sheetRatio D).invᘁ ≫ (D.sheetWeight 0).invᘁ = (D.sheetWeight 1).invᘁ := by
    rw [← comp_rightAdjointMate]; simp [sheetRatio]
  have ha : ∀ f, slitAround D S f ≫ (outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) =
      (outerWeight D).hom ▷ innerPipe D S ▷ (D.Tᘁ : C) ≫ slitAround D S f := by
    intro f
    simp only [slitAround]
    calc
      _ = 𝟙 _ ⊗≫ (D.T ◁ acrossMiddle (S ⊗ (D.Tᘁ : C)) f ≫
          (outerWeight D).hom ▷ (D.T ⊗ ((S ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C)))) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  simp only [segmentMap, aroundProj, slitFlipAround_eq, crossTurnBack_eq_aroundFlip,
    MonoidalCategory.tensorHom_def, Category.assoc]
  rw [reassoc_of% ha, ← slitAround_comp, ← slitAround_comp, slitAround_whiskerLeft,
    slitAround_whiskerLeft]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hw]

/-- **A coupon round a slit before glued strands.** -/
theorem slitFlip_glueStrands (f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) {R W : C}
    {P Z : D.CrossingObject} (π : pipeStrands D S ⟶ P.X) (q : R ⟶ Z.X ⊗ W) :
    D.T ◁ slitFlip f S (D.Tᘁ : C) R ≫ glueStrands D π q =
      glueStrands D (slitAround D S f ≫ π) q := by
  rw [← strandsIso_glueStrands D (slitAround D S f) q]
  simp only [← Category.assoc]
  refine congrArg (· ≫ glueStrands D π q) ?_
  simp only [slitFlip_eq_acrossMiddle, slitAround, strandsIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

end FieldTheoryResults.Orbifold

end
