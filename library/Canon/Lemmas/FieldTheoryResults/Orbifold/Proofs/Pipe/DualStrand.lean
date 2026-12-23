/-
A crossing of a bimodule bent along the duality.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.ReversedInverse
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualInverse

/-!
# Strands with the opposite direction

A linear crossing with a linear inverse that slides past the vertices gives one of the dual
bimodule.  The crossing of the dual is the crossing back, bent; its inverse is the bent crossing
with a weight, by the laws with the line reversed.

## Main definitions

* `FieldTheoryResults.Orbifold.dualStrandBar`: the crossing back of the dual.

## Main results

* `FieldTheoryResults.Orbifold.isCrossing_transpose`, `FieldTheoryResults.Orbifold.isCrossingBar_dualStrandBar`.
* `FieldTheoryResults.Orbifold.transpose_comp_dualStrandBar`, `dualStrandBar_comp_transpose`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : C} {P : BimoduleStructure D.A D.A X} {i : Fin 2} {t : X ⊗ D.T ⟶ D.T ⊗ X}
  {t' : D.T ⊗ X ⟶ X ⊗ D.T}

attribute [local instance] linePairing

/-- The crossing of the dual is linear. -/
theorem isCrossing_transpose (h' : D.IsCrossingBar P i t') :
    D.IsCrossing (dualBimodule D P) i (transpose X (Xᘁ : C) t') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : coLeft D.bimodule.actLeft ▷ X ≫ (α_ D.A D.T X).hom ≫ D.A ◁ t' ≫
        (α_ D.A X D.T).inv ≫ P.actLeft ▷ D.T = t' := by
      have e := h'.left
      simp only [actFirstLeft, Category.assoc] at e
      rw [← e, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        coLeft_act D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft, id_whiskerRight,
        Category.id_comp]
    simp only [dualBimodule]
    rw [← coLeft_contraction, Category.assoc, Category.assoc, dualActLeft_transpose,
      Iso.inv_hom_id_assoc, ← transpose_whiskerRight, h]
  · have h : D.T ◁ coRight P.actRight ≫ (α_ D.T X D.A).inv ≫ t' ▷ D.A ≫
        (α_ X D.T D.A).hom ≫ X ◁ D.actAt i = t' := by
      have e := h'.right
      simp only [actSecondRight, Category.assoc] at e
      rw [← e, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        coRight_act D.comul_mul P.actRight_one P.actRight_mul,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    simp only [dualBimodule]
    rw [← coLeft_contraction, ← bendOutput_coRight D.isRibbon D.symmetric,
      ← Category.assoc, transpose_bendOutput, Category.assoc, Iso.hom_inv_id_assoc,
      ← transpose_whiskerLeft]
    simp only [Category.assoc]
    rw [h]
  · refine (actLeft_comm_of_coLeft ?_).symm
    simp only [dualBimodule]
    rw [coLeft_actFirstLeft, coLeft_actFirstLeft, Category.assoc,
      ← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_transpose, ← Category.assoc,
      ← transpose_whiskerLeft, ← h'.comp_below, Category.assoc, Category.assoc,
      contraction_coaction P.actRight_mul D.bimodule.mul_actLeft]
  · have e : IsBalancedPairing (D.actAt i) P.actLeft t' := by
      rw [← h'.above_comp]
      exact (contraction_isBalanced (D.actAt_mul i) P.mul_actLeft).comp _
    unfold IsBalancedPairing at e
    simp only [actSecondRight, dualBimodule, Category.assoc]
    rw [transpose_dualActLeft, ← transpose_whiskerRight, e]
  · have hc : ∀ ov, transpose X (Xᘁ : C) (BraidedCategory.crossLeftwards ov D.A X).inv =
        (BraidedCategory.crossLeftwards ov D.A (Xᘁ : C)).hom := by
      intro ov
      cases ov
      · exact transpose_braiding_inv
      · exact transpose_braiding
    let c := BraidedCategory.crossLeftwards (decide (i = 0)) D.A X
    have h : crossPair t' c.inv ≫ X ◁ D.actAt i.rev = D.actAt i.rev ▷ X ≫ t' := by
      have e := h'.rightOther
      simp only [actFirstRight, actSecondRight, Category.assoc] at e
      simp only [crossPair, Category.assoc]
      rw [← e]
      simp [c]
    simp only [actSecondRight, Category.assoc]
    rw [← transpose_whiskerRight, ← h, transpose_whiskerLeft, transpose_crossPair, hc]
    simp [crossPairBar, actFirstRight]

variable (D P) in
/-- The weight of the middle of a crossing with the line reversed. -/
def reversedWeight : X ⟶ X :=
  actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ≫ actRightBy P.actRight (D.psi.hom ≫ D.psi.hom)

variable (D P) in
/-- Its inverse. -/
def reversedWeightInv : X ⟶ X :=
  actLeftBy P.actLeft (D.psi.hom ≫ D.psi.hom) ≫ actRightBy P.actRight (D.psi.inv ≫ D.psi.inv)

/-- The inverse weight undoes the weight. -/
theorem reversedWeightInv_comp : reversedWeightInv D P ≫ reversedWeight D P = 𝟙 X := by
  have ha := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have hb := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  simp only [reversedWeight, reversedWeightInv, Category.assoc]
  rw [← reassoc_of% actLeftBy_naturality
      (actRightBy_actLeft P.actLeft_actRight (D.psi.inv ≫ D.psi.inv)),
    reassoc_of% actLeftBy_comp P.mul_actLeft _ ha.mul_right,
    actRightBy_comp P.actRight_mul _ hb.mul_left]
  simp [actLeftBy_id P.one_actLeft, actRightBy_id P.actRight_one]

/-- The dual weight is linear for both dual actions. -/
theorem reversedWeight_dual {a b : D.A ⟶ D.A} (ha : IsCentralEnd a) (hb : IsCentralEnd b) :
    D.A ◁ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b)ᘁ ≫ (dualBimodule D P).actLeft =
        (dualBimodule D P).actLeft ≫ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b)ᘁ ∧
      (actLeftBy P.actLeft a ≫ actRightBy P.actRight b)ᘁ ▷ D.A ≫ (dualBimodule D P).actRight =
        (dualBimodule D P).actRight ≫ (actLeftBy P.actLeft a ≫ actRightBy P.actRight b)ᘁ := by
  rw [comp_rightAdjointMate, rightAdjointMate_actLeftBy, rightAdjointMate_actRightBy D.isRibbon]
  let Q := dualBimodule D P
  change D.A ◁ (actLeftBy Q.actLeft b ≫ actRightBy Q.actRight a) ≫ Q.actLeft = _ ∧
    (actLeftBy Q.actLeft b ≫ actRightBy Q.actRight a) ▷ D.A ≫ Q.actRight = _
  constructor
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, actRightBy_actLeft Q.actLeft_actRight,
      reassoc_of% whiskerLeft_actLeftBy Q.mul_actLeft hb.mul_left hb.mul_right]
    rfl
  · rw [comp_whiskerRight, Category.assoc,
      whiskerRight_actRightBy Q.actRight_mul ha.mul_left ha.mul_right,
      reassoc_of% actLeftBy_actRight Q.actLeft_actRight b]
    rfl

variable (D P) in
/-- The crossing back of the dual of a crossing: the crossing bent twice, with weights. -/
def dualStrandBar (t : X ⊗ D.T ⟶ D.T ⊗ X) : D.T ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ D.T :=
  D.T ◁ (reversedWeight D P)ᘁ ≫
    rightMate ((D.Tᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ D.T) (X ⊗ (D.Tᘁ : C)) (D.T ⊗ (Xᘁ : C))
      (D.bendCrossing t) ≫ (reversedWeightInv D P)ᘁ ▷ D.T

/-- The mate of a bent crossing back is the crossing of the dual. -/
theorem rightMate_bendCrossingBar :
    rightMate (X ⊗ (D.Tᘁ : C)) (D.T ⊗ (Xᘁ : C)) ((D.Tᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ D.T)
        (D.bendCrossingBar t') = transpose X (Xᘁ : C) t' := by
  rw [rightMate_transpose', bendCrossingBar_eq_transposeBack, transpose_transposeBack]

/-- The mate of the contraction below a bent crossing. -/
theorem rightMate_bentBelow (P : BimoduleStructure D.A D.A X) :
    rightMate ((D.Tᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ D.T) ((D.Tᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ D.T)
        (contraction (dualActLeft D.bimodule.actLeft) P.actLeft) =
      contraction (dualBimodule D P).actRight D.bimodule.actLeft :=
  rightMate_contraction _ (dualActLeft_evaluation _) (by
    rw [linePairing_evaluation, ← bendInput_coLeft D.isRibbon D.symmetric,
      reassoc_of% bendInput_evaluationTwisted D.isRibbon]
    simp)

/-- The mate of the contraction above a bent crossing. -/
theorem rightMate_bentAbove (P : BimoduleStructure D.A D.A X) :
    rightMate (X ⊗ (D.Tᘁ : C)) (D.T ⊗ (Xᘁ : C)) (X ⊗ (D.Tᘁ : C)) (D.T ⊗ (Xᘁ : C))
        (contraction P.actRight (dualActRight θ (D.actAt i))) =
      contraction (D.actAt i) (dualBimodule D P).actLeft :=
  rightMate_contraction _ (by
    rw [linePairing_evaluation, dualActRight_evaluationTwisted D.isRibbon]
    simp) (by
    change coLeft (dualActRight θ P.actRight) ▷ X ≫ _ = _
    rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])

variable (h : D.IsCrossing P i t) (h' : D.IsCrossingBar P i t')
  (ts : t ≫ t' = contraction P.actRight D.bimodule.actLeft)
  (st : t' ≫ t = contraction (D.actAt i) P.actLeft)
  (hS : dblCross t t ≫ vertexAt D i ▷ X =
    X ◁ vertexAt D i ≫ dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom)
  (hS' : dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
    X ◁ vertexAt D i.rev ≫ dblCross t t)

include h h' ts st hS hS'

/-- The crossing of the dual and then the crossing back. -/
theorem transpose_comp_dualStrandBar :
    transpose X (Xᘁ : C) t' ≫ dualStrandBar D P t =
      contraction (dualBimodule D P).actRight D.bimodule.actLeft := by
  have e := congrArg (rightMate ((D.Tᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ D.T)
    ((D.Tᘁ : C) ⊗ X) ((Xᘁ : C) ⊗ D.T)) (bend_bendBar h h' ts st hS hS')
  rw [CenterInduction.rightMate_comp (Y := X ⊗ (D.Tᘁ : C)) (Y' := D.T ⊗ (Xᘁ : C)),
    CenterInduction.rightMate_comp (Y := X ⊗ (D.Tᘁ : C)) (Y' := D.T ⊗ (Xᘁ : C)),
    CenterInduction.rightMate_comp (Y := (D.Tᘁ : C) ⊗ X) (Y' := (Xᘁ : C) ⊗ D.T),
    CenterInduction.rightMate_whiskerRight, CenterInduction.rightMate_whiskerLeft,
    rightMate_bendCrossingBar, rightMate_bentBelow, rightMate_eq_rightAdjointMate] at e
  simp only [Category.assoc] at e
  rw [show actLeftBy P.actLeft (D.psi.inv ≫ D.psi.inv) ≫
    actRightBy P.actRight (D.psi.hom ≫ D.psi.hom) = reversedWeight D P from rfl] at e
  simp only [dualStrandBar]
  rw [reassoc_of% e, reassoc_of% whiskerRight_comp_contraction D
      (show (reversedWeight D P)ᘁ ▷ D.A ≫ _ = _ from (reversedWeight_dual
        (P := P) (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv)
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi)).2),
    ← comp_whiskerRight, ← comp_rightAdjointMate, reversedWeightInv_comp, rightAdjointMate_id,
    id_whiskerRight, Category.comp_id]

/-- The crossing back of the dual and then the crossing. -/
theorem dualStrandBar_comp_transpose :
    dualStrandBar D P t ≫ transpose X (Xᘁ : C) t' =
      contraction (D.actAt i) (dualBimodule D P).actLeft := by
  have e := congrArg (rightMate (X ⊗ (D.Tᘁ : C)) (D.T ⊗ (Xᘁ : C))
    (X ⊗ (D.Tᘁ : C)) (D.T ⊗ (Xᘁ : C))) (bendBar_bend h h' ts st hS hS')
  rw [CenterInduction.rightMate_comp (Y := (D.Tᘁ : C) ⊗ X) (Y' := (Xᘁ : C) ⊗ D.T),
    CenterInduction.rightMate_comp (Y := (D.Tᘁ : C) ⊗ X) (Y' := (Xᘁ : C) ⊗ D.T),
    CenterInduction.rightMate_comp (Y := X ⊗ (D.Tᘁ : C)) (Y' := D.T ⊗ (Xᘁ : C)),
    CenterInduction.rightMate_whiskerLeft, CenterInduction.rightMate_whiskerRight,
    rightMate_bendCrossingBar, rightMate_bentAbove, rightMate_eq_rightAdjointMate] at e
  simp only [Category.assoc] at e
  rw [show actLeftBy P.actLeft (D.psi.hom ≫ D.psi.hom) ≫
    actRightBy P.actRight (D.psi.inv ≫ D.psi.inv) = reversedWeightInv D P from rfl] at e
  simp only [dualStrandBar, Category.assoc]
  rw [e, reassoc_of% whiskerLeft_contraction_comm i
      (show D.A ◁ (reversedWeight D P)ᘁ ≫ _ = _ from (reversedWeight_dual
        (P := P) (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv)
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi)).1),
    ← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate, reversedWeightInv_comp,
    rightAdjointMate_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The crossing back of the dual is linear. -/
theorem isCrossingBar_dualStrandBar :
    D.IsCrossingBar (dualBimodule D P) i (dualStrandBar D P t) := by
  have below : dualStrandBar D P t ≫ contraction (dualBimodule D P).actRight D.bimodule.actLeft =
      dualStrandBar D P t := by
    have e : contraction (dualActLeft D.bimodule.actLeft) P.actLeft ≫ D.bendCrossing t =
        D.bendCrossing t :=
      contraction_comp D.comul_mul (dualActLeft_one D.bimodule.one_actLeft)
        (dualActLeft_mul D.bimodule.mul_actLeft) (D.bendCrossing_isBalanced h.left)
    simp only [dualStrandBar, Category.assoc]
    rw [whiskerRight_comp_contraction D
        (show (reversedWeightInv D P)ᘁ ▷ D.A ≫ _ = _ from (reversedWeight_dual
          (P := P) (D.isCentralEnd_psi.comp D.isCentralEnd_psi)
          (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv)).2),
      ← rightMate_bentBelow P, ← reassoc_of% CenterInduction.rightMate_comp
        (X := (D.Tᘁ : C) ⊗ X) (X' := (Xᘁ : C) ⊗ D.T), e]
  refine IsCrossingBar.of_inverse (isCrossing_transpose h') ?_ below
    (transpose_comp_dualStrandBar h h' ts st hS hS')
    (dualStrandBar_comp_transpose h h' ts st hS hS')
  rw [← dualStrandBar_comp_transpose h h' ts st hS hS', Category.assoc,
    transpose_comp_dualStrandBar h h' ts st hS hS', below]

end FieldTheoryResults.Orbifold

end
