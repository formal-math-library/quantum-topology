/-
Averaging preserves the weighted trace.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Enclose
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Formula

/-!
# Averaging preserves the weighted trace

For the trace in `C` with the weight `ω²` the average of an endomorphism of the underlying object
of an object of `C_A` has the trace of that endomorphism: each of the averaging steps moves to
the weight, which absorbs it.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.ribbonTrace_averageMap`: that statement.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.loopLeft_sigmaBar_sigma`: the bubble around
  the weight.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum.CrossingObject

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : D.CrossingObject}

/-- A left linear weight absorbs averaging on the left under the trace. -/
theorem ribbonTrace_averageActLeft (h : X.X ⟶ X.X) {B : X.X ⟶ X.X}
    (hB : D.A ◁ B ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ B) :
    TensorCat.ribbonTrace θ (averageActLeft h ≫ B) = TensorCat.ribbonTrace θ (h ≫ B) := by
  have e : averageActLeft h ≫ B =
      coLeft X.bimodule.actLeft ≫ D.A ◁ (h ≫ B) ≫ X.bimodule.actLeft := by
    simp [averageActLeft, coLeft, hB]
  rw [e, TensorCat.ribbonTrace_comm, Category.assoc, act_coLeft X.bimodule.mul_actLeft,
    ribbonTrace_whiskerLeft_comp D.isRibbon,
    leftTrace_contraction D.symmetric D.comul_mul X.bimodule.one_actLeft, Category.comp_id]

/-- A right linear weight absorbs averaging on the right under the trace. -/
theorem ribbonTrace_averageActRight (h : X.X ⟶ X.X) {B : X.X ⟶ X.X}
    (hB : B ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ B) :
    TensorCat.ribbonTrace θ (averageActRight h ≫ B) = TensorCat.ribbonTrace θ (h ≫ B) := by
  have e : averageActRight h ≫ B =
      coRight X.bimodule.actRight ≫ (h ≫ B) ▷ D.A ≫ X.bimodule.actRight := by
    simp [averageActRight, coRight, hB]
  rw [e, TensorCat.ribbonTrace_comm, Category.assoc, act_coRight X.bimodule.actRight_mul,
    ← ribbonTrace_loop θ D.isRibbon.1, loop_whiskerRight_comp,
    loop_contraction_mul D.isRibbon D.symmetric D.comul_mul X.bimodule.actRight_one,
    Category.comp_id]

variable (D) in
/-- The weights of a line bubble closed on the left: the sheet that leaves is a scalar times the
square of `ψ`. -/
theorem coevaluation_bubble (i : Fin 2) :
    (λ_ D.A).inv ≫ TensorCat.coevaluationTwisted θ D.T ▷ D.A ≫
        (α_ (D.Tᘁ : C) D.T D.A).hom ≫
          (D.Tᘁ : C) ◁ ((D.weightAt i.rev ≫ D.weightLeft) ▷ D.A ≫ D.actAt i) ≫
            ε_ D.T (D.Tᘁ : C) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • ((D.psi.hom ≫ D.psi.hom) ≫ ε[D.A]) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h := D.bubble_zero_snd
    simp only [weightAt, weightLeft, Category.assoc] at h ⊢
    exact h
  · have h := D.bubble_zero_fst
    simp only [weightAt, weightLeft, Category.assoc] at h ⊢
    exact h

/-- A sheet that passes a crossing with its other side turns the bubble into the weight of the
region it bounds. -/
theorem loopLeft_above (i : Fin 2) :
    loopLeft θ (X.above i ≫ (D.weightAt i.rev ≫ D.weightLeft) ▷ X.X) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
        actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) := by
  let w := D.weightAt i.rev ≫ D.weightLeft
  have hw : w ▷ D.A ≫ D.actAt i = D.actAt i ≫ w := by
    simp only [w, weightAt_eq_sheetWeight, comp_whiskerRight, Category.assoc]
    rw [show D.weightLeft = D.leftWeight.hom ≫ D.leftWeight.hom from rfl, comp_whiskerRight,
      Category.assoc, D.actAt_leftWeight, reassoc_of% D.actAt_leftWeight,
      reassoc_of% D.actAt_sheetWeight, reassoc_of% D.actAt_sheetWeight]
  have hb : X.above i ≫ w ▷ X.X =
      w ▷ X.X ≫ contraction (D.actAt i) X.bimodule.actLeft :=
    (whiskerRight_comp_contraction D hw).symm
  have hg : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have he : TensorCat.coevaluationTwisted θ D.T ≫ (D.Tᘁ : C) ◁ (w ≫ coRight (D.actAt i)) ≫
      (α_ (D.Tᘁ : C) D.T D.A).inv ≫ ε_ D.T (D.Tᘁ : C) ▷ D.A ≫ (λ_ D.A).hom =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (η[D.A] ≫ D.psi.hom ≫ D.psi.hom) := by
    rw [← copairing_counit hg, ← Linear.comp_smul, ← Linear.smul_comp,
      ← MonoidalLinear.smul_whiskerRight, ← coevaluation_bubble D i]
    unfold coRight
    generalize η[D.A] ≫ Δ[D.A] = c
    generalize TensorCat.coevaluationTwisted θ D.T = v
    calc
      _ = 𝟙 _ ⊗≫ v ⊗≫ (D.Tᘁ : C) ◁ (w ▷ 𝟙_ C ≫ D.T ◁ c) ⊗≫
          (D.Tᘁ : C) ◁ D.actAt i ▷ D.A ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ D.A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (v ▷ 𝟙_ C ≫ ((D.Tᘁ : C) ⊗ D.T) ◁ c) ⊗≫
          (D.Tᘁ : C) ◁ (w ▷ D.A ≫ D.actAt i) ▷ D.A ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ D.A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [hb, contraction_eq]
  unfold loopLeft
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          (D.Tᘁ : C) ◁ (w ≫ coRight (D.actAt i)) ≫ (α_ (D.Tᘁ : C) D.T D.A).inv) ▷ X.X ⊗≫
        (((D.Tᘁ : C) ⊗ D.T) ◁ X.bimodule.actLeft ≫ ε_ D.T (D.Tᘁ : C) ▷ X.X) ⊗≫ 𝟙 _ := by
      simp only [coRight]; monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ≫
          (D.Tᘁ : C) ◁ (w ≫ coRight (D.actAt i)) ≫ (α_ (D.Tᘁ : C) D.T D.A).inv ≫
            ε_ D.T (D.Tᘁ : C) ▷ D.A ≫ (λ_ D.A).hom) ▷ X.X ≫ X.bimodule.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [he, MonoidalLinear.smul_whiskerRight]
      simp [actLeftBy, monoidalComp]

/-- The bubble around the weight of an object is the weight. -/
theorem loopLeft_sigmaBar_sigma (i : Fin 2) :
    loopLeft θ (X.sigmaBar i ≫ X.weightSq ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • X.weightSq := by
  let g := D.psi.hom ≫ D.psi.hom
  let gi := D.psi.inv ≫ D.psi.inv
  have hs := X.isCrossing_sigma i
  have hL : ∀ a, actLeftBy X.bimodule.actLeft a ▷ D.T ≫ X.sigma i =
      X.sigma i ≫ actLeftBy D.bimodule.actLeft a ▷ X.X := fun a => by
    have h := actLeftBy_naturality hs.left.symm a
    rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at h
  have hR : ∀ a, X.X ◁ actRightBy (D.actAt i) a ≫ X.sigma i =
      X.sigma i ≫ D.T ◁ actRightBy X.bimodule.actRight a := fun a => by
    have h := actRightBy_naturality hs.right.symm a
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
  have hO : ∀ a, X.X ◁ actRightBy (D.actAt i.rev) a ≫ X.sigma i =
      X.sigma i ≫ actRightBy (D.actAt i.rev) a ▷ X.X := fun a => by
    have h := actRightBy_naturality hs.rightOther.symm a
    rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
  have hB : ∀ a, actRightBy X.bimodule.actRight a ▷ D.T ≫ X.sigma i =
      X.X ◁ actLeftBy D.bimodule.actLeft a ≫ X.sigma i := fun a => by
    refine actRightBy_whiskerRight_comp ?_ a
    rw [← hs.below_comp, reassoc_of% (contraction_balanced X.bimodule.actRight_mul
      D.bimodule.mul_actLeft)]
  have hsw : D.weightAt 0 ≫ D.weightAt 1 = D.weightAt i ≫ D.weightAt i.rev := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · simp only [weightAt_eq_sheetWeight, Category.assoc]
      change _ = (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫
        (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom
      rw [reassoc_of% D.sheetWeight_comm 1 0, D.sheetWeight_comm 1 0,
        reassoc_of% D.sheetWeight_comm 1 0, reassoc_of% D.sheetWeight_comm 1 0]
  have hK : X.sigmaBar i ≫ X.weightSq ▷ D.T ≫ X.X ◁ D.bubbleWeight ≫ X.sigma i =
      (X.above i ≫ (D.weightAt i.rev ≫ D.weightLeft) ▷ X.X) ≫
        D.T ◁ actRightBy X.bimodule.actRight g := by
    rw [bubbleWeight_eq, hsw]
    simp only [weightSq, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      weightAt_eq, weightLeft_eq, weightLeftInv_eq]
    rw [hO, reassoc_of% hR, ← reassoc_of% (whisker_exchange
        (actRightBy X.bimodule.actRight g) (actLeftBy D.bimodule.actLeft gi)),
      reassoc_of% hB, ← MonoidalCategory.whiskerLeft_comp_assoc (W := X.X)
        (f := actLeftBy D.bimodule.actLeft gi),
      actLeftBy_comp D.bimodule.mul_actLeft _
        (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right,
      show gi ≫ D.psi.hom ≫ D.psi.hom = 𝟙 D.A by simp [gi],
      actLeftBy_id D.bimodule.one_actLeft, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      reassoc_of% hL, reassoc_of% X.sigmaBar_sigma i]
    simp only [g]
    rw [whisker_exchange, ← comp_whiskerRight_assoc, D.actLeftBy_actAtBy_comm,
      comp_whiskerRight_assoc]
  rw [hK, loopLeft_comp_whiskerLeft, loopLeft_above, Linear.smul_comp]
  rfl

/-- The weight is right linear. -/
theorem weightSq_actRight :
    X.weightSq ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ X.weightSq := by
  have hg : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  simp only [weightSq, comp_whiskerRight, Category.assoc]
  rw [whiskerRight_actRightBy X.bimodule.actRight_mul hg.mul_left hg.mul_right,
    reassoc_of% (actLeftBy_actRight X.bimodule.actLeft_actRight (D.psi.hom ≫ D.psi.hom))]

/-- The weight is left linear. -/
theorem weightSq_actLeft :
    D.A ◁ X.weightSq ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ X.weightSq := by
  have hg : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  simp only [weightSq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actRightBy_actLeft X.bimodule.actLeft_actRight,
    reassoc_of% (whiskerLeft_actLeftBy X.bimodule.mul_actLeft hg.mul_left hg.mul_right)]

/-- Enclosing preserves the weighted trace. -/
theorem ribbonTrace_enclose (i : Fin 2) (h : X.X ⟶ X.X) :
    TensorCat.ribbonTrace θ (enclose i h ≫ X.weightSq) =
      TensorCat.ribbonTrace θ (h ≫ X.weightSq) := by
  rw [enclose, Linear.smul_comp, TensorCat.ribbonTrace_smul,
    ribbonTrace_averageActRight _ X.weightSq_actRight, lineLoop,
    ← loop_comp_whiskerRight, ribbonTrace_loop θ D.isRibbon.1]
  simp only [throughLine, Category.assoc]
  rw [← Category.assoc (X.X ◁ D.bubbleWeight), TensorCat.ribbonTrace_comm]
  simp only [Category.assoc]
  rw [ribbonTrace_whiskerLeft_comp D.isRibbon, X.loopLeft_sigmaBar_sigma, Linear.comp_smul,
    TensorCat.ribbonTrace_smul, smul_smul, ← Units.val_mul]
  simp [zpow_neg]

/-- **Averaging preserves the weighted trace.** -/
theorem ribbonTrace_averageMap [IsAlgClosed k] [TensorCat.IsFusion k C] (h : X.X ⟶ X.X) :
    TensorCat.ribbonTrace θ ((averageMap h).1 ≫ X.weightSq) =
      TensorCat.ribbonTrace θ (h ≫ X.weightSq) := by
  change TensorCat.ribbonTrace θ (enclose 0 (enclose 1 (averageActLeft h)) ≫ _) = _
  rw [ribbonTrace_enclose, ribbonTrace_enclose, ribbonTrace_averageActLeft h X.weightSq_actLeft]

end DefectTQFT.SpecialOrbifoldDatum.CrossingObject

end
