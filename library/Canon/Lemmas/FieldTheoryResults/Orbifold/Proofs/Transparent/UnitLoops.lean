/-
The loops at the right strands of the pipes, around the unit.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMates
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Intertwiner
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.UnitWalls

/-!
# The right loops of the pipes around the unit

The crossings of the right strands of a pipe are bends of the crossings of the left ones, with
weights.  Around the unit each of the two right loops is a bubble, read between `η ψ²` and
`ψ² ε`.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeGi`, `pipeGo`: the crossings back at the right strands; the one in
  front is `FieldTheoryResults.Orbifold.dualFront`.

## Main results

* `FieldTheoryResults.Orbifold.innerRightLoop_unit`, `outerRightLoop_unit`: the values of the two loops.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- The crossing of an object back over the inner right strand of a pipe, with the weight of
that strand. -/
def pipeGi (X : D.CrossingObject) : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C) :=
  D.bendCrossing (X.sigma 0) ≫ X.X ◁ (D.weightAt 1)ᘁ

/-- The crossing of an object back over the outer right strand of a pipe, with the weight left
of that strand. -/
def pipeGo (X : D.CrossingObject) : (D.Tᘁ : C) ⊗ X.X ⟶ X.X ⊗ (D.Tᘁ : C) :=
  D.bendCrossing (X.sigma 0) ≫ X.X ◁ D.weightLeftᘁ

/-- The trace of an endomorphism of the unit is itself. -/
theorem ribbonTrace_unitEnd [IsAlgClosed k] [TensorCat.IsFusion k C]
    (D : SpecialOrbifoldDatum k θ) (z : 𝟙_ C ⟶ 𝟙_ C) : TensorCat.ribbonTrace θ z = z := by
  rw [← TensorCat.endScalar_smul_id_eq (TensorCat.IsTensor.unit_end (k := k)) z,
    TensorCat.ribbonTrace_smul]
  congr 1
  exact TensorCat.ribbonDim_unit θ D.isRibbon.1.app_unit

/-- A line alone round a loop is its trace. -/
theorem loop_unit_conj [IsAlgClosed k] [TensorCat.IsFusion k C] (D : SpecialOrbifoldDatum k θ)
    {S : C} (G : S ⟶ S) :
    loop θ ((λ_ S).hom ≫ G ≫ (λ_ S).inv) = TensorCat.ribbonTrace θ G := by
  rw [← ribbonTrace_unitEnd D (loop θ _), ribbonTrace_loop θ D.isRibbon.1,
    TensorCat.ribbonTrace_comm]
  simp

/-- The trace of the action of an element beside the weights of the sheets is the value of a
bubble. -/
theorem ribbonTrace_act_sheetsWeight [IsAlgClosed k] [TensorCat.IsFusion k C] (e : 𝟙_ C ⟶ D.A) :
    TensorCat.ribbonTrace θ (D.sheetsWeight ≫ (λ_ D.T).inv ≫ e ▷ D.T ≫ D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (e ≫ D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
  have hb0 : (ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ D.sheetsWeight ▷ (D.Tᘁ : C)) ≫
      (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
        evaluationTwisted θ D.T =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := D.bubble_fst_snd
  rw [← Linear.comp_smul, ← hb0]
  let Y := D.sheetsWeight ≫ (λ_ D.T).inv ≫ e ▷ D.T ≫ D.bimodule.actLeft
  have h1 : loop θ ((λ_ D.T).hom ≫ Y ≫ (λ_ D.T).inv) =
      η_ D.T (D.Tᘁ : C) ≫ Y ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T := by
    simp only [loop]
    monoidal
  have h2 : TensorCat.ribbonTrace θ Y = loop θ ((λ_ D.T).hom ≫ Y ≫ (λ_ D.T).inv) := by
    rw [loop_unit_conj D]
  rw [h2, h1]
  calc
    _ = 𝟙 _ ⊗≫ (η_ D.T (D.Tᘁ : C) ≫ D.sheetsWeight ▷ (D.Tᘁ : C)) ⊗≫
        (𝟙_ C ◁ 𝟙 (D.T ⊗ (D.Tᘁ : C)) ≫ e ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        D.bimodule.actLeft ▷ (D.Tᘁ : C) ⊗≫ evaluationTwisted θ D.T := by
      simp only [Y]
      monoidal
    _ = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ D.sheetsWeight ▷ (D.Tᘁ : C))) ⊗≫
        D.bimodule.actLeft ▷ (D.Tᘁ : C) ⊗≫ evaluationTwisted θ D.T := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by monoidal

/-- The crossings of the unit onto a sheet and back are coactions. -/
theorem sigma_unitObject (i : Fin 2) :
    D.unitObject.sigma i = D.bimodule.actLeft ≫ coRight (D.actAt i) := by
  change D.A ◁ D.leftWeight.hom ≫ D.unitTau i ≫ (D.sheetWeight i).hom ▷ D.A = _
  rw [unitTau_eq, Category.assoc, Category.assoc, reassoc_of% D.actLeft_leftWeight,
    ← coRight_natural (D.actAt_sheetWeight i i), ← Category.assoc D.leftWeight.hom,
    ← Category.assoc (D.leftWeight.hom ≫ _)]
  have h : (D.leftWeight.hom ≫ D.unitWeight i) ≫ (D.sheetWeight i).hom = 𝟙 _ := by
    rw [unitWeight, ← Category.assoc D.leftWeight.hom]
    change ((D.leftWeight.hom ≫ D.leftWeight.inv) ≫ (D.sheetWeight i).inv) ≫ _ = _
    simp
  rw [h, Category.id_comp]

/-- The crossing back of the unit from a sheet is a coaction. -/
theorem sigmaBar_unitObject (i : Fin 2) :
    D.unitObject.sigmaBar i = D.actAt i ≫ coLeft D.bimodule.actLeft := by
  change (D.sheetWeight i).hom ▷ D.A ≫ D.unitTauBar i ≫ D.A ◁ D.leftWeight.hom = _
  rw [unitTauBar_eq, Category.assoc, Category.assoc, reassoc_of% D.actAt_sheetWeight i i,
    ← coLeft_natural D.actLeft_leftWeight]
  have h : (D.sheetWeight i).hom ≫ D.unitWeight i ≫ D.leftWeight.hom = 𝟙 _ := by
    rw [D.unitWeight_leftWeight, Iso.hom_inv_id]
  rw [reassoc_of% h]

set_option backward.isDefEq.respectTransparency false in
/-- The unit passes in front of the dual line label as the bent coaction. -/
theorem dualFront_unitObject : dualFront D.unitObject =
    D.A ◁ coRight (dualActLeft D.bimodule.actLeft) ≫ (α_ D.A (D.Tᘁ : C) D.A).inv ≫
      dualActRight θ (D.actAt 1) ▷ D.A := by
  let R := dualActRight θ (D.actAt 1)
  let L := dualActLeft D.bimodule.actLeft
  have mul_R : μ[D.A] ▷ (D.Tᘁ : C) ≫ R = (α_ D.A D.A (D.Tᘁ : C)).hom ≫ D.A ◁ R ≫ R :=
    dualActRight_mul D.isRibbon (D.actAt_mul 1)
  have hc : D.A ◁ coRight L ≫ (α_ D.A (D.Tᘁ : C) D.A).inv ≫ R ▷ D.A = R ≫ coRight L := by
    have h : R ▷ D.A ≫ L = ((α_ D.A (D.Tᘁ : C) D.A).hom ≫ D.A ◁ L) ≫ R := by
      rw [Category.assoc]
      exact dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt 1)
    rw [coRight_natural (r := (α_ D.A (D.Tᘁ : C) D.A).hom ≫ D.A ◁ L) h]
    simp only [coRight]
    monoidal
  have hu : reversedWeight D D.unitObject.bimodule = 𝟙 D.A ∧
      reversedWeightInv D D.unitObject.bimodule = 𝟙 D.A := by
    have ha := D.isCentralEnd_psi.comp D.isCentralEnd_psi
    have hb := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
    constructor
    · change actLeftBy μ[D.A] _ ≫ actRightBy μ[D.A] _ = _
      rw [actLeftBy_mul hb, actRightBy_mul ha]
      simp
    · change actLeftBy μ[D.A] _ ≫ actRightBy μ[D.A] _ = _
      rw [actLeftBy_mul ha, actRightBy_mul hb]
      simp
  have hR : contraction μ[D.A] R ≫ R = R := by
    rw [← act_coLeft mul_R, Category.assoc,
      coLeft_act D.comul_mul (dualActRight_one D.isRibbon (D.actAt_one 1)) mul_R, Category.comp_id]
  rw [dualFront, sigmaBar_unitObject, bendCrossingBar_act_comp,
    bendInput_coLeft D.isRibbon D.symmetric]
  change contraction μ[D.A] R ≫ reversedWeight D D.unitObject.bimodule ▷ (D.Tᘁ : C) ≫
    (D.A ◁ coRight L ≫ (α_ D.A (D.Tᘁ : C) D.A).inv ≫ R ▷ D.A) ≫
      (D.Tᘁ : C) ◁ reversedWeightInv D D.unitObject.bimodule = _
  rw [hu.1, hu.2, hc]
  change contraction μ[D.A] R ≫ (𝟙 D.A : D.A ⟶ D.A) ▷ (D.Tᘁ : C) ≫ (R ≫ coRight L) ≫
    (D.Tᘁ : C) ◁ (𝟙 D.A : D.A ⟶ D.A) = _
  simp [reassoc_of% hR]

/-- The weight of a sheet, dual, is an element acting on the dual line. -/
theorem weightAt_dual (i : Fin 2) :
    (D.weightAt i)ᘁ = actLeftBy (dualActRight θ (D.actAt i)) (D.psi.hom ≫ D.psi.hom) := by
  rw [← rightAdjointMate_actRightBy D.isRibbon, weightAt,
    actRightBy_comp (D.actAt_mul i) _ D.psi_mul_left]

/-- The dual weight of a sheet is linear for the dual left action. -/
theorem weightAt_dual_linear (i : Fin 2) :
    (D.weightAt i)ᘁ ▷ D.A ≫ dualActLeft D.bimodule.actLeft =
      dualActLeft D.bimodule.actLeft ≫ (D.weightAt i)ᘁ := by
  rw [weightAt_dual]
  exact actLeftBy_actRight (dualActRight_dualActLeft D.isRibbon (D.actLeft_actAt i)) _

/-- A crossing back of the unit over a right strand, read at a weighted counit. -/
theorem bendCrossing_sigma_unit_counit (V : D.T ⟶ D.T) :
    (D.bendCrossing (D.unitObject.sigma 0) ≫ D.unitObject.X ◁ Vᘁ) ≫
        ((D.psi.hom ≫ D.psi.hom) ≫ ε[D.A]) ▷ (D.Tᘁ : C) =
      (D.weightAt 0)ᘁ ▷ D.A ≫ dualActLeft D.bimodule.actLeft ≫ Vᘁ ≫
        (λ_ (D.Tᘁ : C)).inv := by
  rw [sigma_unitObject]
  erw [bendCrossing_act_comp, bendOutput_coRight D.isRibbon D.symmetric]
  let g := D.psi.hom ≫ D.psi.hom
  let R := dualActRight θ (D.actAt 0)
  have hg : IsCentralEnd g := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hq : coLeft R ≫ (g ≫ ε[D.A]) ▷ (D.Tᘁ : C) =
      actLeftBy R g ≫ (λ_ (D.Tᘁ : C)).inv := by
    rw [← cancel_mono (λ_ (D.Tᘁ : C)).hom]
    simp only [coLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [whisker_exchange_assoc, leftUnitor_naturality, ← associator_naturality_left_assoc]
    generalize hc : η[D.A] ≫ Δ[D.A] = c
    calc
      _ = (λ_ (D.Tᘁ : C)).inv ≫ (c ≫ (g ≫ ε[D.A]) ▷ D.A ≫ (λ_ D.A).hom) ▷ (D.Tᘁ : C) ≫ R := by
        monoidal
      _ = _ := by subst hc; rw [copairing_counit hg]; rfl
  have hw : (D.weightAt 0)ᘁ = actLeftBy R g := weightAt_dual 0
  rw [hw]
  change (((coLeft R) ▷ D.A ≫ (α_ D.A (D.Tᘁ : C) D.A).hom ≫
      D.A ◁ dualActLeft D.bimodule.actLeft) ≫ D.A ◁ Vᘁ) ≫ (g ≫ ε[D.A]) ▷ (D.Tᘁ : C) = _
  simp only [Category.assoc]
  rw [whisker_exchange, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hq]
  simp

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

set_option backward.isDefEq.respectTransparency false in
/-- The inner right loop of the unit, read at the weighted counit. -/
theorem innerRightLoop_unit :
    loop θ ((β_ D.unitObject.X (D.Tᘁ : C)).hom ≫ pipeGi D.unitObject) ≫
        (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • ((D.psi.hom ≫ D.psi.hom) ≫ ε[D.A]) := by
  refine SpecialOrbifoldDatum.eq_of_ribbonTrace_comp (k := k) θ fun (e : 𝟙_ C ⟶ D.A) => ?_
  let f : D.A ⟶ D.A := (ρ_ D.A).inv ≫ D.A ◁ e ≫ μ[D.A]
  have hf : η[D.A] ≫ f = e := by
    simp only [f]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    simp [unitors_equal]
  have hm := ribbonTrace_act_sheetsWeight (D := D) e
  rw [TensorCat.ribbonTrace_comm θ _ e, TensorCat.ribbonTrace_comm θ _ e, ribbonTrace_unitEnd D,
    ribbonTrace_unitEnd D, Linear.comp_smul, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  simp only [Category.assoc] at hm ⊢
  rw [← hm]
  have hs : D.sheetsWeight = D.weightAt 1 ≫ D.weightAt 0 := by
    simp only [sheetsWeight, weightAt, Category.assoc]
    rfl
  have key : e ▷ (D.Tᘁ : C) ≫ (β_ D.A (D.Tᘁ : C)).hom ≫
      (D.weightAt 0)ᘁ ▷ D.A ≫ dualActLeft D.bimodule.actLeft ≫ (D.weightAt 1)ᘁ ≫
        (λ_ (D.Tᘁ : C)).inv =
      (λ_ (D.Tᘁ : C)).hom ≫ (D.sheetsWeight ≫ actLeftBy D.bimodule.actLeft f)ᘁ ≫
        (λ_ (D.Tᘁ : C)).inv := by
    rw [reassoc_of% weightAt_dual_linear (D := D) 0, braiding_naturality_left_assoc, hs,
      comp_rightAdjointMate, comp_rightAdjointMate, rightAdjointMate_actLeftBy, actRightBy, hf]
    simp
  have hF := bendCrossing_sigma_unit_counit (D := D) (D.weightAt 1)
  simp only [Category.assoc] at hF
  simp only [pipeGi, Category.assoc]
  erw [hF, key]
  rw [loop_unit_conj D, TensorCat.ribbonTrace_rightAdjointMate D.isRibbon, actLeftBy, hf]

set_option backward.isDefEq.respectTransparency false in
/-- The outer right loop of the unit between `η ψ²` and the weighted counit. -/
theorem outerRightLoop_unit :
    (η[D.A] ≫ D.psi.hom ≫ D.psi.hom) ≫ loop θ (dualFront D.unitObject ≫ pipeGo D.unitObject) ≫
        (D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) := by
  let g := D.psi.hom ≫ D.psi.hom
  let L := dualActLeft D.bimodule.actLeft
  have htr : TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      η[D.A] ≫ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≫ ε[D.A] :=
    ribbonTrace_of_leftLinear D.isCentralEnd_psi_four.mul_left
  have hm := ribbonTrace_act_sheetsWeight (D := D) (η[D.A] ≫ g)
  rw [← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  simp only [pipeGo]
  rw [dualFront_unitObject]
  have hfo : (η[D.A] ≫ g) ▷ (D.Tᘁ : C) ≫ D.A ◁ coRight L ≫ (α_ D.A (D.Tᘁ : C) D.A).inv ≫
      dualActRight θ (D.actAt 1) ▷ D.A =
      (λ_ (D.Tᘁ : C)).hom ≫ coRight L ≫ (D.weightAt 1)ᘁ ▷ D.A := by
    rw [← whisker_exchange_assoc, weightAt_dual, actLeftBy,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight]
    simp [g]
  have hF := bendCrossing_sigma_unit_counit (D := D) D.weightLeft
  simp only [Category.assoc] at hF hfo ⊢
  erw [hF, reassoc_of% hfo]
  rw [reassoc_of% weightAt_dual_linear (D := D) 0, reassoc_of% weightAt_dual_linear (D := D) 1,
    reassoc_of% coRight_act D.comul_mul (dualActLeft_one D.bimodule.one_actLeft)
      (dualActLeft_mul D.bimodule.mul_actLeft)]
  have hw : D.weightLeft = (λ_ D.T).inv ≫ (η[D.A] ≫ g) ▷ D.T ≫ D.bimodule.actLeft := by
    rw [weightLeft, actLeftBy_comp D.bimodule.mul_actLeft _ D.psi_mul_right]
    rfl
  have hs : D.sheetsWeight = D.weightAt 0 ≫ D.weightAt 1 := by
    have e : (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom = (D.sheetWeight 0).hom ≫
        (D.sheetWeight 1).hom := actRightBy_naturality (D.actAt_sheetWeight 0 1) _
    change (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom ≫
        (D.sheetWeight 0).hom = ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫
          (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom
    simp only [Category.assoc, reassoc_of% e, e]
  have hG : (D.weightAt 1)ᘁ ≫ (D.weightAt 0)ᘁ ≫ D.weightLeftᘁ =
      (D.weightLeft ≫ D.sheetsWeight)ᘁ := by
    simp [hs, comp_rightAdjointMate]
  rw [reassoc_of% hG, loop_unit_conj D, TensorCat.ribbonTrace_rightAdjointMate D.isRibbon,
    TensorCat.ribbonTrace_comm, hw, hm, htr]
  simp [g]

end FieldTheoryResults.Orbifold

end
