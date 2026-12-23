/-
`C_A` has right duals.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Braided
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualMaps

/-!
# Duality in `C_A`

The evaluation and coevaluation of an object and its dual satisfy the zigzag identities, so `C_A`
is right rigid, and through the forgetful functor they are the cap and the cup.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.dualEvaluation`, `dualCoevaluation`.
* `CrossingObject.dualPairing`, `rightRigidCategory`.
* `CrossingObject.map_evaluation`, `map_coevaluation`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject)

omit [BraidedCategory C] [IsIdempotentComplete C] [Preadditive C] [MonoidalPreadditive C] in
/-- An action followed by a map, dualised, is the mate of the map before the dual action. -/
theorem dualActLeft_comp {A M : C} (l : A ⊗ M ⟶ M) (f : M ⟶ M) :
    dualActLeft (l ≫ f) = fᘁ ▷ A ≫ dualActLeft l := by
  refine evaluation_hom_ext ?_
  rw [dualActLeft_evaluation, comp_whiskerRight_assoc, dualActLeft_evaluation,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, rightAdjointMate_comp_evaluation]

omit [IsIdempotentComplete C] in
/-- The zigzag of the cup and the cap on an object. -/
theorem cup_cap_zigzag :
    X.cupLeft ▷ X.X ≫ (α_ X.X (X.Xᘁ : C) X.X).hom ≫ X.X ◁ X.capLeft ≫ X.bimodule.actRight =
      X.bimodule.actLeft := by
  have hc := D.isCentralEnd_psi_inv
  let K := X.leftWeight.inv ≫ X.rightWeight.hom
  let H := X.leftWeight.hom ≫ coRight X.bimodule.actRight ≫ X.X ◁ D.psi.inv
  have hcup : X.cupLeft = (ρ_ D.A).inv ≫ D.A ◁ η_ X.X (X.Xᘁ : C) ≫
      (α_ D.A X.X (X.Xᘁ : C)).inv ≫ (X.bimodule.actLeft ≫ K) ▷ (X.Xᘁ : C) := by
    rw [cupLeft_eq_cupLine, cupLine, show X.bimodule.actLeft ≫ K =
      D.psi.inv ▷ X.X ≫ X.bimodule.actLeft ≫ X.rightWeight.hom from by
        simp only [K]
        rw [← Category.assoc, show X.bimodule.actLeft ≫ X.leftWeight.inv =
          D.psi.inv ▷ X.X ≫ X.bimodule.actLeft from
            actLeft_comp_actLeftBy X.bimodule.mul_actLeft hc.mul_right, Category.assoc]]
    generalize X.rightWeight.hom = R
    calc
      _ = 𝟙 _ ⊗≫ (D.psi.inv ▷ 𝟙_ C ≫ D.A ◁ η_ X.X (X.Xᘁ : C)) ⊗≫
          (X.bimodule.actLeft ≫ R) ▷ (X.Xᘁ : C) := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hcap : X.capLeft = (X.Xᘁ : C) ◁ H ≫ (α_ (X.Xᘁ : C) X.X D.A).inv ≫
      ε_ X.X (X.Xᘁ : C) ▷ D.A ≫ (λ_ D.A).hom := by
    rw [capLeft_eq_capLine, capLine]
    simp only [H]
    generalize X.leftWeight.hom = L
    calc
      _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (L ≫ coRight X.bimodule.actRight) ⊗≫
          (ε_ X.X (X.Xᘁ : C) ▷ D.A ≫ 𝟙_ C ◁ D.psi.inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hK : K ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ K := by
    simp only [K, comp_whiskerRight, Category.assoc]
    rw [show X.rightWeight.hom ▷ D.A ≫ X.bimodule.actRight =
        X.bimodule.actRight ≫ X.rightWeight.hom from X.psi_actRight,
      ← Category.assoc, show X.leftWeight.inv ▷ D.A ≫ X.bimodule.actRight =
        X.bimodule.actRight ≫ X.leftWeight.inv from
          actLeftBy_actRight X.bimodule.actLeft_actRight _, Category.assoc]
  have hR : coRight X.bimodule.actRight ≫ X.X ◁ D.psi.inv ≫ X.bimodule.actRight =
      X.rightWeight.inv := by
    rw [← reassoc_of% X.coRight_actRightBy_self hc,
      whiskerRight_actRightBy X.bimodule.actRight_mul hc.mul_left hc.mul_right,
      coRight_act_assoc D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul]
    rfl
  have hH : D.A ◁ H ≫ (α_ D.A X.X D.A).inv ≫ X.bimodule.actLeft ▷ D.A =
      X.bimodule.actLeft ≫ H := by
    have e := coRight_natural (r := actSecondRight X.bimodule.actRight D.A)
      (r' := X.bimodule.actRight) (f := X.bimodule.actLeft) (by
        simp [actSecondRight, X.bimodule.actLeft_actRight])
    rw [coRight_actSecondRight, Category.assoc] at e
    simp only [H, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange, ← reassoc_of% e,
      ← Category.assoc, show D.A ◁ X.leftWeight.hom ≫ X.bimodule.actLeft =
        X.bimodule.actLeft ≫ X.leftWeight.hom from
          whiskerLeft_actLeftBy X.bimodule.mul_actLeft D.psi_mul_left D.psi_mul_right,
      Category.assoc]
  rw [hcup, hcap]
  have := cup_whisker_cap (W := (X.Xᘁ : C)) (X.bimodule.actLeft ≫ K) H
  rw [reassoc_of% this, comp_whiskerRight, Category.assoc, hK, reassoc_of% hH]
  have : H ≫ X.bimodule.actRight = X.leftWeight.hom ≫ X.rightWeight.inv := by
    simp only [H, Category.assoc, hR]
  rw [reassoc_of% this]
  have hc' : X.leftWeight.inv ≫ X.rightWeight.hom = X.rightWeight.hom ≫ X.leftWeight.inv :=
    (X.psi_comm_left _).symm
  simp only [K, hc', Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

omit [IsIdempotentComplete C] in
/-- The zigzag of the cup and the cap on the dual. -/
theorem cap_cup_zigzag :
    (X.Xᘁ : C) ◁ X.cupLeft ≫ (α_ (X.Xᘁ : C) X.X (X.Xᘁ : C)).inv ≫
        X.capLeft ▷ (X.Xᘁ : C) ≫ dualActRight θ X.bimodule.actRight =
      dualActLeft X.bimodule.actLeft := by
  have hc := D.isCentralEnd_psi_inv
  let dR := dualActRight θ X.bimodule.actRight
  let dL := dualActLeft X.bimodule.actLeft
  let RL := X.rightWeight.hom ≫ X.leftWeight.hom
  have hm : RLᘁ = actRightBy dL D.psi.hom ≫ actLeftBy dR D.psi.hom := by
    simp only [RL, comp_rightAdjointMate, dL, dR]
    rw [← rightAdjointMate_actLeftBy, ← rightAdjointMate_actRightBy D.isRibbon]
    rfl
  have hZ : (X.Xᘁ : C) ◁ X.cupLeft ≫ (α_ (X.Xᘁ : C) X.X (X.Xᘁ : C)).inv ≫
      (((X.Xᘁ : C) ◁ X.leftWeight.hom ≫ ε_ X.X (X.Xᘁ : C)) ▷ (X.Xᘁ : C)) ≫
        (λ_ (X.Xᘁ : C)).hom = dL ≫ actLeftBy dR D.psi.hom := by
    calc
      _ = (X.Xᘁ : C) ◁ D.psi.inv ≫ dualActLeft (X.bimodule.actLeft ≫ RL) := by
        rw [cupLeft_eq_cupLine, cupLine]
        unfold dualActLeft
        simp only [RL]
        monoidal
      _ = (X.Xᘁ : C) ◁ D.psi.inv ≫ RLᘁ ▷ D.A ≫ dL := by rw [dualActLeft_comp]
      _ = ((X.Xᘁ : C) ◁ D.psi.inv ≫ dL) ≫ RLᘁ := by
        rw [hm, comp_whiskerRight_assoc,
          actLeftBy_actRight (dualActRight_dualActLeft D.isRibbon X.bimodule.actLeft_actRight),
          ← Category.assoc (actRightBy dL D.psi.hom ▷ D.A),
          whiskerRight_actRightBy (dualActLeft_mul X.bimodule.mul_actLeft) D.psi_mul_left
            D.psi_mul_right]
        simp only [Category.assoc]
        rfl
      _ = dL ≫ (actRightBy dL D.psi.inv ≫ actRightBy dL D.psi.hom) ≫
          actLeftBy dR D.psi.hom := by
        rw [← actRight_comp_actRightBy (dualActLeft_mul X.bimodule.mul_actLeft) hc, hm]
        simp only [Category.assoc]
        rfl
      _ = _ := by
        rw [actRightBy_comp (dualActLeft_mul X.bimodule.mul_actLeft) _ D.psi_mul_left,
          Iso.inv_hom_id, actRightBy_id (dualActLeft_one X.bimodule.one_actLeft),
          Category.id_comp]
  have hcap : X.capLeft = coLeft dR ▷ X.X ≫ (α_ D.A (X.Xᘁ : C) X.X).hom ≫
      D.A ◁ ((X.Xᘁ : C) ◁ X.leftWeight.hom ≫ ε_ X.X (X.Xᘁ : C)) ≫ (ρ_ D.A).hom ≫
        D.psi.inv := by
    rw [capLeft_eq_capLine, capLine_eq]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc]
    simp only [dR, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_naturality_right_assoc]
  have hL : coLeft dR ≫ D.psi.inv ▷ (X.Xᘁ : C) ≫ dR = actLeftBy dR D.psi.inv :=
    coLeft_whiskerRight_act D.comul_mul (dualActRight_mul D.isRibbon X.bimodule.actRight_mul) hc
  have hLR : dR ▷ D.A ≫ dL = (α_ D.A (X.Xᘁ : C) D.A).hom ≫ D.A ◁ dL ≫ dR :=
    dualActRight_dualActLeft D.isRibbon X.bimodule.actLeft_actRight
  rw [hcap]
  calc
    _ = 𝟙 _ ⊗≫ ((X.Xᘁ : C) ◁ X.cupLeft ≫ coLeft dR ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
        D.A ◁ (((X.Xᘁ : C) ◁ X.leftWeight.hom ≫ ε_ X.X (X.Xᘁ : C)) ▷ (X.Xᘁ : C) ≫
          (λ_ (X.Xᘁ : C)).hom) ≫ D.psi.inv ▷ (X.Xᘁ : C) ≫ dR := by monoidal
    _ = 𝟙 _ ⊗≫ coLeft dR ▷ D.A ⊗≫ D.A ◁ ((X.Xᘁ : C) ◁ X.cupLeft ≫
          (α_ (X.Xᘁ : C) X.X (X.Xᘁ : C)).inv ≫
        ((X.Xᘁ : C) ◁ X.leftWeight.hom ≫ ε_ X.X (X.Xᘁ : C)) ▷ (X.Xᘁ : C) ≫
          (λ_ (X.Xᘁ : C)).hom) ≫ D.psi.inv ▷ (X.Xᘁ : C) ≫ dR := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (coLeft dR ≫ D.psi.inv ▷ (X.Xᘁ : C)) ▷ D.A ⊗≫
        D.A ◁ (dL ≫ actLeftBy dR D.psi.hom) ≫ dR := by
      rw [hZ, whisker_exchange_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ (coLeft dR ≫ D.psi.inv ▷ (X.Xᘁ : C)) ▷ D.A ⊗≫
        ((α_ D.A (X.Xᘁ : C) D.A).hom ≫ D.A ◁ dL ≫ dR) ≫ actLeftBy dR D.psi.hom := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc,
        whiskerLeft_actLeftBy (dualActRight_mul D.isRibbon X.bimodule.actRight_mul)
          D.psi_mul_left D.psi_mul_right]
      monoidal
    _ = (coLeft dR ≫ D.psi.inv ▷ (X.Xᘁ : C) ≫ dR) ▷ D.A ≫ dL ≫ actLeftBy dR D.psi.hom := by
      rw [← hLR]; monoidal
    _ = dL ≫ actLeftBy dR D.psi.inv ≫ actLeftBy dR D.psi.hom := by
      rw [hL, ← Category.assoc, actLeftBy_actRight
        (dualActRight_dualActLeft D.isRibbon X.bimodule.actLeft_actRight), Category.assoc]
    _ = _ := by
      rw [actLeftBy_comp (dualActRight_mul D.isRibbon X.bimodule.actRight_mul) _ D.psi_mul_right,
        Iso.inv_hom_id, actLeftBy_id (dualActRight_one D.isRibbon X.bimodule.actRight_one),
        Category.comp_id]

/-- The evaluation of an object and its dual. -/
def dualEvaluation : pairObject X.dualObject X ⟶ D.unitObject :=
  pairLift X.dualObject X X.capLeft X.capLeft_isBalanced X.capLeft_left X.capLeft_right
    X.capLeft_tau

/-- On pairs the evaluation is the cap. -/
@[reassoc]
theorem pairProj_dualEvaluation :
    pairProj X.dualObject X ≫ X.dualEvaluation.1 = X.capLeft :=
  pairProj_lift ..

/-- The coevaluation of an object and its dual: the cup. -/
def dualCoevaluation : D.unitObject ⟶ pairObject X X.dualObject :=
  ⟨X.cupLeft ≫ pairProj X X.dualObject, by
    change D.A ◁ (X.cupLeft ≫ pairProj X X.dualObject) ≫ _ = μ[D.A] ≫ _
    erw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    erw [pairProj_left]
    erw [reassoc_of% X.cupLeft_left]
    rfl, by
    change (X.cupLeft ≫ pairProj X X.dualObject) ▷ D.A ≫ _ = μ[D.A] ≫ _
    erw [comp_whiskerRight, Category.assoc]
    erw [pairProj_right]
    erw [reassoc_of% X.cupLeft_right]
    rfl, fun i => by
    change (X.cupLeft ≫ pairProj X X.dualObject) ▷ D.T ≫ _ = D.unitTau i ≫ _
    erw [comp_whiskerRight, Category.assoc]
    erw [pairProj_tau]
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (X.cupLeft_tau i)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm⟩

section Category

attribute [local instance] monoidalCategory

/-- The pairing of an object with its dual. -/
@[instance_reducible]
def dualPairing : ExactPairing X X.dualObject where
  coevaluation' := X.dualCoevaluation
  evaluation' := X.dualEvaluation
  coevaluation_evaluation' := by
    rw [← cancel_mono (λ_ X.dualObject).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine pairObject_hom_ext X.dualObject D.unitObject ?_
    simp only [comp_fst]
    erw [pairProj_whiskerLeft_assoc]
    simp only [dualCoevaluation]
    erw [MonoidalCategory.whiskerLeft_comp_assoc]
    erw [reassoc_of% pairProj_associator_inv X.dualObject X X.dualObject]
    erw [pairProj_whiskerRight_assoc]
    erw [← comp_whiskerRight_assoc, pairProj_dualEvaluation]
    erw [pairProj_leftUnitor]
    erw [pairProj_rightUnitor]
    exact X.cap_cup_zigzag
  evaluation_coevaluation' := by
    rw [← cancel_mono (ρ_ X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine pairObject_hom_ext D.unitObject X ?_
    simp only [comp_fst]
    erw [pairProj_whiskerRight_assoc]
    simp only [dualCoevaluation]
    erw [comp_whiskerRight_assoc]
    erw [pairProj_associator_assoc]
    erw [pairProj_whiskerLeft_assoc]
    erw [← MonoidalCategory.whiskerLeft_comp_assoc, pairProj_dualEvaluation]
    erw [pairProj_rightUnitor]
    erw [pairProj_leftUnitor]
    exact X.cup_cap_zigzag

/-- `C_A` has right duals. -/
@[instance_reducible]
def rightRigidCategory : RightRigidCategory D.CrossingObject where
  rightDual X := { rightDual := X.dualObject, exact := X.dualPairing }

/-- Through the forgetful functor the evaluation is the cap. -/
theorem map_evaluation :
    letI := X.dualPairing
    pairProj X.dualObject X ≫ (ε_ X X.dualObject).1 = X.capLeft :=
  pairProj_dualEvaluation X

/-- Through the forgetful functor the coevaluation is the cup. -/
theorem map_coevaluation :
    letI := X.dualPairing
    (η_ X X.dualObject).1 = X.cupLeft ≫ pairProj X X.dualObject :=
  rfl

end Category

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
