/-
The evaluation and coevaluation of a dual in `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualObject
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Monoidal

/-!
# Evaluation and coevaluation in `C_A`

The cap and the cup of an object respect the crossings of the pair with the dual, so they are
morphisms of `C_A` between the product with the dual and the unit.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.dualEvaluation`, `dualCoevaluation`.
* `CrossingObject.pairProj_dualEvaluation`: on pairs the evaluation is the cap.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation turns a transpose into the crossing. -/
theorem coevaluation_transpose {Q Q' X S : C} [ExactPairing X S] (f : Q ⊗ X ⟶ X ⊗ Q') :
    η_ X S ▷ Q ≫ (α_ X S Q).hom ≫ X ◁ transpose X S f =
      (λ_ Q).hom ≫ (ρ_ Q).inv ≫ Q ◁ η_ X S ≫ (α_ Q X S).inv ≫ f ▷ S ≫ (α_ X Q' S).hom := by
  unfold transpose
  calc
    _ = 𝟙 _ ⊗≫ (η_ X S ▷ (Q ⊗ 𝟙_ C) ≫ (X ⊗ S) ◁ (Q ◁ η_ X S)) ⊗≫
        (X ⊗ S) ◁ f ▷ S ⊗≫ X ◁ ε_ X S ▷ (Q' ⊗ S) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ η_ X S ⊗≫ (η_ X S ▷ ((Q ⊗ X) ⊗ S) ≫ (X ⊗ S) ◁ f ▷ S) ⊗≫
        X ◁ ε_ X S ▷ (Q' ⊗ S) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ η_ X S ⊗≫ f ▷ S ⊗≫
        (η_ X S ▷ X ≫ (α_ X S X).hom ≫ X ◁ ε_ X S) ▷ (Q' ⊗ S) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject) (i : Fin 2)

/-- An element on the right above the coaction is one on the algebra. -/
theorem coRight_actRightBy_self {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    coRight X.bimodule.actRight ≫ actRightBy X.bimodule.actRight f ▷ D.A =
      coRight X.bimodule.actRight ≫ X.X ◁ f := by
  have e : coRight X.bimodule.actRight ≫ contraction X.bimodule.actRight μ[D.A] =
      coRight X.bimodule.actRight := by
    rw [← act_coRight X.bimodule.actRight_mul, coRight_act_assoc D.comul_mul
      X.bimodule.actRight_one X.bimodule.actRight_mul]
  rw [← e, Category.assoc, Category.assoc,
    contraction_actRightBy X.bimodule.actRight_mul (MonObj.mul_assoc D.A) hf, actLeftBy_mul hf]

/-- The cap without weights. -/
def capLine : (X.Xᘁ : C) ⊗ X.X ⟶ D.A :=
  (X.Xᘁ : C) ◁ coRight X.bimodule.actRight ≫ (α_ (X.Xᘁ : C) X.X D.A).inv ≫
    ε_ X.X (X.Xᘁ : C) ▷ D.A ≫ (λ_ D.A).hom

/-- The cup without weights. -/
def cupLine : D.A ⟶ X.X ⊗ (X.Xᘁ : C) :=
  (ρ_ D.A).inv ≫ D.A ◁ η_ X.X (X.Xᘁ : C) ≫ (α_ D.A X.X (X.Xᘁ : C)).inv ≫
    X.bimodule.actLeft ▷ (X.Xᘁ : C)

/-- The cap through the coaction of the dual. -/
theorem capLine_eq :
    X.capLine = coLeft (dualActRight θ X.bimodule.actRight) ▷ X.X ≫
      (α_ D.A (X.Xᘁ : C) X.X).hom ≫ D.A ◁ ε_ X.X (X.Xᘁ : C) ≫ (ρ_ D.A).hom := by
  rw [capLine, ← bendOutput_coRight D.isRibbon D.symmetric,
    reassoc_of% bendOutput_evaluation]
  simp

/-- The cap with its weights. -/
theorem capLeft_eq_capLine :
    X.capLeft = (X.Xᘁ : C) ◁ X.leftWeight.hom ≫ X.capLine ≫ D.psi.inv := by
  unfold capLeft capLine coRight
  generalize η[D.A] ≫ Δ[D.A] = c
  change _ = (X.Xᘁ : C) ◁ actLeftBy X.bimodule.actLeft D.psi.hom ≫ _
  generalize actLeftBy X.bimodule.actLeft D.psi.hom = p
  symm
  calc
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (p ▷ 𝟙_ C ≫ X.X ◁ c) ⊗≫
        (X.Xᘁ : C) ◁ X.bimodule.actRight ▷ D.A ⊗≫ ε_ X.X (X.Xᘁ : C) ▷ D.A ⊗≫ D.psi.inv := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The cup with its weights. -/
theorem cupLeft_eq_cupLine :
    X.cupLeft = D.psi.inv ≫ X.cupLine ≫ X.rightWeight.hom ▷ (X.Xᘁ : C) := by
  unfold cupLeft cupLine
  change _ = D.psi.inv ≫ _ ≫ actRightBy X.bimodule.actRight D.psi.hom ▷ (X.Xᘁ : C)
  monoidal

/-- The weightless cap is balanced. -/
theorem capLine_isBalanced :
    IsBalancedPairing (dualActLeft X.bimodule.actLeft) X.bimodule.actLeft X.capLine := by
  have h : X.bimodule.actLeft ≫ coRight X.bimodule.actRight =
      D.A ◁ coRight X.bimodule.actRight ≫ (α_ D.A X.X D.A).inv ≫
        X.bimodule.actLeft ▷ D.A := by
    have e := coRight_natural (r := actSecondRight X.bimodule.actRight D.A)
      (r' := X.bimodule.actRight) (f := X.bimodule.actLeft) (by
        simp [actSecondRight, X.bimodule.actLeft_actRight])
    rw [coRight_actSecondRight, Category.assoc] at e
    exact e
  unfold IsBalancedPairing capLine
  rw [← whisker_exchange_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((X.Xᘁ : C) ⊗ D.A) ◁ coRight X.bimodule.actRight ⊗≫
        (dualActLeft X.bimodule.actLeft ▷ X.X ≫ ε_ X.X (X.Xᘁ : C)) ▷ D.A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (D.A ◁ coRight X.bimodule.actRight ≫ (α_ D.A X.X D.A).inv ≫
        X.bimodule.actLeft ▷ D.A) ⊗≫ ε_ X.X (X.Xᘁ : C) ▷ D.A ⊗≫ 𝟙 _ := by
      rw [dualActLeft_evaluation]; monoidal
    _ = _ := by rw [← h]; monoidal

/-- The cap is balanced. -/
theorem capLeft_isBalanced :
    IsBalancedPairing (dualActLeft X.bimodule.actLeft) X.bimodule.actLeft X.capLeft := by
  have hb := X.capLine_isBalanced
  have hl : D.A ◁ X.leftWeight.hom ≫ X.bimodule.actLeft =
      X.bimodule.actLeft ≫ X.leftWeight.hom :=
    whiskerLeft_actLeftBy X.bimodule.mul_actLeft D.psi_mul_left D.psi_mul_right
  unfold IsBalancedPairing at hb ⊢
  rw [capLeft_eq_capLine, ← whisker_exchange_assoc, reassoc_of% hb,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hl,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- The cap is a map of left modules. -/
theorem capLeft_left :
    D.A ◁ X.capLeft ≫ μ[D.A] =
      actFirstLeft (dualActRight θ X.bimodule.actRight) X.X ≫ X.capLeft := by
  have h := act_coLeft (dualActRight_mul D.isRibbon X.bimodule.actRight_mul)
  rw [← coLeft_contraction μ[D.A] (dualActRight θ X.bimodule.actRight)] at h
  have e : D.A ◁ X.capLine ≫ μ[D.A] =
      actFirstLeft (dualActRight θ X.bimodule.actRight) X.X ≫ X.capLine := by
    rw [capLine_eq, actFirstLeft, Category.assoc, ← comp_whiskerRight_assoc, h]
    calc
      _ = 𝟙 _ ⊗≫ D.A ◁ coLeft (dualActRight θ X.bimodule.actRight) ▷ X.X ⊗≫
          ((D.A ⊗ D.A) ◁ ε_ X.X (X.Xᘁ : C) ≫ μ[D.A] ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [capLeft_eq_capLine, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, ← psi_inv_mul_left, reassoc_of% e,
    ← Category.assoc, actFirstLeft_natural_snd, Category.assoc]

/-- The cap is a map of right modules. -/
theorem capLeft_right :
    X.capLeft ▷ D.A ≫ μ[D.A] =
      actSecondRight X.bimodule.actRight (X.Xᘁ : C) ≫ X.capLeft := by
  have h := act_coRight (A := D.A) X.bimodule.actRight_mul
  rw [← coRight_contraction X.bimodule.actRight μ[D.A]] at h
  have e : X.capLine ▷ D.A ≫ μ[D.A] =
      actSecondRight X.bimodule.actRight (X.Xᘁ : C) ≫ X.capLine := by
    rw [capLine, actSecondRight, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
    calc
      _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ coRight X.bimodule.actRight ▷ D.A ⊗≫
          (ε_ X.X (X.Xᘁ : C) ▷ (D.A ⊗ D.A) ≫ 𝟙_ C ◁ μ[D.A]) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hl : X.leftWeight.hom ▷ D.A ≫ X.bimodule.actRight =
      X.bimodule.actRight ≫ X.leftWeight.hom :=
    actLeftBy_actRight X.bimodule.actLeft_actRight _
  rw [capLeft_eq_capLine, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    ← psi_inv_mul_right, reassoc_of% e, ← Category.assoc, actSecondRight_natural_snd hl,
    Category.assoc]

/-- A crossing back carries the coaction to that of the sheet. -/
theorem tauBar_coRight :
    D.T ◁ coRight X.bimodule.actRight ≫ (α_ D.T X.X D.A).inv ≫ X.tauBar i ▷ D.A =
      X.tauBar i ≫ X.X ◁ coRight (D.actAt i) ≫ (α_ X.X D.T D.A).inv := by
  have e := coRight_natural (X.tauBar_right i).symm
  rw [coRight_actSecondRight, coRight_actSecondRight, Category.assoc] at e
  exact e.symm

/-- The cap respects the crossings. -/
theorem capLeft_tau :
    X.capLeft ▷ D.T ≫ D.unitTau i = pairTau X.dualObject X i ≫ D.T ◁ X.capLeft := by
  have hc := D.isCentralEnd_psi_inv
  have e1 : X.capLine ▷ D.T ≫ D.bimodule.actLeft =
      (α_ (X.Xᘁ : C) X.X D.T).hom ≫ (X.Xᘁ : C) ◁ X.below ≫ (α_ (X.Xᘁ : C) X.X D.T).inv ≫
        ε_ X.X (X.Xᘁ : C) ▷ D.T ≫ (λ_ D.T).hom := by
    rw [below, ← coRight_contraction, capLine]
    calc
      _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ coRight X.bimodule.actRight ▷ D.T ⊗≫
          (ε_ X.X (X.Xᘁ : C) ▷ (D.A ⊗ D.T) ≫ 𝟙_ C ◁ D.bimodule.actLeft) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have e2 : (D.psi.inv ≫ D.psi.inv) ▷ D.T ≫ D.bimodule.actLeft =
      D.bimodule.actLeft ≫ D.weightLeftInv := by
    rw [weightLeftInv_eq, actLeft_comp_actLeftBy D.bimodule.mul_actLeft (hc.comp hc).mul_right]
  have e3 : X.below ≫ X.leftWeight.hom ▷ D.T = X.leftWeight.hom ▷ D.T ≫ X.below :=
    (whiskerRight_comp_contraction D (actLeftBy_actRight X.bimodule.actLeft_actRight _)).symm
  have e4 : actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ X.X ≫
      ε_ X.X (X.Xᘁ : C) = (X.Xᘁ : C) ◁ X.leftWeight.hom ≫ ε_ X.X (X.Xᘁ : C) := by
    rw [← rightAdjointMate_actLeftBy, rightAdjointMate_comp_evaluation]
    rfl
  have e5 : X.tau i ≫ D.T ◁ (X.leftWeight.hom ≫ X.leftWeight.hom) =
      X.tau i ≫ D.weightAt i ▷ X.X := by
    rw [weightAt_eq, X.tau_actAtBy i (D.isCentralEnd_psi.comp D.isCentralEnd_psi),
      ← actLeftBy_comp X.bimodule.mul_actLeft _ D.psi_mul_right]
    rfl
  have e6 : ∀ g : D.T ⊗ X.X ⟶ D.T ⊗ X.X,
      (X.Xᘁ : C) ◁ g ≫ (α_ (X.Xᘁ : C) D.T X.X).inv ≫ X.dualTau i ▷ X.X ≫
          (α_ D.T (X.Xᘁ : C) X.X).hom ≫ D.T ◁ X.capLine =
        (X.Xᘁ : C) ◁ (g ≫ X.tauBar i ≫ X.X ◁ coRight (D.actAt i)) ≫
          (α_ (X.Xᘁ : C) X.X (D.T ⊗ D.A)).inv ≫
            ε_ X.X (X.Xᘁ : C) ▷ (D.T ⊗ D.A) ≫ (λ_ _).hom := fun g => by
    unfold capLine
    calc
      _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ g ⊗≫ (X.dualTau i ▷ X.X ≫
          (D.T ⊗ (X.Xᘁ : C)) ◁ coRight X.bimodule.actRight) ⊗≫
            D.T ◁ ε_ X.X (X.Xᘁ : C) ▷ D.A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ g ⊗≫
          (X.Xᘁ : C) ◁ (D.T ◁ coRight X.bimodule.actRight) ⊗≫
          (X.dualTau i ▷ X.X ≫ (α_ D.T (X.Xᘁ : C) X.X).hom ≫
            D.T ◁ ε_ X.X (X.Xᘁ : C)) ▷ D.A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (g ≫ D.T ◁ coRight X.bimodule.actRight ≫
          (α_ D.T X.X D.A).inv ≫ X.tauBar i ▷ D.A) ⊗≫
            ε_ X.X (X.Xᘁ : C) ▷ (D.T ⊗ D.A) ⊗≫ 𝟙 _ := by
        rw [dualTau, transpose_evaluation]; monoidal
      _ = _ := by rw [tauBar_coRight]; monoidal
  change (_ : ((X.Xᘁ : C) ⊗ X.X) ⊗ D.T ⟶ D.T ⊗ D.A) =
    ((actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ X.X) ▷ D.T ≫
      (α_ (X.Xᘁ : C) X.X D.T).hom ≫ (X.Xᘁ : C) ◁ X.tau i ≫ (α_ (X.Xᘁ : C) D.T X.X).inv ≫
        X.dualTau i ▷ X.X ≫ (α_ D.T (X.Xᘁ : C) X.X).hom ≫
          D.T ◁ actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ X.X) ≫ D.T ◁ X.capLeft
  symm
  calc
    _ = 𝟙 _ ⊗≫ (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ (X.X ⊗ D.T)) ⊗≫
        (X.Xᘁ : C) ◁ X.tau i ⊗≫ X.dualTau i ▷ X.X ⊗≫
          D.T ◁ (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ X.X ≫ X.capLeft) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ (X.X ⊗ D.T)) ⊗≫
        (X.Xᘁ : C) ◁ X.tau i ⊗≫ (X.dualTau i ▷ X.X ≫
          (D.T ⊗ (X.Xᘁ : C)) ◁ (X.leftWeight.hom ≫ X.leftWeight.hom)) ⊗≫
            D.T ◁ X.capLine ≫ D.T ◁ D.psi.inv := by
      rw [actRightBy_whiskerRight_comp X.capLeft_isBalanced, capLeft_eq_capLine]
      change 𝟙 _ ⊗≫ _ ⊗≫ _ ⊗≫ _ ⊗≫
        D.T ◁ ((X.Xᘁ : C) ◁ X.leftWeight.hom ≫ _ ≫ _ ≫ _) = _
      monoidal
    _ = 𝟙 _ ⊗≫ (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ (X.X ⊗ D.T)) ⊗≫
        ((X.Xᘁ : C) ◁ (X.tau i ≫ D.T ◁ (X.leftWeight.hom ≫ X.leftWeight.hom)) ≫
          (α_ (X.Xᘁ : C) D.T X.X).inv ≫ X.dualTau i ▷ X.X ≫
            (α_ D.T (X.Xᘁ : C) X.X).hom ≫ D.T ◁ X.capLine) ≫ D.T ◁ D.psi.inv := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ (X.X ⊗ D.T)) ⊗≫
        ((X.Xᘁ : C) ◁ (X.tau i ≫ D.weightAt i ▷ X.X ≫ X.tauBar i ≫
            X.X ◁ coRight (D.actAt i)) ≫ (α_ (X.Xᘁ : C) X.X (D.T ⊗ D.A)).inv ≫
          ε_ X.X (X.Xᘁ : C) ▷ (D.T ⊗ D.A) ≫ (λ_ _).hom) ≫ D.T ◁ D.psi.inv := by
      rw [e5, MonoidalCategory.whiskerLeft_comp_assoc, e6]
      simp
    _ = 𝟙 _ ⊗≫ (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ (X.X ⊗ D.T) ≫
          (X.Xᘁ : C) ◁ X.below) ⊗≫
        (((X.Xᘁ : C) ⊗ X.X) ◁ (D.weightLeftInv ≫ coRight (D.actAt i)) ≫
          ε_ X.X (X.Xᘁ : C) ▷ (D.T ⊗ D.A)) ⊗≫ D.T ◁ D.psi.inv := by
      rw [reassoc_of% X.tau_tauBar i]; monoidal
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ X.below ⊗≫
        (actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom ▷ X.X ≫
          ε_ X.X (X.Xᘁ : C)) ▷ D.T ⊗≫
          (D.weightLeftInv ≫ coRight (D.actAt i) ≫ D.T ◁ D.psi.inv) := by
      rw [whisker_exchange, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X.Xᘁ : C) ◁ (X.below ≫ X.leftWeight.hom ▷ D.T) ⊗≫
        ε_ X.X (X.Xᘁ : C) ▷ D.T ⊗≫
          (D.weightLeftInv ≫ coRight (D.actAt i) ≫ D.T ◁ D.psi.inv) := by
      rw [e4]; monoidal
    _ = 𝟙 _ ⊗≫ ((X.Xᘁ : C) ◁ X.leftWeight.hom) ▷ D.T ⊗≫
        (X.capLine ▷ D.T ≫ D.bimodule.actLeft) ≫
          (D.weightLeftInv ≫ coRight (D.actAt i) ≫ D.T ◁ D.psi.inv) := by
      rw [e3, e1]; monoidal
    _ = _ := by
      rw [capLeft_eq_capLine, unitTau_eq_psi]
      simp only [Category.assoc]
      rw [← reassoc_of% e2]
      monoidal

/-- The cup is a map of left modules. -/
theorem cupLeft_left :
    D.A ◁ X.cupLeft ≫ actFirstLeft X.bimodule.actLeft (X.Xᘁ : C) = μ[D.A] ≫ X.cupLeft := by
  have e : D.A ◁ X.cupLine ≫ actFirstLeft X.bimodule.actLeft (X.Xᘁ : C) =
      μ[D.A] ≫ X.cupLine := by
    unfold cupLine actFirstLeft
    calc
      _ = 𝟙 _ ⊗≫ D.A ◁ (D.A ◁ η_ X.X (X.Xᘁ : C)) ⊗≫
          ((α_ D.A D.A X.X).hom ≫ D.A ◁ X.bimodule.actLeft ≫ X.bimodule.actLeft) ▷
            (X.Xᘁ : C) := by monoidal
      _ = 𝟙 _ ⊗≫ ((D.A ⊗ D.A) ◁ η_ X.X (X.Xᘁ : C) ≫ μ[D.A] ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
          X.bimodule.actLeft ▷ (X.Xᘁ : C) := by
        rw [← X.bimodule.mul_actLeft]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hr : D.A ◁ X.rightWeight.hom ≫ X.bimodule.actLeft =
      X.bimodule.actLeft ≫ X.rightWeight.hom :=
    actRightBy_actLeft X.bimodule.actLeft_actRight _
  rw [cupLeft_eq_cupLine, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, actFirstLeft_natural_fst hr, reassoc_of% e,
    reassoc_of% psi_inv_mul_left (D := D)]

/-- The cup is a map of right modules. -/
theorem cupLeft_right :
    X.cupLeft ▷ D.A ≫ actSecondRight (dualActLeft X.bimodule.actLeft) X.X =
      μ[D.A] ≫ X.cupLeft := by
  have e : X.cupLine ▷ D.A ≫ actSecondRight (dualActLeft X.bimodule.actLeft) X.X =
      μ[D.A] ≫ X.cupLine := by
    unfold cupLine actSecondRight
    calc
      _ = 𝟙 _ ⊗≫ D.A ◁ η_ X.X (X.Xᘁ : C) ▷ D.A ⊗≫
          (X.bimodule.actLeft ▷ ((X.Xᘁ : C) ⊗ D.A) ≫
            X.X ◁ dualActLeft X.bimodule.actLeft) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ D.A ◁ (η_ X.X (X.Xᘁ : C) ▷ D.A ≫ (α_ X.X (X.Xᘁ : C) D.A).hom ≫
            X.X ◁ dualActLeft X.bimodule.actLeft) ⊗≫
          X.bimodule.actLeft ▷ (X.Xᘁ : C) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (D.A ⊗ D.A) ◁ η_ X.X (X.Xᘁ : C) ⊗≫
          ((α_ D.A D.A X.X).hom ≫ D.A ◁ X.bimodule.actLeft ≫ X.bimodule.actLeft) ▷
            (X.Xᘁ : C) := by
        rw [coevaluation_dualActLeft]; monoidal
      _ = 𝟙 _ ⊗≫ ((D.A ⊗ D.A) ◁ η_ X.X (X.Xᘁ : C) ≫ μ[D.A] ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
          X.bimodule.actLeft ▷ (X.Xᘁ : C) := by
        rw [← X.bimodule.mul_actLeft]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [cupLeft_eq_cupLine, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    actSecondRight_natural_fst, reassoc_of% e, reassoc_of% psi_inv_mul_right (D := D)]

/-- The cup respects the crossings. -/
theorem cupLeft_tau :
    X.cupLeft ▷ D.T ≫ pairTau X X.dualObject i = D.unitTau i ≫ D.T ◁ X.cupLeft := by
  have hc := D.isCentralEnd_psi_inv
  have e1 : X.rightWeight.hom ▷ D.T ≫ X.rightWeight.hom ▷ D.T ≫ X.tau i =
      X.X ◁ D.weightLeft ≫ X.tau i := X.psi_psi_tau i
  have e2 : D.A ◁ X.tauBar i ≫ (α_ D.A X.X D.T).inv ≫ X.bimodule.actLeft ▷ D.T =
      (α_ D.A D.T X.X).inv ≫ D.bimodule.actLeft ▷ X.X ≫ X.tauBar i := by
    have e := X.tauBar_left i
    simp only [actFirstLeft, Category.assoc] at e
    exact e.symm
  have e3 : X.above i ≫ D.weightAtInv i ▷ X.X =
      X.above i ≫ D.T ◁ actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) := by
    rw [weightAtInv_eq]
    exact contraction_actRightBy (D.actAt_mul i) X.bimodule.mul_actLeft (hc.comp hc)
  have e4 : X.bimodule.actLeft ≫ actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) =
      (D.psi.inv ≫ D.psi.inv) ▷ X.X ≫ X.bimodule.actLeft :=
    actLeft_comp_actLeftBy X.bimodule.mul_actLeft (hc.comp hc).mul_right
  rw [cupLeft_eq_cupLine, unitTau_eq_psi, cupLine]
  change _ ≫ (X.rightWeight.hom ▷ (X.Xᘁ : C)) ▷ D.T ≫ (α_ X.X (X.Xᘁ : C) D.T).hom ≫
    X.X ◁ X.dualTau i ≫ (α_ X.X D.T (X.Xᘁ : C)).inv ≫ X.tau i ▷ (X.Xᘁ : C) ≫
      (α_ D.T X.X (X.Xᘁ : C)).hom ≫ D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) = _
  calc
    _ = 𝟙 _ ⊗≫ D.psi.inv ▷ D.T ⊗≫ (D.A ◁ η_ X.X (X.Xᘁ : C) ▷ D.T) ⊗≫
        ((X.bimodule.actLeft ≫ X.rightWeight.hom ≫ X.rightWeight.hom) ▷ ((X.Xᘁ : C) ⊗ D.T) ≫
          X.X ◁ X.dualTau i) ⊗≫
        X.tau i ▷ (X.Xᘁ : C) ⊗≫ D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ D.psi.inv ▷ D.T ⊗≫
        D.A ◁ (η_ X.X (X.Xᘁ : C) ▷ D.T ≫ (α_ X.X (X.Xᘁ : C) D.T).hom ≫
          X.X ◁ X.dualTau i) ⊗≫
        X.bimodule.actLeft ▷ (D.T ⊗ (X.Xᘁ : C)) ⊗≫
        (X.rightWeight.hom ▷ D.T ≫ X.rightWeight.hom ▷ D.T ≫ X.tau i) ▷ (X.Xᘁ : C) ⊗≫
          D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D.psi.inv ▷ D.T ⊗≫ (D.A ⊗ D.T) ◁ η_ X.X (X.Xᘁ : C) ⊗≫
        (D.A ◁ X.tauBar i ≫ (α_ D.A X.X D.T).inv ≫ X.bimodule.actLeft ▷ D.T) ▷
          (X.Xᘁ : C) ⊗≫
        (X.X ◁ D.weightLeft ≫ X.tau i) ▷ (X.Xᘁ : C) ⊗≫
          D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) := by
      rw [e1, dualTau, coevaluation_transpose]; monoidal
    _ = 𝟙 _ ⊗≫ D.psi.inv ▷ D.T ⊗≫
        ((D.A ⊗ D.T) ◁ η_ X.X (X.Xᘁ : C) ≫ D.bimodule.actLeft ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
        (X.tauBar i ≫ X.X ◁ D.weightLeft ≫ X.tau i) ▷ (X.Xᘁ : C) ⊗≫
          D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) := by
      rw [e2]; monoidal
    _ = 𝟙 _ ⊗≫ (D.psi.inv ▷ D.T ≫ D.bimodule.actLeft) ⊗≫ D.T ◁ η_ X.X (X.Xᘁ : C) ⊗≫
        (X.above i ≫ D.T ◁ actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)) ▷
          (X.Xᘁ : C) ⊗≫
          D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) := by
      rw [whisker_exchange, X.tauBar_tau i, ← e3]; monoidal
    _ = 𝟙 _ ⊗≫ (D.psi.inv ▷ D.T ≫ D.bimodule.actLeft) ⊗≫
        (D.T ◁ η_ X.X (X.Xᘁ : C) ≫ coRight (D.actAt i) ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
        D.T ◁ (X.bimodule.actLeft ≫
          actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)) ▷ (X.Xᘁ : C) ⊗≫
          D.T ◁ X.rightWeight.hom ▷ (X.Xᘁ : C) := by
      rw [above, ← coRight_contraction]; monoidal
    _ = 𝟙 _ ⊗≫ (D.psi.inv ▷ D.T ≫ D.bimodule.actLeft ≫ coRight (D.actAt i)) ⊗≫
        D.T ◁ (D.A ◁ η_ X.X (X.Xᘁ : C) ≫
          (D.psi.inv ≫ D.psi.inv) ▷ (X.X ⊗ (X.Xᘁ : C))) ⊗≫
        D.T ◁ (X.bimodule.actLeft ≫ X.rightWeight.hom) ▷ (X.Xᘁ : C) := by
      rw [e4, whisker_exchange]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
