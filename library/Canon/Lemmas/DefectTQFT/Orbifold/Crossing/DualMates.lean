/-
Mates of contractions and of weights.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendCoaction
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleAverage
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Renormalised
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Transpose

/-!
# Mates of contractions and weights

The mate of a contraction is the contraction of the dual actions, and the mate of an element
acting on one side acts on the other side.

## Main results

* `DefectTQFT.rightMate_contraction`: the general statement.
* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.rightMate_below`, `rightMate_above`,
  `rightMate_bentBelow`, `rightMate_bentAbove`.
* `DefectTQFT.rightAdjointMate_actRightBy`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate of a contraction contracts the dual actions. -/
theorem rightMate_contraction {A P P' Q Q' : C} [FrobeniusObj A] [ExactPairing P P']
    [ExactPairing Q Q'] (r : P ⊗ A ⟶ P) {l : A ⊗ Q ⟶ Q} {r' : Q' ⊗ A ⟶ Q'}
    {l' : A ⊗ P' ⟶ P'} (hr : r' ▷ Q ≫ ε_ Q Q' = (α_ Q' A Q).hom ≫ Q' ◁ l ≫ ε_ Q Q')
    (hl : coLeft l' ▷ P ≫ (α_ A P' P).hom ≫ A ◁ ε_ P P' =
      P' ◁ coRight r ≫ (α_ P' P A).inv ≫ ε_ P P' ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv) :
    rightMate (P ⊗ Q) (Q' ⊗ P') (P ⊗ Q) (Q' ⊗ P') (contraction r l) = contraction r' l' := by
  symm
  refine CenterInduction.eq_rightMate_of_evaluation _ _ _ _ _ _ ?_
  rw [ExactPairing.tensor_evaluation, ← coLeft_contraction r' l', ← coRight_contraction r l]
  calc
    _ = 𝟙 _ ⊗≫ Q' ◁ coLeft l' ▷ P ▷ Q ⊗≫
        (r' ▷ (P' ⊗ (P ⊗ Q)) ≫ Q' ◁ ((α_ P' P Q).inv ≫ ε_ P P' ▷ Q ≫ (λ_ Q).hom)) ⊗≫ ε_ Q Q' := by
      monoidal
    _ = 𝟙 _ ⊗≫ Q' ◁ (coLeft l' ▷ P ≫ (α_ A P' P).hom ≫ A ◁ ε_ P P') ▷ Q ⊗≫
        (r' ▷ Q ≫ ε_ Q Q') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Q' ⊗ P') ◁ (coRight r ▷ Q) ⊗≫
        Q' ◁ (ε_ P P' ▷ (A ⊗ Q) ≫ 𝟙_ C ◁ l) ⊗≫ ε_ Q Q' := by
      rw [hr, hl]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The mate of an element acting from the right acts from the left on the dual. -/
theorem rightAdjointMate_actRightBy (hθ : TensorCat.IsRibbon θ) {A X : C} [MonObj A]
    (r : X ⊗ A ⟶ X) (g : A ⟶ A) :
    (actRightBy r g)ᘁ = actLeftBy (dualActRight θ r) g := by
  refine evaluation_hom_ext ?_
  rw [rightAdjointMate_comp_evaluation, actLeftBy, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [dualActRight_evaluation hθ, associator_naturality_left_assoc]
  generalize he : η[A] ≫ g = e
  have h1 : e ≫ θ.hom.app A = θ.hom.app (𝟙_ C) ≫ e := comp_twist e
  have h2 : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := TensorCat.IsTwist.app_unit hθ.1
  replace h1 : e ≫ θ.hom.app A = e := h1.trans ((congrArg (· ≫ e) h2).trans (Category.id_comp e))
  rw [← comp_whiskerRight_assoc]
  erw [h1]
  erw [braiding_naturality_left_assoc, braiding_tensorUnit_left]
  simp [actRightBy, he]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

namespace SpecialOrbifoldDatum

/-- The twisted duality of the line label. -/
@[instance_reducible]
def linePairing (D : SpecialOrbifoldDatum k θ) : ExactPairing (D.Tᘁ : C) D.T :=
  TensorCat.twistedPairing θ D.T

attribute [local instance] linePairing

variable (D : SpecialOrbifoldDatum k θ)

/-- Its evaluation is the twisted one. -/
theorem linePairing_evaluation :
    ε_ (D.Tᘁ : C) D.T = evaluationTwisted θ D.T := by
  simp [evaluationTwisted, Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation]

/-- Its coevaluation is the twisted one. -/
theorem linePairing_coevaluation :
    η_ (D.Tᘁ : C) D.T = TensorCat.coevaluationTwisted θ D.T :=
  (ModifiedTrace.coevaluation_comp_braiding_comp_twist D.isRibbon D.T).symm

/-- Transposing back along the line is the bend of a crossing back. -/
theorem bendCrossingBar_eq_transposeBack {Z : C} (f : D.T ⊗ Z ⟶ Z ⊗ D.T) :
    D.bendCrossingBar f = transposeBack D.T (D.Tᘁ : C) f := by
  simp only [bendCrossingBar, transposeBack, linePairing_evaluation, linePairing_coevaluation]

/-- Transposing along the line is the bend of a crossing. -/
theorem bendCrossing_eq_transpose {Z : C} (f : Z ⊗ D.T ⟶ D.T ⊗ Z) :
    D.bendCrossing f = transpose D.T (D.Tᘁ : C) f := rfl

namespace CrossingObject

variable {D} (X : D.CrossingObject) (i : Fin 2)

/-- The mate of the contraction below a crossing. -/
theorem rightMate_below :
    rightMate (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))
        X.below =
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ X.bimodule.actRight) :=
  rightMate_contraction _ (dualActLeft_evaluation _) (by
    rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])

/-- The mate of the contraction above a crossing. -/
theorem rightMate_above :
    rightMate (D.T ⊗ X.X) ((X.Xᘁ : C) ⊗ (D.Tᘁ : C)) (D.T ⊗ X.X) ((X.Xᘁ : C) ⊗ (D.Tᘁ : C))
        (X.above i) =
      contraction (dualActLeft X.bimodule.actLeft) (dualActRight θ (D.actAt i)) :=
  rightMate_contraction _ (dualActLeft_evaluation _) (by
    rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])

/-- The mate, with the line reversed, of the contraction below a bent crossing. -/
theorem rightMate_bentBelow :
    rightMate ((D.Tᘁ : C) ⊗ X.X) ((X.Xᘁ : C) ⊗ D.T) ((D.Tᘁ : C) ⊗ X.X) ((X.Xᘁ : C) ⊗ D.T)
        (contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft) =
      contraction (dualActLeft X.bimodule.actLeft) D.bimodule.actLeft :=
  rightMate_contraction _ (dualActLeft_evaluation _) (by
    rw [linePairing_evaluation, ← bendInput_coLeft D.isRibbon D.symmetric,
      reassoc_of% bendInput_evaluationTwisted D.isRibbon]
    simp)

/-- The mate, with the line reversed, of the contraction above a bent crossing. -/
theorem rightMate_bentAbove :
    rightMate (X.X ⊗ (D.Tᘁ : C)) (D.T ⊗ (X.Xᘁ : C)) (X.X ⊗ (D.Tᘁ : C)) (D.T ⊗ (X.Xᘁ : C))
        (contraction X.bimodule.actRight (dualActRight θ (D.actAt i))) =
      contraction (D.actAt i) (dualActRight θ X.bimodule.actRight) :=
  rightMate_contraction _ (by
    rw [linePairing_evaluation, dualActRight_evaluationTwisted D.isRibbon]
    simp) (by
    rw [← bendOutput_coRight D.isRibbon D.symmetric, bendOutput_evaluation])

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT

end
