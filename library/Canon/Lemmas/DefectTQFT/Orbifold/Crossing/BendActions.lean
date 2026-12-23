/-
How bending turns balance and linearity into each other.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.CanonicalStructure
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Balanced
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Bend

/-!
# Bends and actions

A bent crossing is right linear when the crossing is balanced below and balanced when the
crossing is left linear.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.bendCrossing_right`, `bendCrossing_isBalanced`.
* `DefectTQFT.SpecialOrbifoldDatum.bendCrossingBar_left`.
* `DefectTQFT.SpecialOrbifoldDatum.bendCrossing_whiskerRight`, `bendCrossing_whiskerLeft` and
  their analogues for `bendCrossingBar`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [RightRigidCategory C] {A T : C}

/-- The cup turns the dual action into the action. -/
theorem coevaluation_dualActLeft (l : A ⊗ T ⟶ T) :
    η_ T (Tᘁ : C) ▷ A ≫ (α_ T (Tᘁ : C) A).hom ≫ T ◁ dualActLeft l =
      (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η_ T (Tᘁ : C) ≫ (α_ A T (Tᘁ : C)).inv ≫ l ▷ (Tᘁ : C) := by
  unfold dualActLeft
  calc
    _ = 𝟙 (𝟙_ C ⊗ A) ⊗≫
        (η_ T (Tᘁ : C) ▷ (A ⊗ 𝟙_ C) ≫ (T ⊗ (Tᘁ : C)) ◁ (A ◁ η_ T (Tᘁ : C))) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ l ▷ (Tᘁ : C) ⊗≫ T ◁ ε_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (𝟙_ C ⊗ A) ⊗≫ A ◁ η_ T (Tᘁ : C) ⊗≫
        (η_ T (Tᘁ : C) ▷ ((A ⊗ T) ⊗ (Tᘁ : C)) ≫ (T ⊗ (Tᘁ : C)) ◁ l ▷ (Tᘁ : C)) ⊗≫
        T ◁ ε_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 (𝟙_ C ⊗ A) ⊗≫ A ◁ η_ T (Tᘁ : C) ⊗≫ l ▷ (Tᘁ : C) ⊗≫
        (η_ T (Tᘁ : C) ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C)) ▷ (Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The twisted cup turns the dual action into the action. -/
theorem coevaluationTwisted_dualActRight (hθ : TensorCat.IsRibbon θ) (r : T ⊗ A ⟶ T) :
    A ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ A (Tᘁ : C) T).inv ≫ dualActRight θ r ▷ T =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ TensorCat.coevaluationTwisted θ T ▷ A ≫
        (α_ (Tᘁ : C) T A).hom ≫ (Tᘁ : C) ◁ r := by
  unfold dualActRight
  calc
    _ = 𝟙 (A ⊗ 𝟙_ C) ⊗≫ (𝟙_ C ◁ (A ◁ TensorCat.coevaluationTwisted θ T) ≫
          TensorCat.coevaluationTwisted θ T ▷ (A ⊗ ((Tᘁ : C) ⊗ T))) ⊗≫
        (Tᘁ : C) ◁ r ▷ ((Tᘁ : C) ⊗ T) ⊗≫
          (Tᘁ : C) ◁ evaluationTwisted θ T ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 (A ⊗ 𝟙_ C) ⊗≫ TensorCat.coevaluationTwisted θ T ▷ A ⊗≫
        (Tᘁ : C) ◁ ((T ⊗ A) ◁ TensorCat.coevaluationTwisted θ T ≫ r ▷ ((Tᘁ : C) ⊗ T)) ⊗≫
          (Tᘁ : C) ◁ evaluationTwisted θ T ▷ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 (A ⊗ 𝟙_ C) ⊗≫ TensorCat.coevaluationTwisted θ T ▷ A ⊗≫ (Tᘁ : C) ◁ r ⊗≫
        (Tᘁ : C) ◁ (T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T (Tᘁ : C) T).inv ≫
          evaluationTwisted θ T ▷ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ) {X : C}

/-- A map of the object below a bent crossing. -/
theorem bendCrossing_whiskerRight (f : X ⟶ X) (a : X ⊗ D.T ⟶ D.T ⊗ X) :
    D.bendCrossing (f ▷ D.T ≫ a) = (D.Tᘁ : C) ◁ f ≫ D.bendCrossing a := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (X ◁ η_ D.T (D.Tᘁ : C) ≫ f ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map of the object above a bent crossing. -/
theorem bendCrossing_whiskerLeft (g : X ⟶ X) (a : X ⊗ D.T ⟶ D.T ⊗ X) :
    D.bendCrossing (a ≫ D.T ◁ g) = D.bendCrossing a ≫ g ▷ (D.Tᘁ : C) := by
  unfold bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ⊗≫ (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
        (((D.Tᘁ : C) ⊗ D.T) ◁ g ▷ (D.Tᘁ : C) ≫ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C))) ⊗≫
          𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map of the object below a bent crossing back. -/
theorem bendCrossingBar_whiskerLeft (f : X ⟶ X) (a : D.T ⊗ X ⟶ X ⊗ D.T) :
    D.bendCrossingBar (D.T ◁ f ≫ a) = f ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar a := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ≫
          ((D.Tᘁ : C) ⊗ D.T) ◁ f ▷ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫ ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A map of the object above a bent crossing back. -/
theorem bendCrossingBar_whiskerRight (g : X ⟶ X) (a : D.T ⊗ X ⟶ X ⊗ D.T) :
    D.bendCrossingBar (a ≫ g ▷ D.T) = D.bendCrossingBar a ≫ (D.Tᘁ : C) ◁ g := by
  unfold bendCrossingBar
  calc
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
          (D.Tᘁ : C) ◁ (g ▷ (D.T ⊗ (D.Tᘁ : C)) ≫ X ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable {rX : X ⊗ A ⟶ X} {lX : A ⊗ X ⟶ X} {lT : A ⊗ D.T ⟶ D.T} {rT : D.T ⊗ A ⟶ D.T}

/-- A bent crossing is right linear when the crossing is balanced below. -/
theorem bendCrossing_right {a : X ⊗ D.T ⟶ D.T ⊗ X} (ha : IsBalancedPairing rX lT a) :
    D.bendCrossing a ▷ A ≫ actSecondRight (dualActLeft lT) X =
      actSecondRight rX (D.Tᘁ : C) ≫ D.bendCrossing a := by
  unfold IsBalancedPairing at ha
  unfold bendCrossing actSecondRight
  calc
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ▷ A ⊗≫
        (D.Tᘁ : C) ◁ a ▷ ((D.Tᘁ : C) ⊗ A) ⊗≫
        (ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ ((D.Tᘁ : C) ⊗ A)) ≫ 𝟙_ C ◁ (X ◁ dualActLeft lT)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ▷ A ⊗≫
        (D.Tᘁ : C) ◁ (a ▷ ((D.Tᘁ : C) ⊗ A) ≫ (D.T ⊗ X) ◁ dualActLeft lT) ⊗≫
        ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ X) ◁ (η_ D.T (D.Tᘁ : C) ▷ A ≫ (α_ D.T (D.Tᘁ : C) A).hom ≫
          D.T ◁ dualActLeft lT) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ (X ⊗ A)) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ ((α_ X A D.T).hom ≫ X ◁ lT ≫ a) ▷ (D.Tᘁ : C) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_dualActLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ ((X ⊗ A) ◁ η_ D.T (D.Tᘁ : C) ≫ rX ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← ha]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A bent crossing is balanced below when the crossing is left linear. -/
theorem bendCrossing_isBalanced {a : X ⊗ D.T ⟶ D.T ⊗ X}
    (ha : actFirstLeft lX D.T ≫ a = A ◁ a ≫ actFirstLeft lT X) :
    IsBalancedPairing (dualActLeft lT) lX (D.bendCrossing a) := by
  simp only [actFirstLeft, Category.assoc] at ha
  unfold IsBalancedPairing bendCrossing
  calc
    _ = 𝟙 _ ⊗≫ (dualActLeft lT ▷ (X ⊗ 𝟙_ C) ≫ (D.Tᘁ : C) ◁ (X ◁ η_ D.T (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ A ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        (dualActLeft lT ▷ ((X ⊗ D.T) ⊗ (D.Tᘁ : C)) ≫ (D.Tᘁ : C) ◁ (a ▷ (D.Tᘁ : C))) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ A ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        ((D.Tᘁ : C) ⊗ A) ◁ (a ▷ (D.Tᘁ : C)) ⊗≫
          (dualActLeft lT ▷ D.T ≫ ε_ D.T (D.Tᘁ : C)) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.Tᘁ : C) ⊗ A ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ (A ◁ a ≫ (α_ A D.T X).inv ≫ lT ▷ X) ▷ (D.Tᘁ : C) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [dualActLeft_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ ((A ⊗ X) ◁ η_ D.T (D.Tᘁ : C) ≫ lX ▷ (D.T ⊗ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← ha]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A bent crossing back is left linear when the crossing back is balanced below. -/
theorem bendCrossingBar_left (hθ : TensorCat.IsRibbon θ) {a : D.T ⊗ X ⟶ X ⊗ D.T}
    (ha : IsBalancedPairing rT lX a) :
    A ◁ D.bendCrossingBar a ≫ actFirstLeft (dualActRight θ rT) X =
      actFirstLeft lX (D.Tᘁ : C) ≫ D.bendCrossingBar a := by
  unfold IsBalancedPairing at ha
  unfold bendCrossingBar actFirstLeft
  calc
    _ = 𝟙 _ ⊗≫ A ◁ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        (A ⊗ (D.Tᘁ : C)) ◁ a ▷ (D.Tᘁ : C) ⊗≫
        ((A ⊗ (D.Tᘁ : C)) ◁ (X ◁ evaluationTwisted θ D.T) ≫
          dualActRight θ rT ▷ (X ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ TensorCat.coevaluationTwisted θ D.T ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        ((A ⊗ (D.Tᘁ : C)) ◁ (a ▷ (D.Tᘁ : C)) ≫ dualActRight θ rT ▷ ((X ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫
          ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ TensorCat.coevaluationTwisted θ D.T ≫ (α_ A (D.Tᘁ : C) D.T).inv ≫
          dualActRight θ rT ▷ D.T) ▷ (X ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ TensorCat.coevaluationTwisted θ D.T ▷ ((A ⊗ X) ⊗ (D.Tᘁ : C)) ⊗≫
        (D.Tᘁ : C) ◁ (rT ▷ X ≫ a) ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [coevaluationTwisted_dualActRight hθ]; monoidal
    _ = 𝟙 _ ⊗≫ (TensorCat.coevaluationTwisted θ D.T ▷ ((A ⊗ X) ⊗ (D.Tᘁ : C)) ≫
          ((D.Tᘁ : C) ⊗ D.T) ◁ (lX ▷ (D.Tᘁ : C))) ⊗≫
        (D.Tᘁ : C) ◁ a ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ X) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [ha]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end SpecialOrbifoldDatum

end DefectTQFT

end
