/-
The bends of the coactions.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualActions

/-!
# Bends of coactions

For a symmetric Δ-separable Frobenius algebra the coaction of an action, bent on either side, is
the coaction of the dual action.

## Main results

* `DefectTQFT.form_symm`, `form_symm_inv`: the symmetric form after a crossing.
* `DefectTQFT.bendOutput_coRight`, `DefectTQFT.bendInput_coLeft`.
* `DefectTQFT.SpecialOrbifoldDatum.bendCrossing_act_comp`, `bendCrossingBar_act_comp`: bends of
  an action followed by a map.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B X : C}

/-- A map with a second output on the right, bent on its first output and its input. -/
def bendOutput (g : X ⟶ X ⊗ B) : (Xᘁ : C) ⟶ B ⊗ (Xᘁ : C) :=
  (ρ_ (Xᘁ : C)).inv ≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ g ▷ (Xᘁ : C) ⊗≫
    ε_ X (Xᘁ : C) ▷ (B ⊗ (Xᘁ : C)) ≫ (λ_ _).hom

/-- The evaluation pairs a bent map with the map. -/
theorem bendOutput_evaluation (g : X ⟶ X ⊗ B) :
    bendOutput g ▷ X ≫ (α_ B (Xᘁ : C) X).hom ≫ B ◁ ε_ X (Xᘁ : C) =
      (Xᘁ : C) ◁ g ≫ (α_ (Xᘁ : C) X B).inv ≫ ε_ X (Xᘁ : C) ▷ B ≫ (λ_ B).hom ≫ (ρ_ B).inv := by
  unfold bendOutput
  calc
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫ (Xᘁ : C) ◁ g ▷ ((Xᘁ : C) ⊗ X) ⊗≫
        (ε_ X (Xᘁ : C) ▷ (B ⊗ ((Xᘁ : C) ⊗ X)) ≫ 𝟙_ C ◁ (B ◁ ε_ X (Xᘁ : C))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
        (Xᘁ : C) ◁ (g ▷ ((Xᘁ : C) ⊗ X) ≫ (X ⊗ B) ◁ ε_ X (Xᘁ : C)) ⊗≫
          ε_ X (Xᘁ : C) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (η_ X (Xᘁ : C) ▷ X ≫ (α_ X (Xᘁ : C) X).hom ≫
          X ◁ ε_ X (Xᘁ : C)) ⊗≫
        (Xᘁ : C) ◁ g ⊗≫ ε_ X (Xᘁ : C) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A map with a second output on the left, bent on its input and its first output. -/
def bendInput (θ : 𝟭 C ≅ 𝟭 C) (h : X ⟶ B ⊗ X) : (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ B :=
  (λ_ (Xᘁ : C)).inv ≫ TensorCat.coevaluationTwisted θ X ▷ (Xᘁ : C) ⊗≫
    (Xᘁ : C) ◁ h ▷ (Xᘁ : C) ⊗≫ ((Xᘁ : C) ⊗ B) ◁ evaluationTwisted θ X ≫ (ρ_ _).hom

/-- The twisted evaluation pairs a bent map with the map. -/
theorem bendInput_evaluationTwisted (hθ : TensorCat.IsRibbon θ) (h : X ⟶ B ⊗ X) :
    X ◁ bendInput θ h ≫ (α_ X (Xᘁ : C) B).inv ≫ evaluationTwisted θ X ▷ B =
      h ▷ (Xᘁ : C) ≫ (α_ B X (Xᘁ : C)).hom ≫ B ◁ evaluationTwisted θ X ≫ (ρ_ B).hom ≫
        (λ_ B).inv := by
  unfold bendInput
  calc
    _ = 𝟙 _ ⊗≫ X ◁ TensorCat.coevaluationTwisted θ X ▷ (Xᘁ : C) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ (h ▷ (Xᘁ : C)) ⊗≫
        ((X ⊗ (Xᘁ : C)) ◁ (B ◁ evaluationTwisted θ X) ≫
          evaluationTwisted θ X ▷ (B ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ TensorCat.coevaluationTwisted θ X ▷ (Xᘁ : C) ⊗≫
        ((X ⊗ (Xᘁ : C)) ◁ (h ▷ (Xᘁ : C)) ≫
          evaluationTwisted θ X ▷ ((B ⊗ X) ⊗ (Xᘁ : C))) ⊗≫
          B ◁ evaluationTwisted θ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ TensorCat.coevaluationTwisted θ X ≫ (α_ X (Xᘁ : C) X).inv ≫
          evaluationTwisted θ X ▷ X) ▷ (Xᘁ : C) ⊗≫
        h ▷ (Xᘁ : C) ⊗≫ B ◁ evaluationTwisted θ X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [twisted_zigzag hθ]; monoidal

variable [FrobeniusObj A]

/-- The symmetric form after a crossing. -/
theorem form_symm (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
  have h1 : TensorCat.pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) = μ[A] ≫ ε[A] := by
    unfold TensorCat.pairingMapRight
    generalize μ[A] ≫ ε[A] = e
    calc
      _ = 𝟙 _ ⊗≫ A ◁ η_ A (Aᘁ : C) ▷ A ⊗≫
          (e ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ≫ (α_ A (Aᘁ : C) A).hom ≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫
          e := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  have h2 : A ◁ TensorCat.pairingMapLeft A θ ε[A] ≫ evaluationTwisted θ A = μ[A] ≫ ε[A] := by
    unfold TensorCat.pairingMapLeft
    generalize μ[A] ≫ ε[A] = e
    calc
      _ = 𝟙 _ ⊗≫ A ◁ TensorCat.coevaluationTwisted θ A ▷ A ⊗≫
          ((A ⊗ (Aᘁ : C)) ◁ e ≫ evaluationTwisted θ A ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ TensorCat.coevaluationTwisted θ A ≫ (α_ A (Aᘁ : C) A).inv ≫
          evaluationTwisted θ A ▷ A) ▷ A ⊗≫ e := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [twisted_zigzag hθ]; monoidal
  unfold TensorCat.IsSymmetricAlgebra at hs
  rw [← hs, evaluationTwisted, whisker_exchange_assoc] at h2
  dsimp only [Functor.id_obj] at h2
  rw [braiding_naturality_right_assoc, h1] at h2
  exact h2

/-- The symmetric form after a crossing back. -/
theorem form_symm_inv (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    (β_ A A).inv ≫ θ.inv.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
  conv_lhs => rw [← form_symm hθ hs]
  simp

omit [RightRigidCategory C] [BraidedCategory C] in
/-- The copairing and the form straighten from the left. -/
theorem copairing_form_left :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom =
      𝟙 A := by
  rw [comp_whiskerRight_assoc, reassoc_of% (copairing_mul_left (A := A)), counit_comul_assoc,
    Iso.inv_hom_id]

omit [RightRigidCategory C] [BraidedCategory C] in
/-- The copairing and the form straighten from the right. -/
theorem copairing_form_right :
    (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom =
      𝟙 A := by
  rw [whiskerLeft_comp_assoc, reassoc_of% (copairing_mul_right (A := A)), comul_counit_assoc,
    Iso.inv_hom_id]

/-- The coaction of a right action, bent, is that of the dual action. -/
theorem bendOutput_coRight (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (r : X ⊗ A ⟶ X) :
    bendOutput (coRight r) = coLeft (dualActRight θ r) := by
  let K := bendOutput (coRight r)
  let e := μ[A] ≫ ε[A]
  let F : (Xᘁ : C) ⊗ X ⟶ A :=
    (Xᘁ : C) ◁ coRight r ≫ (α_ (Xᘁ : C) X A).inv ≫ ε_ X (Xᘁ : C) ▷ A ≫ (λ_ A).hom
  have hF : F ▷ A ≫ e = (α_ (Xᘁ : C) X A).hom ≫ (Xᘁ : C) ◁ r ≫ ε_ X (Xᘁ : C) := by
    simp only [F, coRight]
    generalize hc : η[A] ≫ Δ[A] = c
    calc
      _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ X ◁ c ▷ A ⊗≫ (Xᘁ : C) ◁ r ▷ (A ⊗ A) ⊗≫
          (ε_ X (Xᘁ : C) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ X ◁ c ▷ A ⊗≫
          (Xᘁ : C) ◁ (r ▷ (A ⊗ A) ≫ X ◁ e) ⊗≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ X ◁ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ⊗≫
          (Xᘁ : C) ◁ r ⊗≫ ε_ X (Xᘁ : C) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by subst hc; rw [copairing_form_right]; monoidal
  have hX : A ◁ K ≫ (α_ A A (Xᘁ : C)).inv ≫ e ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom =
      dualActRight θ r := by
    refine evaluation_hom_ext ?_
    rw [dualActRight_evaluation hθ, ← hF]
    calc
      _ = 𝟙 _ ⊗≫ A ◁ K ▷ X ⊗≫ (e ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (K ▷ X ≫ (α_ A (Xᘁ : C) X).hom ≫ A ◁ ε_ X (Xᘁ : C)) ⊗≫ e := by
        rw [← whisker_exchange]; monoidal
      _ = (α_ A (Xᘁ : C) X).hom ≫ A ◁ F ≫ θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ e := by
        rw [bendOutput_evaluation, form_symm hθ hs]; monoidal
      _ = _ := by
        rw [whisker_exchange_assoc]
        dsimp only [Functor.id_obj]
        rw [braiding_naturality_right_assoc]
  change K = _
  rw [← hX, coLeft]
  generalize hc : η[A] ≫ Δ[A] = c
  symm
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ (Xᘁ : C) ≫ (A ⊗ A) ◁ K) ⊗≫ A ◁ e ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ K ⊗≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ e ≫ (ρ_ A).hom) ▷ (Xᘁ : C) ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by subst hc; rw [copairing_form_right]; monoidal

/-- The coaction of a left action, bent, is that of the dual action. -/
theorem bendInput_coLeft (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (l : A ⊗ X ⟶ X) :
    bendInput θ (coLeft l) = coRight (dualActLeft l) := by
  let K := bendInput θ (coLeft l)
  let e := μ[A] ≫ ε[A]
  let F : X ⊗ (Xᘁ : C) ⟶ A :=
    coLeft l ▷ (Xᘁ : C) ≫ (α_ A X (Xᘁ : C)).hom ≫ A ◁ evaluationTwisted θ X ≫ (ρ_ A).hom
  have hF : A ◁ F ≫ e = (α_ A X (Xᘁ : C)).inv ≫ l ▷ (Xᘁ : C) ≫ evaluationTwisted θ X := by
    simp only [F, coLeft]
    generalize hc : η[A] ≫ Δ[A] = c
    calc
      _ = 𝟙 _ ⊗≫ A ◁ c ▷ X ▷ (Xᘁ : C) ⊗≫ (A ⊗ A) ◁ l ▷ (Xᘁ : C) ⊗≫
          ((A ⊗ A) ◁ evaluationTwisted θ X ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ c ▷ X ▷ (Xᘁ : C) ⊗≫
          ((A ⊗ A) ◁ l ≫ e ▷ X) ▷ (Xᘁ : C) ⊗≫ evaluationTwisted θ X := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom) ▷ X ▷ (Xᘁ : C) ⊗≫
          l ▷ (Xᘁ : C) ⊗≫ evaluationTwisted θ X := by
        rw [whisker_exchange]; monoidal
      _ = _ := by subst hc; rw [copairing_form_left]; monoidal
  have hX : K ▷ A ≫ (α_ (Xᘁ : C) A A).hom ≫ (Xᘁ : C) ◁ e ≫ (ρ_ (Xᘁ : C)).hom =
      dualActLeft l := by
    refine evaluationTwisted_hom_ext hθ ?_
    rw [dualActLeft_evaluationTwisted hθ, ← hF]
    calc
      _ = 𝟙 _ ⊗≫ X ◁ K ▷ A ⊗≫
          ((X ⊗ (Xᘁ : C)) ◁ e ≫ evaluationTwisted θ X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ K ≫ (α_ X (Xᘁ : C) A).inv ≫ evaluationTwisted θ X ▷ A) ▷ A ⊗≫ e := by
        rw [whisker_exchange]; monoidal
      _ = (α_ X (Xᘁ : C) A).inv ≫ F ▷ A ≫ (β_ A A).inv ≫ θ.inv.app A ▷ A ≫ e := by
        rw [bendInput_evaluationTwisted hθ, form_symm_inv hθ hs]; monoidal
      _ = _ := by
        rw [braiding_inv_naturality_left_assoc, whisker_exchange_assoc]
        rfl
  change K = _
  rw [← hX, coRight]
  generalize hc : η[A] ≫ Δ[A] = c
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((Xᘁ : C) ◁ c ≫ K ▷ (A ⊗ A)) ⊗≫ (Xᘁ : C) ◁ e ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ K ⊗≫ (Xᘁ : C) ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ e ▷ A ≫ (λ_ A).hom) ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by subst hc; rw [copairing_form_left]; monoidal

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

omit [FrobeniusObj A] in
/-- A bent left action followed by a map. -/
theorem bendCrossing_act_comp (l : A ⊗ D.T ⟶ D.T) (g : D.T ⟶ D.T ⊗ A) :
    D.bendCrossing (l ≫ g) = bendOutput g ▷ A ≫ (α_ A (D.Tᘁ : C) A).hom ≫ A ◁ dualActLeft l := by
  symm
  unfold bendCrossing bendOutput
  calc
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ η_ D.T (D.Tᘁ : C) ▷ A ⊗≫
        (D.Tᘁ : C) ◁ g ▷ ((D.Tᘁ : C) ⊗ A) ⊗≫
        (ε_ D.T (D.Tᘁ : C) ▷ (A ⊗ ((D.Tᘁ : C) ⊗ A)) ≫ 𝟙_ C ◁ (A ◁ dualActLeft l)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ η_ D.T (D.Tᘁ : C) ▷ A ⊗≫
        (D.Tᘁ : C) ◁ (g ▷ ((D.Tᘁ : C) ⊗ A) ≫ (D.T ⊗ A) ◁ dualActLeft l) ⊗≫
          ε_ D.T (D.Tᘁ : C) ▷ (A ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (D.Tᘁ : C) ◁ (η_ D.T (D.Tᘁ : C) ▷ A ≫ (α_ D.T (D.Tᘁ : C) A).hom ≫
          D.T ◁ dualActLeft l) ⊗≫
        (D.Tᘁ : C) ◁ g ▷ (D.Tᘁ : C) ⊗≫ ε_ D.T (D.Tᘁ : C) ▷ (A ⊗ (D.Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_dualActLeft]; monoidal

omit [FrobeniusObj A] in
/-- A bent right action followed by a map. -/
theorem bendCrossingBar_act_comp (r : D.T ⊗ A ⟶ D.T) (h : D.T ⟶ A ⊗ D.T) :
    D.bendCrossingBar (r ≫ h) =
      A ◁ bendInput θ h ≫ (α_ A (D.Tᘁ : C) A).inv ≫ dualActRight θ r ▷ A := by
  symm
  unfold bendCrossingBar bendInput
  calc
    _ = 𝟙 _ ⊗≫ A ◁ TensorCat.coevaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫
        (A ⊗ (D.Tᘁ : C)) ◁ (h ▷ (D.Tᘁ : C)) ⊗≫
        ((A ⊗ (D.Tᘁ : C)) ◁ (A ◁ evaluationTwisted θ D.T) ≫
          dualActRight θ r ▷ (A ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ TensorCat.coevaluationTwisted θ D.T ▷ (D.Tᘁ : C) ⊗≫
        ((A ⊗ (D.Tᘁ : C)) ◁ (h ▷ (D.Tᘁ : C)) ≫
          dualActRight θ r ▷ ((A ⊗ D.T) ⊗ (D.Tᘁ : C))) ⊗≫
          ((D.Tᘁ : C) ⊗ A) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ TensorCat.coevaluationTwisted θ D.T ≫ (α_ A (D.Tᘁ : C) D.T).inv ≫
          dualActRight θ r ▷ D.T) ▷ (D.Tᘁ : C) ⊗≫
        (D.Tᘁ : C) ◁ h ▷ (D.Tᘁ : C) ⊗≫
          ((D.Tᘁ : C) ⊗ A) ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluationTwisted_dualActRight D.isRibbon]; monoidal

end SpecialOrbifoldDatum

end DefectTQFT

end
