/-
Symmetric forms on sandwiched algebras.
-/
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusOfForm
import Canon.Lemmas.DefectTQFT.Walls.SandwichAlgebra
import Canon.Lemmas.DefectTQFT.Walls.SymmetricForm
import Canon.Lemmas.StringNet.MatchedPair

/-!
# Symmetric forms on sandwiched algebras

A nondegenerate form is symmetric exactly when it is matched with itself, and matched pairings
nest.  So a symmetric nondegenerate form on an algebra `Y` of a pivotal category gives one on the
sandwiched algebra `V ⊗ (Y ⊗ Vᘁ)`, whatever the object `V` and the dimensions.

* `DefectTQFT.Walls.isMatchedPair_of_formSymmetric`,
  `DefectTQFT.Walls.exists_formCopairing_of_isMatchedPair`,
  `DefectTQFT.Walls.formSymmetric_of_isMatchedPair`: the dictionary.
* `DefectTQFT.Walls.Sandwich.form`, `DefectTQFT.Walls.Sandwich.isMatchedPair_form`: the form on
  the sandwiched algebra.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj PivotalCategoryB StringNet

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A symmetric form with a copairing is matched with itself. -/
theorem isMatchedPair_of_formSymmetric {A : C} {b : A ⊗ A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}
    (hr : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ b ▷ A ≫ (λ_ A).hom = 𝟙 A)
    (hl : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫ (ρ_ A).hom = 𝟙 A)
    (hb : FormSymmetric b) : IsMatchedPair b b := by
  let r : (Aᘁ : C) ⟶ A :=
    (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ c ≫ (α_ _ _ _).inv ≫ ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom
  have h1 : formMapRight b ≫ r = 𝟙 A := by
    calc _ = 𝟙 _ ⊗≫ (formMapRight b ▷ 𝟙_ C ≫ (Aᘁ : C) ◁ c) ⊗≫
          ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by simp only [r]; monoidal
      _ = (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫
          (formMapRight b ▷ A ≫ ε_ A (Aᘁ : C)) ▷ A ≫ (λ_ A).hom := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 A := by rw [formMapRight_evaluation, hr]
  have h2 : r ≫ formMapRight b = 𝟙 (Aᘁ : C) := by
    calc _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ c ⊗≫ (ε_ A (Aᘁ : C) ▷ A ≫ 𝟙_ C ◁ formMapRight b) ⊗≫ 𝟙 _ := by
          simp only [r]; monoidal
      _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (c ≫ A ◁ formMapRight b) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [copairing_comp_formMapRight hl]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  refine ⟨⟨formMapRight b, r, h1, h2⟩, (formMapRight_evaluation b).symm, ?_⟩
  change b = A ◁ formMapRight b ≫ evaluationPivotal A
  rw [show formMapRight b = formMapPivotal b from hb]
  exact (formMapPivotal_evaluation b).symm

/-- A form matched with itself has a copairing. -/
theorem exists_formCopairing_of_isMatchedPair {A : C} {b : A ⊗ A ⟶ 𝟙_ C}
    (h : IsMatchedPair b b) :
    ∃ c : 𝟙_ C ⟶ A ⊗ A,
      (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ b ▷ A ≫ (λ_ A).hom = 𝟙 A ∧
        (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ b ≫ (ρ_ A).hom = 𝟙 A := by
  obtain ⟨θ, hθ, -⟩ := h
  refine ⟨η_ A (Aᘁ : C) ≫ A ◁ θ.inv, ?_, ?_⟩
  · rw [hθ]
    calc _ = 𝟙 _ ⊗≫ (A ◁ (η_ A (Aᘁ : C) ≫ A ◁ θ.inv) ≫ θ.hom ▷ (A ⊗ A)) ⊗≫
          ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = θ.hom ⊗≫ (Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫
          (((Aᘁ : C) ⊗ A) ◁ θ.inv ≫ ε_ A (Aᘁ : C) ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = θ.hom ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫ θ.inv := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 A := by
        rw [ExactPairing.coevaluation_evaluation'', ← θ.hom_inv_id]; monoidal
  · rw [hθ]
    calc _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ▷ A ⊗≫
          A ◁ ((θ.inv ≫ θ.hom) ▷ A ≫ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
      _ = 𝟙 A := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A form matched with itself is symmetric. -/
theorem formSymmetric_of_isMatchedPair {A : C} {b : A ⊗ A ⟶ 𝟙_ C} (h : IsMatchedPair b b) :
    FormSymmetric b := by
  obtain ⟨θ, h1, h2⟩ := h
  have e1 : formMapRight b = θ.hom := by
    refine curry_injective ?_
    rw [formMapRight_evaluation, ← h1]
  change formMapRight b = formMapPivotal b
  rw [e1]
  let _ := leftDualPairing A
  have hev : evaluationPivotal A = ε_ (Aᘁ : C) A := rfl
  have hco : TensorCat.coevaluationPivotal A = η_ (Aᘁ : C) A := rfl
  rw [h2]
  symm
  calc formMapPivotal (A ◁ θ.hom ≫ pivotalEvaluation A)
      = 𝟙 _ ⊗≫ (η_ (Aᘁ : C) A ▷ A ≫ ((Aᘁ : C) ⊗ A) ◁ θ.hom) ⊗≫
          (Aᘁ : C) ◁ ε_ (Aᘁ : C) A ⊗≫ 𝟙 _ := by
        change formMapPivotal (A ◁ θ.hom ≫ evaluationPivotal A) = _
        simp only [formMapPivotal, hev, hco]; monoidal
    _ = θ.hom ⊗≫ (η_ (Aᘁ : C) A ▷ (Aᘁ : C) ⊗≫ (Aᘁ : C) ◁ ε_ (Aᘁ : C) A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = θ.hom := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

namespace Sandwich

variable (Y : Mon C) (V : C) (e : Y.X ⟶ 𝟙_ C)

/-- The form of the sandwiched algebra: the form of `Y` between the two strands, closed by the
evaluation of the pivotal structure. -/
def form : V ⊗ (Y.X ⊗ (Vᘁ : C)) ⟶ 𝟙_ C :=
  V ◁ (e ▷ (Vᘁ : C) ≫ (λ_ _).hom) ≫ evaluationPivotal V

/-- The pairing of the form of the sandwiched algebra is matched with itself. -/
theorem isMatchedPair_form (h : IsMatchedPair (μ[Y.X] ≫ e) (μ[Y.X] ≫ e)) :
    IsMatchedPair ((mon Y V (Vᘁ : C)).mon.mul ≫ form Y V e)
      ((mon Y V (Vᘁ : C)).mon.mul ≫ form Y V e) := by
  have h' := (((isMatchedPair_signed V).1.nest h).nest (isMatchedPair_signed V).2).congr
    (α_ V Y.X (Vᘁ : C)).symm (Iso.refl (V ⊗ (Y.X ⊗ (Vᘁ : C))))
  have hev : pivotalEvaluation V = evaluationPivotal V := rfl
  convert h' using 1 <;>
  · change ((α_ _ _ _).hom ≫ V ◁ pairAct Y V (Vᘁ : C) (leftMul Y (Vᘁ : C))) ≫ form Y V e = _
    simp only [pairAct, contract, form, nestCap, hev, Iso.symm_hom, Iso.refl_hom,
      MonoidalCategory.tensorHom_def,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal

end Sandwich

end DefectTQFT.Walls
