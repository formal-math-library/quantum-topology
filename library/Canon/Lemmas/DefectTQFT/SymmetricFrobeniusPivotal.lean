/-
Properties of Δ-separable symmetric Frobenius algebras in pivotal categories.
-/
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.TensorCat.RightModule
import Canon.TensorCat.SymmetricFrobenius

/-!
# Dimension, pairing and coactions of symmetric Frobenius algebras

For a Frobenius algebra `A` write `c = η ≫ Δ` for the copairing and `b = μ ≫ ε` for the pairing.

* `DefectTQFT.unit_counit_eq_dim`: for a Δ-separable symmetric Frobenius algebra of a pivotal
  category `η ≫ ε` is the dimension of `A`.
* `DefectTQFT.isIso_pairingMapRight`: the pairing identifies a Frobenius algebra with its dual.
* `DefectTQFT.coaction`: the coaction of a right module over a Frobenius algebra, with its
  counitality, its coassociativity and, for a Δ-separable algebra, its splitting of the action.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat PivotalCategoryB

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The second zigzag identity of the copairing and the pairing of a Frobenius algebra. -/
theorem copairing_pairing_zigzag_left (A : C) [FrobeniusObj A] :
    A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    ← reassoc_of% (FrobeniusObj.mul_comul' A), MonObj.mul_one_assoc, ComonObj.counit_comul]

section Dual

variable [RightRigidCategory C]

/-- Evaluating the dual map of a form gives the pairing back. -/
theorem pairingMapRight_comp_evaluation (A : C) [MonObj A] (e : A ⟶ 𝟙_ C) :
    pairingMapRight A e ▷ A ≫ ε_ A (Aᘁ : C) = μ[A] ≫ e := by
  calc pairingMapRight A e ▷ A ≫ ε_ A (Aᘁ : C)
      = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A) ⊗≫
          ((μ[A] ≫ e) ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        simp only [pairingMapRight]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = μ[A] ≫ e := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable [PivotalCategoryB C]

/-- Feeding the copairing to the dual map of the counit through the pivotal coevaluation gives
that coevaluation. -/
theorem copairing_comp_pairingMapPivotal (A : C) [FrobeniusObj A] :
    (η[A] ≫ Δ[A]) ≫ pairingMapPivotal A ε[A] ▷ A = coevaluationPivotal A := by
  calc (η[A] ≫ Δ[A]) ≫ pairingMapPivotal A ε[A] ▷ A
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η[A] ≫ Δ[A]) ≫ coevaluationPivotal A ▷ (A ⊗ A)) ⊗≫
          (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
        simp only [pairingMapPivotal]; monoidal
    _ = 𝟙 _ ⊗≫ coevaluationPivotal A ⊗≫
          (Aᘁ : C) ◁ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = coevaluationPivotal A := by
        rw [copairing_pairing_zigzag_left]; monoidal

/-- In a pivotal category a Δ-separable symmetric Frobenius algebra has `η ≫ ε = dim A`. -/
theorem unit_counit_eq_dim {A : C} [FrobeniusObj A] (h : IsDeltaSeparableSymmetric A) :
    η[A] ≫ ε[A] = PivotalCategoryB.dim A := by
  have hd : PivotalCategoryB.dim A = coevaluationPivotal A ≫ ε_ A (Aᘁ : C) := by
    simp [PivotalCategoryB.dim, PivotalCategoryB.leftTrace, coevaluationPivotal]
  rw [hd, ← copairing_comp_pairingMapPivotal, ← h.symmetric, Category.assoc,
    pairingMapRight_comp_evaluation, Category.assoc, reassoc_of% h.comul_mul]

omit [PivotalCategoryB C] in
/-- The pairing of a Frobenius algebra identifies it with its dual. -/
theorem isIso_pairingMapRight (A : C) [FrobeniusObj A] : IsIso (pairingMapRight A ε[A]) := by
  refine ⟨⟨(ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A]) ≫ (α_ (Aᘁ : C) A A).inv ≫
    ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom, ?_, ?_⟩⟩
  · calc _ = 𝟙 _ ⊗≫ (pairingMapRight A ε[A] ▷ 𝟙_ C ≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A])) ⊗≫
            ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ⊗≫
            (pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C)) ▷ A ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A) ⊗≫ 𝟙 _ := by
          rw [pairingMapRight_comp_evaluation]; monoidal
      _ = 𝟙 A := by rw [copairing_pairing_zigzag_left]; monoidal
  · calc _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A]) ⊗≫
            (ε_ A (Aᘁ : C) ▷ A ≫ 𝟙_ C ◁ pairingMapRight A ε[A]) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ ((η[A] ≫ Δ[A]) ≫ A ◁ pairingMapRight A ε[A]) ⊗≫
            ε_ A (Aᘁ : C) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
          have hc : (η[A] ≫ Δ[A]) ≫ A ◁ pairingMapRight A ε[A] = η_ A (Aᘁ : C) := by
            calc _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η_ A (Aᘁ : C)) ⊗≫
                    A ◁ ((μ[A] ≫ ε[A]) ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
                  simp only [pairingMapRight]; monoidal
              _ = 𝟙 _ ⊗≫ η_ A (Aᘁ : C) ⊗≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫
                    A ◁ (μ[A] ≫ ε[A])) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
                  rw [← whisker_exchange]; monoidal
              _ = η_ A (Aᘁ : C) := by rw [Walls.copairing_pairing_zigzag]; monoidal
          rw [hc]
      _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Dual

section Coaction

variable {A : C} [FrobeniusObj A] (M : RightMod A)

/-- The coaction of a right module over a Frobenius algebra: the copairing followed by the
action of its first leg. -/
def coaction : M.X ⟶ M.X ⊗ A :=
  (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ Δ[A]) ≫ (α_ M.X A A).inv ≫ M.act ▷ A

/-- The coaction is counital. -/
theorem coaction_counit : coaction M ≫ M.X ◁ ε[A] = (ρ_ M.X).inv := by
  calc _ = 𝟙 _ ⊗≫ M.X ◁ (η[A] ≫ Δ[A]) ⊗≫ (M.act ▷ A ≫ M.X ◁ ε[A]) := by
        simp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ ((η[A] ≫ Δ[A]) ≫ A ◁ ε[A]) ⊗≫ M.act ▷ 𝟙_ C := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (M.X ◁ η[A] ≫ M.act) ⊗≫ 𝟙 _ := by
        rw [Category.assoc, ComonObj.comul_counit]; monoidal
    _ = (ρ_ M.X).inv := by rw [M.act_one]; monoidal

/-- For a Δ-separable algebra the coaction is a section of the action. -/
theorem coaction_act (h : Δ[A] ≫ μ[A] = 𝟙 A) : coaction M ≫ M.act = 𝟙 M.X := by
  calc _ = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ Δ[A]) ≫
        ((α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act) := by simp [coaction]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ Δ[A] ≫ μ[A]) ≫ M.act := by
        rw [← M.act_mul]; simp
    _ = 𝟙 M.X := by rw [h, Category.comp_id, M.act_one, Iso.inv_hom_id]

/-- The coaction commutes with the action. -/
theorem act_coaction :
    M.act ≫ coaction M = M.X ◁ Δ[A] ≫ (α_ M.X A A).inv ≫ M.act ▷ A := by
  calc _ = 𝟙 _ ⊗≫ (M.act ▷ 𝟙_ C ≫ M.X ◁ (η[A] ≫ Δ[A])) ⊗≫ M.act ▷ A := by
        simp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (A ◁ (η[A] ≫ Δ[A])) ⊗≫ ((α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act) ▷ A := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (A ◁ η[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ⊗≫ M.act ▷ A := by
        rw [← M.act_mul]; monoidal
    _ = M.X ◁ Δ[A] ≫ (α_ M.X A A).inv ≫ M.act ▷ A := by
        rw [← FrobeniusObj.mul_comul', MonObj.mul_one_assoc]; monoidal

/-- The coaction is coassociative. -/
theorem coaction_coassoc :
    coaction M ≫ M.X ◁ Δ[A] = coaction M ≫ coaction M ▷ A ≫ (α_ M.X A A).hom := by
  calc _ = 𝟙 _ ⊗≫ M.X ◁ (η[A] ≫ Δ[A]) ⊗≫ (M.act ▷ A ≫ M.X ◁ Δ[A]) := by
        simp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (η[A] ≫ Δ[A] ≫ A ◁ Δ[A]) ⊗≫ M.act ▷ (A ⊗ A) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (η[A] ≫ Δ[A]) ⊗≫ (M.X ◁ Δ[A] ≫ (α_ M.X A A).inv ≫ M.act ▷ A) ▷ A ⊗≫
          𝟙 _ := by
        rw [ComonObj.comul_assoc]; monoidal
    _ = _ := by
        rw [← act_coaction]; simp only [coaction]; monoidal

end Coaction

end DefectTQFT
