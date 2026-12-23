import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The dimension of a Δ-separable symmetric Frobenius algebra

In a pivotal category the value of the counit at the unit of a Δ-separable symmetric Frobenius
algebra is the trace of the identity; for the pivotal structure of a twist that is the dimension
of the twist.

* `TensorCat.one_counit_eq_quantumTrace`, `TensorCat.one_counit_eq_ribbonDim`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Frobenius

variable (A : C) [FrobeniusObj A]

/-- The copairing `η ≫ Δ` carries the map of the pairing to the coevaluation of the dual. -/
theorem copairing_whiskerLeft_pairingMapRight :
    η[A] ≫ Δ[A] ≫ A ◁ pairingMapRight A ε[A] = η_ A (Aᘁ : C) := by
  have hz : (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom =
      𝟙 A := by
    have hΔ : (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = Δ[A] := by
      rw [comp_whiskerRight_assoc, ← FrobeniusObj.mul_comul, ← Category.assoc (η[A] ▷ A),
        MonObj.one_mul, Iso.inv_hom_id_assoc]
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hΔ, reassoc_of% (ComonObj.comul_counit A), Iso.inv_hom_id]
  calc η[A] ≫ Δ[A] ≫ A ◁ pairingMapRight A ε[A]
      = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η_ A (Aᘁ : C)) ⊗≫
          A ◁ (μ[A] ≫ ε[A]) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
        simp only [pairingMapRight]; monoidal
    _ = η_ A (Aᘁ : C) ≫ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ▷ (Aᘁ : C) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz, id_whiskerRight, Category.comp_id]

variable [PivotalCategoryB C]

/-- The pairing is the left evaluation of the pivotal structure after the pivotal map of the
pairing. -/
theorem whiskerLeft_pairingMapPivotal_evaluation :
    A ◁ pairingMapPivotal A ε[A] ≫ (pivotalIso A).hom ▷ (Aᘁ : C) ≫
        ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) = μ[A] ≫ ε[A] := by
  set q : A ⊗ (Aᘁ : C) ⟶ 𝟙_ C :=
    (pivotalIso A).hom ▷ (Aᘁ : C) ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C)
  have hz : A ◁ coevaluationPivotal A ⊗≫ q ▷ A = ⊗𝟙.hom := by
    calc _ = 𝟙 _ ⊗≫ A ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ⊗≫
          ((A ⊗ (Aᘁ : C)) ◁ (pivotalIso A).inv ≫ (pivotalIso A).hom ▷ (Aᘁ : C) ▷ A) ⊗≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ A := by
          simp only [q, coevaluationPivotal]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫
          (pivotalIso A).hom ▷ ((Aᘁ : C) ⊗ ((Aᘁ : C)ᘁ : C))) ⊗≫
            ((((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ◁ (pivotalIso A).inv ≫
              ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ A) := by
          rw [whisker_exchange]; monoidal
      _ = (pivotalIso A).hom ▷ 𝟙_ C ⊗≫
          (((Aᘁ : C)ᘁ : C) ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ⊗≫
            ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ ((Aᘁ : C)ᘁ : C)) ⊗≫
            𝟙_ C ◁ (pivotalIso A).inv := by
          rw [whisker_exchange, whisker_exchange]; monoidal
      _ = _ := by
          rw [ExactPairing.coevaluation_evaluation'']
          calc _ = ⊗𝟙.hom ≫ ((pivotalIso A).hom ≫ (pivotalIso A).inv) ⊗≫ 𝟙 _ := by monoidal
            _ = _ := by rw [Iso.hom_inv_id]; monoidal
  calc A ◁ pairingMapPivotal A ε[A] ≫ q
      = 𝟙 _ ⊗≫ A ◁ coevaluationPivotal A ▷ A ⊗≫
          ((A ⊗ (Aᘁ : C)) ◁ (μ[A] ≫ ε[A]) ≫ q ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [pairingMapPivotal]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ coevaluationPivotal A ⊗≫ q ▷ A) ▷ A ⊗≫ (μ[A] ≫ ε[A]) := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [hz]; monoidal

/-- A Δ-separable symmetric Frobenius algebra has `ε ∘ η = dim A`. -/
theorem one_counit_eq_quantumTrace (h : IsDeltaSeparableSymmetric A) :
    η[A] ≫ ε[A] = quantumTraceB (pivotalIso A).hom := by
  calc η[A] ≫ ε[A] = η[A] ≫ (Δ[A] ≫ μ[A]) ≫ ε[A] := by rw [h.comul_mul, Category.id_comp]
    _ = (η[A] ≫ Δ[A] ≫ A ◁ pairingMapRight A ε[A]) ≫ (pivotalIso A).hom ▷ (Aᘁ : C) ≫
          ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        simp only [Category.assoc, h.symmetric, whiskerLeft_pairingMapPivotal_evaluation]
    _ = _ := by rw [copairing_whiskerLeft_pairingMapRight]; rfl

end Frobenius

/-- For the pivotal structure of a twist a Δ-separable symmetric Frobenius algebra has
`ε ∘ η` equal to the dimension of the twist. -/
theorem one_counit_eq_ribbonDim [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A : C)
    [FrobeniusObj A] (h : letI := twistPivotal θ hθ; IsDeltaSeparableSymmetric A) :
    η[A] ≫ ε[A] = ribbonDim θ A := by
  let _ := twistPivotal θ hθ
  refine (one_counit_eq_quantumTrace A h).trans ?_
  change quantumTraceB (θ.hom.app A ≫ drinfeldMorphism A) = _
  simp [ribbonDim, ribbonTrace]

end TensorCat
