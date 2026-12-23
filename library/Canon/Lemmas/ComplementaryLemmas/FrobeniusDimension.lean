import Canon.TensorCat.FRS.SpecialFrobenius

/-!
# The dimension of a Frobenius algebra

Let `A` be a Frobenius algebra whose coproduct is a section of its product. If a coevaluation of the
left duality of `A` and that of the right duality give the same morphism from `A` to its dual, then
the unit followed by the counit is the dimension of `A`, which is that coevaluation followed by the
evaluation.

## Main results

* `ComplementaryLemmas.FrobeniusDimension.unit_counit_eq`
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

namespace ComplementaryLemmas.FrobeniusDimension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A]

/-- The copairing followed by the morphism to the dual that a coevaluation `c` gives, is `c`. -/
theorem copairing_comp (c : 𝟙_ C ⟶ (Aᘁ : C) ⊗ A) :
    (η[A] ≫ Δ[A]) ≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ≫
      (ρ_ (Aᘁ : C)).hom) ▷ A = c := by
  have h : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      ← reassoc_of% (FrobeniusObj.mul_comul' A), MonObj.mul_one_assoc, ComonObj.counit_comul]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η[A] ≫ Δ[A]) ≫ c ▷ (A ⊗ A)) ⊗≫ (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ (Aᘁ : C) ◁ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = c := by rw [h]; monoidal

/-- The morphism to the dual followed by the evaluation is the pairing. -/
theorem pairingMapRight_comp (e : A ⟶ 𝟙_ C) :
    pairingMapRight A e ▷ A ≫ ε_ A (Aᘁ : C) = μ[A] ≫ e := by
  calc _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A) ⊗≫ ((μ[A] ≫ e) ▷ ((Aᘁ : C) ⊗ A) ≫
          𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        simp only [pairingMapRight]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = μ[A] ≫ e := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable {A}

/-- The unit followed by the counit is the dimension for the coevaluation `c`. -/
theorem unit_counit_eq (h : Δ[A] ≫ μ[A] = 𝟙 A) {c : 𝟙_ C ⟶ (Aᘁ : C) ⊗ A}
    (hc : pairingMapRight A ε[A] = (λ_ A).inv ≫ c ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
      (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ (Aᘁ : C)).hom) :
    η[A] ≫ ε[A] = c ≫ ε_ A (Aᘁ : C) := by
  rw [← copairing_comp A c, ← hc, Category.assoc, pairingMapRight_comp, Category.assoc,
    reassoc_of% h]

end ComplementaryLemmas.FrobeniusDimension
