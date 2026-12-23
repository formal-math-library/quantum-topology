import Canon.TensorCat.Condensable
import Canon.Lemmas.TensorCat.FRS.Frobenius
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal

/-!
# Commutative Δ-separable symmetric Frobenius algebras and condensable algebras

In a ribbon category a commutative symmetric Frobenius algebra has trivial twist, and a
commutative Δ-separable one that is haploid is condensable.  (For the converse in a braided fusion
category see `DefectTQFT.exists_deltaSeparableSymmetric_of_isCondensable`.)

* `DefectTQFT.Walls.eq_of_whiskerRight_mul_counit`: the form of a Frobenius algebra is
  non-degenerate.
* `DefectTQFT.Walls.twist_app_eq_id`: a commutative symmetric Frobenius algebra has trivial
  twist.
* `DefectTQFT.Walls.isSeparableAlgebra_of_comul_mul`: Δ-separable algebras are separable.
* `DefectTQFT.Walls.isCondensable_and_twist_app_eq_id`: both for a haploid such algebra.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The form `μ ≫ ε` of a Frobenius algebra detects morphisms into the algebra. -/
theorem eq_of_whiskerRight_mul_counit {X A : C} [FrobeniusObj A] {f g : X ⟶ A}
    (h : f ▷ A ≫ μ[A] ≫ ε[A] = g ▷ A ≫ μ[A] ≫ ε[A]) : f = g := by
  have hzig : (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫
      (λ_ A).hom = 𝟙 A := by
    rw [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ← reassoc_of% (FrobeniusObj.mul_comul' A), MonObj.mul_one_assoc,
      ← Category.assoc Δ[A], ComonObj.counit_comul]
    simp
  have key : ∀ t : X ⟶ A, t = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ Δ[A]) ⊗≫ (t ▷ A ≫ μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc _ = 𝟙 _ ⊗≫ (X ◁ (η[A] ≫ Δ[A]) ≫ t ▷ (A ⊗ A)) ⊗≫ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = t ≫ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫
            (λ_ A).hom) := by
        rw [whisker_exchange]; monoidal
      _ = t := by rw [hzig, Category.comp_id]
  rw [key f, key g, h]

/-- A Δ-separable Frobenius algebra is separable, by its comultiplication. -/
theorem isSeparableAlgebra_of_comul_mul {A : C} [FrobeniusObj A] (h : Δ[A] ≫ μ[A] = 𝟙 A) :
    IsSeparableAlgebra A :=
  ⟨Δ[A], h, (FrobeniusObj.mul_comul' A).symm, (FrobeniusObj.mul_comul A).symm⟩

section Twist

variable [BraidedCategory C] [RightRigidCategory C]

/-- For the pivotal structure of a ribbon structure, symmetry is that of the braided setting. -/
theorem isSymmetricAlgebra_of_isDeltaSeparableSymmetric {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {A : C} [FrobeniusObj A]
    (h : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) :
    IsSymmetricAlgebra A θ ε[A] := by
  let _ := twistPivotal θ hθ.1
  have e : pairingMapPivotal A ε[A] = pairingMapLeft A θ ε[A] := by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
      SymmetricFrobeniusModels.coevaluation_twistPivotal hθ A]
  exact h.symmetric.trans e

/-- A commutative symmetric Frobenius algebra of a ribbon category has trivial twist. -/
theorem twist_app_eq_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (A : C) [FrobeniusObj A]
    [IsCommMonObj A] (h : IsSymmetricAlgebra A θ ε[A]) : θ.hom.app A = 𝟙 A := by
  suffices h0 : ∀ t : A ⟶ A, t ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] → t = 𝟙 A by
    refine h0 (θ.hom.app A) ?_
    have h1 := app_whiskerRight_comp_braiding_comp_of_symmetric hθ A ε[A] h
    rw [IsCommMonObj.mul_comm_assoc] at h1
    exact h1
  intro t ht
  exact eq_of_whiskerRight_mul_counit (by rw [id_whiskerRight, Category.id_comp]; exact ht)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- A haploid commutative Δ-separable symmetric Frobenius algebra of a ribbon category is
condensable and has trivial twist. -/
theorem isCondensable_and_twist_app_eq_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (A : C)
    [FrobeniusObj A] [IsCommMonObj A]
    (h : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A)
    (h1 : Module.finrank k (𝟙_ C ⟶ A) = 1) :
    IsCondensable k A ∧ θ.hom.app A = 𝟙 A :=
  letI := twistPivotal θ hθ.1
  ⟨⟨inferInstance, isSeparableAlgebra_of_comul_mul h.comul_mul, h1⟩,
    twist_app_eq_id hθ A (isSymmetricAlgebra_of_isDeltaSeparableSymmetric hθ h)⟩

end Twist

end DefectTQFT.Walls
