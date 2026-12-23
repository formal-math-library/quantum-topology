/-
The dimension of a haploid Δ-separable symmetric Frobenius algebra.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.TensorCat.SurfaceDefects.PhaseAlgebra

/-!
# Dimensions of phase algebras

* `DefectTQFT.Walls.unit_counit_eq_ribbonDim`: in a ribbon category a Δ-separable symmetric
  Frobenius algebra `A` has `η ≫ ε = dim A`.
* `DefectTQFT.Walls.exists_smul_counit_eq`: every morphism `A ⟶ 𝟙` out of a haploid algebra is a
  multiple of the counit.
* `DefectTQFT.Walls.ribbonDim_ne_zero`: in a semisimple category a phase algebra is special, so
  its dimension is not zero.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

namespace DefectTQFT.Walls

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The copairing `η ≫ Δ` and the pairing `μ ≫ ε` of a Frobenius algebra satisfy a zigzag
identity. -/
theorem copairing_pairing_zigzag (A : C) [FrobeniusObj A] :
    (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) = (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    ← reassoc_of% (FrobeniusObj.mul_comul A), MonObj.one_mul_assoc, ComonObj.comul_counit]

end Monoidal

section Dimension

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a ribbon category the value of the counit on the unit of a Δ-separable symmetric
Frobenius algebra is its dimension. -/
theorem unit_counit_eq_ribbonDim (hθ : IsRibbon θ) {A : C} [FrobeniusObj A]
    (h : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) :
    η[A] ≫ ε[A] = ribbonDim θ A := by
  rw [ribbonDim_eq_of_zigzag θ (η[A] ≫ Δ[A]) (μ[A] ≫ ε[A]) (copairing_pairing_zigzag A),
    app_whiskerRight_comp_braiding_comp_of_symmetric hθ A ε[A]
      (isSymmetricAlgebra_of_isDeltaSeparableSymmetric hθ h)]
  simp only [Category.assoc]
  rw [reassoc_of% ((isDeltaSeparableSymmetric_iff hθ A).1 h).1]

end Dimension

section Haploid

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {A : C} [FrobeniusObj A]

/-- The unit of a haploid algebra is not zero. -/
theorem one_ne_zero_of_haploid (h : Module.finrank k (𝟙_ C ⟶ A) = 1) : η[A] ≠ 0 := by
  intro h0
  have hA : 𝟙 A = 0 := by
    rw [← cancel_epi (λ_ A).hom, ← MonObj.one_mul, h0]
    simp
  have : Subsingleton (𝟙_ C ⟶ A) :=
    ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, hA, Limits.comp_zero,
      Limits.comp_zero]⟩
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

variable [MonoidalLinear k C]

/-- Every morphism from a haploid Frobenius algebra to the unit object is a multiple of the
counit. -/
theorem exists_smul_counit_eq (h : Module.finrank k (𝟙_ C ⟶ A) = 1) (f : A ⟶ 𝟙_ C) :
    ∃ c : k, c • ε[A] = f := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (one_ne_zero_of_haploid h)).1 h
    (η[A] ≫ Δ[A] ≫ f ▷ A ≫ (λ_ A).hom)
  refine ⟨c, ?_⟩
  have hx : (λ_ A).inv ≫ (η[A] ≫ Δ[A] ≫ f ▷ A ≫ (λ_ A).hom) ▷ A ≫ μ[A] ≫ ε[A] = f := by
    calc (λ_ A).inv ≫ (η[A] ≫ Δ[A] ≫ f ▷ A ≫ (λ_ A).hom) ▷ A ≫ μ[A] ≫ ε[A]
        = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ A ⊗≫ (f ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
          monoidal
      _ = (λ_ A).inv ≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ≫
            (ρ_ A).hom ≫ f := by
          rw [← whisker_exchange]; monoidal
      _ = f := by rw [copairing_pairing_zigzag]; simp
  rw [← hc] at hx
  rw [← hx, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- In a locally finite semisimple category a haploid Frobenius algebra has `η ≫ ε ≠ 0`. -/
theorem unit_counit_ne_zero [IsLocallyFinite k C] [IsSemisimple C]
    (h : Module.finrank k (𝟙_ C ⟶ A) = 1) : η[A] ≫ ε[A] ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k η[A]
  obtain ⟨c, rfl⟩ := exists_smul_counit_eq h g
  refine one_ne_zero_of_haploid h ?_
  rw [← hg, Linear.smul_comp, Linear.comp_smul, reassoc_of% h0]
  simp

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A phase algebra of a semisimple ribbon category is special: its dimension is not zero. -/
theorem ribbonDim_ne_zero [IsLocallyFinite k C] [IsSemisimple C] (hθ : IsRibbon θ)
    (hA : IsPhaseAlgebra k θ hθ.1 A) : ribbonDim θ A ≠ 0 := by
  rw [← unit_counit_eq_ribbonDim hθ hA.2]
  exact unit_counit_ne_zero hA.1

end Haploid

end DefectTQFT.Walls
