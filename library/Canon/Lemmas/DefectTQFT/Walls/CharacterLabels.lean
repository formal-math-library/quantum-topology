/-
Lines through characters as labels of domain walls.
-/
import Canon.Lemmas.TensorCat.AlgebraOverModels
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.SurfaceDefects.AlgebraOver
import Canon.TensorCat.SymmetricFrobenius

/-!
# Lines through characters

* `DefectTQFT.CharacterLabels.over f`: the unit over an algebra and the unit through a character.
* `DefectTQFT.CharacterLabels.isDeltaSeparableSymmetric_over`: for rational vector spaces it is
  Δ-separable symmetric.
* `DefectTQFT.CharacterLabels.isDeltaSeparableSymmetric_iff`: symmetry for the trivial twist.
-/

universe v u

namespace DefectTQFT.CharacterLabels

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat AlgebraOverModels DomainWallModels
  SymmetricFrobeniusModels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The unit over an algebra and the unit, through a character. -/
def over {A : C} [MonObj A] (f : A ⟶ 𝟙_ C) [IsMonHom f] : FrobeniusAlgebraOver A (𝟙_ C) where
  obj := 𝟙_ C
  frobenius := FrobeniusObj.instTensorUnit
  bimodule := lineBimodule f
  actLeft_mul := by simp [lineBimodule, MonObj.mul_def, unitors_equal]
  actLeft_mul_braiding := by
    simp [lineBimodule, MonObj.mul_def, unitors_equal, unitors_inv_equal]
  actRight_mul := by simp [lineBimodule, MonObj.mul_def, unitors_equal]
  actRight_mul_braiding := by
    simp [lineBimodule, MonObj.mul_def, unitors_equal]

/-- For a twist pivotal structure, symmetry is symmetry in the braided sense. -/
theorem isDeltaSeparableSymmetric_iff [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (A : C) [FrobeniusObj A] :
    letI := twistPivotal θ hθ.1
    IsDeltaSeparableSymmetric A ↔ Δ[A] ≫ μ[A] = 𝟙 A ∧ IsSymmetricAlgebra A θ ε[A] := by
  let _ := twistPivotal θ hθ.1
  have h : pairingMapPivotal A ε[A] = pairingMapLeft A θ ε[A] := by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
      coevaluation_twistPivotal hθ A]
  exact ⟨fun hA => ⟨hA.1, hA.2.trans h⟩, fun hA => ⟨hA.1, hA.2.trans h.symm⟩⟩

/-- The line of a character of rational vector spaces is Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_over {A : FGModuleCat.{0} ℚ} [MonObj A]
    (f : A ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) [IsMonHom f] :
    letI := vecTwistPivotal
    IsDeltaSeparableSymmetric (over f).obj := by
  let _ := vecTwistPivotal
  let _ := FrobeniusObj.instTensorUnit (C := FGModuleCat.{0} ℚ)
  exact (isDeltaSeparableSymmetric_iff isRibbon_refl_of_symmetric _).2
    (unitFrobenius_comul_mul_symmetric _)

end DefectTQFT.CharacterLabels
