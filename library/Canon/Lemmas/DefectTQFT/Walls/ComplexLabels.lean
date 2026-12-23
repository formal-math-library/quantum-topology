/-
Labels of domain walls in complex vector spaces.
-/
import Canon.DefectTQFT.Walls.WallBicategory
import Canon.Lemmas.DefectTQFT.Walls.CharacterLabels
import Canon.Lemmas.DefectTQFT.Walls.UnitPhase
import Canon.Lemmas.TensorCat.UnitBimoduleWalls
import Mathlib.Data.Complex.Basic

/-!
# Labels of walls in complex vector spaces

In finite-dimensional complex vector spaces with the trivial twist:

* `DefectTQFT.ComplexLabels.unitLabel`: the field labels the transparent wall.
* `DefectTQFT.ComplexLabels.pairsLabel`: the pairs label a wall between two phases of the field.
-/

noncomputable section

namespace DefectTQFT.ComplexLabels

open CategoryTheory MonoidalCategory MonObj ComonObj Frobenius TensorCat DomainWallModels
open scoped TensorProduct

/-- The pivotal structure of complex vector spaces with the trivial twist. -/
@[instance_reducible]
def pivotal : PivotalCategoryB (FGModuleCat.{0} ℂ) :=
  twistPivotal (Iso.refl _) isRibbon_refl_of_symmetric.1

attribute [local instance] pivotal

/-- A complex algebra with a symmetric form is a Δ-separable symmetric algebra if `μ (Δ 1) = 1`. -/
theorem isDeltaSeparableSymmetric_of (A : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    [Coalgebra ℂ A] [FrobeniusAlgebra ℂ A]
    (h1 : LinearMap.mul' ℂ A (CoalgebraStruct.comul (1 : A)) = 1)
    (h2 : ∀ a b : A, (CoalgebraStruct.counit (a * b) : ℂ) = CoalgebraStruct.counit (b * a)) :
    letI := FGModuleCat.frobeniusObj ℂ A
    IsDeltaSeparableSymmetric (FGModuleCat.of ℂ A) := by
  let _ := FGModuleCat.frobeniusObj ℂ A
  refine (CharacterLabels.isDeltaSeparableSymmetric_iff isRibbon_refl_of_symmetric _).2 ⟨?_, ?_⟩
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    change LinearMap.mul' ℂ A (CoalgebraStruct.comul a) = a
    rw [FrobeniusAlgebra.mul'_comul_eq_mul_left, h1, _root_.mul_one]
  · rw [SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing]
    simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
    exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a b => h2 b a))

/-- The space of pairs. -/
abbrev pairsObj : FGModuleCat.{0} ℂ := FGModuleCat.of ℂ (Fin 2 → ℂ)

/-- The pairs with the sum of the coordinates as counit. -/
abbrev pairsFrobenius : FrobeniusObj pairsObj := FGModuleCat.weightedFrobenius ℂ fun _ => 1

attribute [local instance] pairsFrobenius FrobeniusObj.instTensorUnit

/-- The pairs are Δ-separable symmetric. -/
theorem pairs_isDeltaSeparableSymmetric : IsDeltaSeparableSymmetric pairsObj := by
  let _ := weightedCoalgebra ℂ fun _ : Fin 2 => (1 : ℂˣ)
  have : FrobeniusAlgebra ℂ (Fin 2 → ℂ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine isDeltaSeparableSymmetric_of _ ?_ fun a b => by rw [_root_.mul_comm]
  change LinearMap.mul' ℂ (Fin 2 → ℂ) (copairingComul ℂ _ _ _ 1) = _
  rw [mul'_copairingComul_one]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The field labels the transparent wall. -/
def unitLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ)) where
  algebra := UnitBimoduleWalls.over (𝟙_ _)
  isDeltaSeparableSymmetric := Walls.unit_isDeltaSeparableSymmetric isRibbon_refl_of_symmetric

/-- The pairs label a wall between two phases of the field. -/
def pairsLabel : WallLabel (𝟙_ (FGModuleCat.{0} ℂ)) (𝟙_ (FGModuleCat.{0} ℂ)) where
  algebra := UnitBimoduleWalls.over pairsObj
  isDeltaSeparableSymmetric := pairs_isDeltaSeparableSymmetric

end DefectTQFT.ComplexLabels

end
