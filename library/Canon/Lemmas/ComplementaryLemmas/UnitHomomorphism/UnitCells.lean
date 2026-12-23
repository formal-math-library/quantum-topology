/-
The unit cells of a monoidal homomorphism with a given unit comparison.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit

/-!
# Unit cells for a given unit comparison

A homomorphism between monoidal bicategories with a comparison of tensor products and natural
associativity cells that satisfy (HTA1) has unit cells for each unit comparison for which there is a
right unit cell at the unit.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitHomomorphism

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

/-- Unit cells for a unit comparison with a right unit cell at the unit. -/
theorem exists_unitCells {F : M ⥤ᵖ M'}
    (χ : Bicategory.Equivalence ((F.prod F).comp MB'.tensor) (MB.tensor.comp F))
    (ω : ∀ x y z,
      AssocCell (S := MB.toTensorAssociator) (S' := MB'.toTensorAssociator) χ.hom x y z)
    (hω : AssocCellNatural χ.hom ω) (h : HTA1 χ.hom ω MB.pentagonator MB'.pentagonator)
    (ι : Bicategory.Equivalence MB'.tensorUnit.unit (F.obj MB.tensorUnit.unit))
    (δ₀ : RightUnitCell (U := MB.tensorUnit) (U' := MB'.tensorUnit) χ.hom ι.hom
      MB.tensorUnit.unit) :
    ∃ (γ : ∀ x, LeftUnitCell χ.hom ι.hom x) (δ : ∀ x, RightUnitCell χ.hom ι.hom x),
      LeftUnitCellNatural χ.hom ι.hom γ ∧ RightUnitCellNatural χ.hom ι.hom δ ∧
      HTA2 χ.hom ι.hom ω γ δ MB.twoUnitors MB'.twoUnitors := by
  have hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ.hom A B) := fun A B =>
    (TensorComparison.isEquivalence_app χ (A, B)).1
  have hι : Bicategory.IsEquivalence ι.hom := ⟨_, ⟨ι.unit⟩, ⟨ι.counit⟩⟩
  obtain ⟨γ, hγ, tγ⟩ := exists_leftUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω δ₀
  obtain ⟨δ, hδ, tδ⟩ := exists_rightUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω
    (γ MB.tensorUnit.unit) (hγ (𝟙 _))
  obtain rfl : δ MB.tensorUnit.unit = δ₀ := MiddleTriangle.unique hχ _ _ hι (tδ _) (tγ _)
  let H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit :=
    { toPseudofunctor := F
      χ := χ
      ι := ι
      ω := ω
      ω_naturality := hω
      γ := γ
      γ_naturality := hγ
      δ := δ
      δ_naturality := hδ }
  exact ⟨γ, δ, hγ, hδ, H.hta2_of_middleOver (MonoidalHomomorphismData.middleOver_id h
    (fun B => MonoidalHomomorphismData.middleOver_of_triangle (H := H) hχ (tγ B))
    fun A => MonoidalHomomorphismData.middleOver_of_triangle (H := H) hχ (tδ A))⟩

end ComplementaryLemmas.UnitHomomorphism
