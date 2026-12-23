import Canon.Lemmas.Center.Biproduct
import Mathlib.Data.Fintype.BigOperators

/-!
# Direct sums of two objects of the Drinfeld centre

Two objects of the Drinfeld centre of a monoidal preadditive category with additive tensor
product have a direct sum in the centre as soon as the underlying objects have a direct sum:
`CenterBiproduct.exists_center_biprod` states this for Mathlib's `CategoryTheory.Center`, with
the inclusions and projections as morphisms of the centre and the equations of a direct sum
between them.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CenterBiproduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- Two objects `y₁`, `y₂` of the Drinfeld centre have a direct sum in the centre when `C` has
finite direct sums: an object `y` of the centre with inclusions `i₁`, `i₂` and projections
`p₁`, `p₂`, morphisms of the centre, such that on the underlying objects `i₁ ≫ p₁ = 𝟙`,
`i₂ ≫ p₂ = 𝟙` and `p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙`. -/
theorem exists_center_biprod [HasFiniteBiproducts C] (y₁ y₂ : Center C) :
    ∃ (y : Center C) (i₁ : y₁ ⟶ y) (i₂ : y₂ ⟶ y) (p₁ : y ⟶ y₁) (p₂ : y ⟶ y₂),
      i₁.f ≫ p₁.f = 𝟙 y₁.1 ∧ i₂.f ≫ p₂.f = 𝟙 y₂.1 ∧ p₁.f ≫ i₁.f + p₂.f ≫ i₂.f = 𝟙 y.1 := by
  let F : Bool → TensorCat.DrinfeldCenter C := fun j => cond j y₁ y₂
  let b : Bicone fun j => (TensorCat.DrinfeldCenter.forget C).obj (F j) := biproduct.bicone _
  have hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt := biproduct.total
  refine ⟨pt F b hb, ι F b hb true, ι F b hb false, π F b hb true, π F b hb false,
    bicone_ι_π_self b true, bicone_ι_π_self b false, ?_⟩
  rw [Fintype.sum_bool] at hb
  exact hb

end CenterBiproduct
