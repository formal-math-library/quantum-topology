/-
Two algebras mapped centrally into a third act on it compatibly with the product.
-/
import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Actions through central morphisms

A morphism `a : A ⟶ F` of algebras is central with `A` over `F` when `a(x) f = f a(x)` after
moving `A` over `F`; likewise `b : B ⟶ F` with `B` under.  Multiplication by the images then makes
`F` an `A`–`B`-bimodule whose actions commute with the product.

* `DefectTQFT.centralBimodule`: the bimodule of two morphisms of algebras.
* `DefectTQFT.centralLeft_mul`, `centralLeft_mul_braiding`, `centralRight_mul`,
  `centralRight_mul_braiding`: compatibility with the product.
* `DefectTQFT.centralLeft_one`, `centralRight_one`: the morphisms are the actions on the unit.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B F : C}

section Algebras

variable [MonObj A] [MonObj B] [MonObj F]

/-- An algebra as a bimodule over two algebras mapped to it, multiplying by their images. -/
def centralBimodule (a : A ⟶ F) (b : B ⟶ F) [IsMonHom a] [IsMonHom b] :
    BimoduleStructure A B F where
  actLeft := a ▷ F ≫ μ[F]
  actRight := F ◁ b ≫ μ[F]
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, MonObj.one_mul]
  mul_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, MonObj.mul_assoc,
      tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
    rw [associator_naturality_left_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, MonObj.mul_one]
  actRight_mul := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom, tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
      associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]
  actLeft_actRight := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, MonObj.mul_assoc, associator_naturality_right_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]

end Algebras

section Product

variable [MonObj F]

/-- Acting on a product through `a` is acting on the first factor. -/
theorem centralLeft_mul (a : A ⟶ F) :
    A ◁ μ[F] ≫ a ▷ F ≫ μ[F] = (α_ A F F).inv ≫ (a ▷ F ≫ μ[F]) ▷ F ≫ μ[F] := by
  rw [comp_whiskerRight_assoc, MonObj.mul_assoc, whisker_exchange_assoc,
    associator_naturality_left_assoc, Iso.inv_hom_id_assoc]

/-- Acting on a product through `b` is acting on the second factor. -/
theorem centralRight_mul (b : B ⟶ F) :
    μ[F] ▷ B ≫ F ◁ b ≫ μ[F] = (α_ F F B).hom ≫ F ◁ (F ◁ b ≫ μ[F]) ≫ μ[F] := by
  rw [← whisker_exchange_assoc, MonObj.mul_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_right_assoc]

/-- The action through `a` on the unit is `a`. -/
theorem centralLeft_one (a : A ⟶ F) :
    (ρ_ A).inv ≫ A ◁ η[F] ≫ a ▷ F ≫ μ[F] = a := by
  rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The action through `b` on the unit is `b`. -/
theorem centralRight_one (b : B ⟶ F) :
    (λ_ B).inv ≫ η[F] ▷ B ≫ F ◁ b ≫ μ[F] = b := by
  rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

variable [BraidedCategory C]

/-- A morphism central with `A` over `F` lets `A` act on the first factor after passing over. -/
theorem centralLeft_mul_braiding (a : A ⟶ F)
    (ha : (β_ A F).hom ≫ F ◁ a ≫ μ[F] = a ▷ F ≫ μ[F]) :
    (a ▷ F ≫ μ[F]) ▷ F ≫ μ[F] =
      (β_ A F).hom ▷ F ≫ (α_ F A F).hom ≫ F ◁ (a ▷ F ≫ μ[F]) ≫ μ[F] := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
    ← MonObj.mul_assoc]
  simp only [← comp_whiskerRight_assoc, ha]

/-- A morphism central with `B` under `F` lets `B` act on the second factor after passing under. -/
theorem centralRight_mul_braiding (b : B ⟶ F)
    (hb : (β_ F B).hom ≫ b ▷ F ≫ μ[F] = F ◁ b ≫ μ[F]) :
    (F ◁ b ≫ μ[F]) ▷ F ≫ μ[F] =
      (α_ F B F).hom ≫ F ◁ ((β_ F B).inv ≫ F ◁ b ≫ μ[F]) ≫ μ[F] := by
  rw [← hb, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, ← MonObj.mul_assoc, hb, comp_whiskerRight_assoc]

end Product

end DefectTQFT
