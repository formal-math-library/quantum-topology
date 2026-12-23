/-
The tensor product of a braided monoidal category as a product of the category with itself:
associativity and units; the vector spaces as their own product.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.PrTensor.VectProduct
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The tensor product as an associated product with units

* `BraidedDualizability.isAssociatedProduct_tensor`,
  `BraidedDualizability.isRightUnitProduct_tensor`,
  `BraidedDualizability.isLeftUnitProduct_tensor`: on a braided monoidal category the tensor
  product is associated to itself through the associator and is a right and a left unit
  constraint through the unitors.
* `BraidedDualizability.vectTensorProduct k`: the braided tensor category of vector spaces as
  the product of itself with itself.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory Functor.LaxMonoidal PrTensor

universe u

section Tensor

variable (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The tensor product of a braided monoidal category is associated to itself. -/
theorem isAssociatedProduct_tensor :
    IsAssociatedProduct (tensor C) (tensor C) (tensor C) (tensor C) :=
  ⟨fun a b c => (α_ a b c).symm,
    fun f g h => associator_inv_naturality f g h,
    fun a a' b b' c c' => by
      change tensorμ a (b ⊗ c) a' (b' ⊗ c') ≫ (𝟙 (a ⊗ a') ⊗ₘ tensorμ b c b' c') ≫
          (α_ (a ⊗ a') (b ⊗ b') (c ⊗ c')).inv =
        ((α_ a b c).inv ⊗ₘ (α_ a' b' c').inv) ≫
          tensorμ (a ⊗ b) c (a' ⊗ b') c' ≫ (tensorμ a b a' b' ⊗ₘ 𝟙 (c ⊗ c'))
      rw [id_tensorHom, tensorHom_id]
      rw [← cancel_mono (α_ (a ⊗ a') (b ⊗ b') (c ⊗ c')).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [associator_monoidal a b c a' b' c']
      simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
        Category.id_comp],
    by
      change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
          (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv =
        (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C))
      simp [id_tensorHom, tensorHom_id, unitors_inv_equal]⟩

/-- The tensor product of a braided monoidal category is a right unit constraint. -/
theorem isRightUnitProduct_tensor : IsRightUnitProduct (tensor C) :=
  ⟨fun c => ρ_ c,
    fun f => by
      change (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
      rw [tensorHom_id]
      exact rightUnitor_naturality f,
    fun c c' => by
      change tensorμ c (𝟙_ C) c' (𝟙_ C) ≫ (𝟙 (c ⊗ c') ⊗ₘ (λ_ (𝟙_ C)).hom) ≫
        (ρ_ (c ⊗ c')).hom = (ρ_ c).hom ⊗ₘ (ρ_ c').hom
      rw [id_tensorHom]
      exact (rightUnitor_monoidal c c').symm,
    by
      change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
      rw [← unitors_equal]
      exact Iso.inv_hom_id _⟩

/-- The tensor product of a braided monoidal category is a left unit constraint. -/
theorem isLeftUnitProduct_tensor : IsLeftUnitProduct (tensor C) :=
  ⟨fun c => λ_ c,
    fun f => by
      change (𝟙 (𝟙_ C) ⊗ₘ f) ≫ _ = _
      rw [id_tensorHom]
      exact leftUnitor_naturality f,
    fun c c' => by
      change tensorμ (𝟙_ C) c (𝟙_ C) c' ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (c ⊗ c')) ≫
        (λ_ (c ⊗ c')).hom = (λ_ c).hom ⊗ₘ (λ_ c').hom
      rw [tensorHom_id]
      exact (leftUnitor_monoidal c c').symm,
    Iso.inv_hom_id _⟩

end Tensor

/-- The braided tensor category of vector spaces as the product of itself with itself,
through the tensor product. -/
noncomputable def vectTensorProduct (k : Type u) [Field k] :
    BrTensCat.Product (BrTensCat.vect k) (BrTensCat.vect k) (BrTensCat.vect k) where
  functor := tensor (ModuleCat.{u} k)
  monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
  isProdBraided := (TensorCat.tensor_braiding_iff (C := ModuleCat.{u} k)).2
    fun X Y => SymmetricCategory.symmetry X Y
  isDeligneKellyProduct := PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat k

end BraidedDualizability
