/-
The identity centered bimodule of the vector spaces as a product of two copies of itself.
-/
import Canon.Lemmas.BraidedDualizability.TensorFunctor
import Canon.Lemmas.PrTensor.ExternalProductRegular
import Canon.Lemmas.PrTensor.HCompositeScalar
import Canon.Lemmas.PrTensor.ProductCentering
import Canon.Lemmas.PrTensor.RegularProductLaws
import Canon.PrTensor.CentralProduct

/-!
# The vector spaces as a product of themselves, one and two levels up

Material for examples of products of 4-morphisms in the Morita 4-category of braided tensor
categories.

* `BraidedDualizability.regularCentralProduct PX`, `regularIdentityProduct PX`: a product of
  braided tensor categories is one of their regular central algebras and of the identity
  centered bimodules of these.
* `BraidedDualizability.vectIdentityProduct k`: the case of two copies of the vector spaces.
* `BraidedDualizability.isProductVia_unitSmul`: an invertible scalar presents the identity of
  a product of bimodule categories as the product of identities.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

section UnitSmul

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁}
  {N : BimodCatB A₂ B₂} {P : BimodCatB A B} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B}

/-- The identity isomorphisms present the identity functor of a product of bimodule categories
as the product of identity functors. -/
theorem isProductVia_refl (E : BimodCatB.ExternalProduct M N TA TB P) :
    BimodCatB.IsProductVia E E (𝟙 M) (𝟙 N) (𝟙 P) fun _ _ => Iso.refl _ := by
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp
  · intro a₁ a₂ m n
    simp
  · intro m n b₁ b₂
    simp

/-- An invertible scalar presents the identity functor of a product of bimodule categories
as the product of identity functors. -/
theorem isProductVia_unitSmul (E : BimodCatB.ExternalProduct M N TA TB P) (z : kˣ) :
    BimodCatB.IsProductVia E E (𝟙 M) (𝟙 N) (𝟙 P)
      fun _ _ => PrTensorLemmas.unitSmulIso z _ := by
  refine ⟨?_, ?_, ?_⟩
  · intro m m' n n' f g
    exact (PrTensorLemmas.comp_smul_id_eq (z : k) _).trans (by simp; rfl)
  · intro a₁ a₂ m n
    have h : 𝟙 _ ≫ (TA.functor.obj (a₁, a₂) ⊴ₗ ((z : k) • 𝟙 ((E.functor.obj m).obj n))) =
        ((z : k) • 𝟙 _) ≫ 𝟙 _ :=
      (BimodCatB.scalar P (z : k)).2.1 (TA.functor.obj (a₁, a₂)) ((E.functor.obj m).obj n)
    change (E.leftIso a₁ a₂ m n).hom ≫ 𝟙 _ ≫
        (TA.functor.obj (a₁, a₂) ⊴ₗ ((z : k) • 𝟙 ((E.functor.obj m).obj n))) =
      ((z : k) • 𝟙 ((E.functor.obj (a₁ ⊙ₗ m)).obj (a₂ ⊙ₗ n))) ≫
        (E.functor.map (𝟙 (a₁ ⊙ₗ m))).app (a₂ ⊙ₗ n) ≫
          (E.functor.obj (a₁ ⊙ₗ m)).map (𝟙 (a₂ ⊙ₗ n)) ≫ (E.leftIso a₁ a₂ m n).hom
    rw [h, Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp,
      Category.id_comp]
    exact PrTensorLemmas.comp_smul_id_eq (z : k) _
  · intro m n b₁ b₂
    have h : 𝟙 _ ≫ (((z : k) • 𝟙 ((E.functor.obj m).obj n)) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
        ((z : k) • 𝟙 _) ≫ 𝟙 _ :=
      (BimodCatB.scalar P (z : k)).2.2 ((E.functor.obj m).obj n) (TB.functor.obj (b₁, b₂))
    change (E.rightIso m n b₁ b₂).hom ≫ 𝟙 _ ≫
        (((z : k) • 𝟙 ((E.functor.obj m).obj n)) ⊵ᵣ TB.functor.obj (b₁, b₂)) =
      ((z : k) • 𝟙 ((E.functor.obj (m ⊙ᵣ b₁)).obj (n ⊙ᵣ b₂))) ≫
        (E.functor.map (𝟙 (m ⊙ᵣ b₁))).app (n ⊙ᵣ b₂) ≫
          (E.functor.obj (m ⊙ᵣ b₁)).map (𝟙 (n ⊙ᵣ b₂)) ≫ (E.rightIso m n b₁ b₂).hom
    rw [h, Category.comp_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp,
      Category.id_comp]
    exact PrTensorLemmas.comp_smul_id_eq (z : k) _

end UnitSmul

section Regular

variable {k : Type u} [Field k] {X X' XX : BrTensCat k} (PX : BrTensCat.Product X X' XX)

/-- A presentation of `XX` as a product of `X` and `X'` presents the regular central algebra
of `XX` as the product of those of `X` and `X'`. -/
noncomputable def regularCentralProduct :
    CentralAlg.Product (PrTensorLemmas.regularCentralAlg X)
      (PrTensorLemmas.regularCentralAlg X') PX PX (PrTensorLemmas.regularCentralAlg XX) where
  toProduct := PrTensorLemmas.regularProduct PX
  centralIso := PrTensorLemmas.regularCentralIso PX
  centralIso_naturality := PrTensorLemmas.regularCentralIso_naturality PX
  centralIso_tensor := PrTensorLemmas.regularCentralIso_tensor PX
  centralIso_unit := PrTensorLemmas.regularCentralIso_unit PX
  centralIso_halfBraiding := PrTensorLemmas.regularCentralIso_halfBraiding PX

/-- The same presentation presents the identity centered bimodule of `XX` as the product of
those of `X` and `X'`. -/
noncomputable def regularIdentityProduct :
    CenteredBimod.Product
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg X))
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg X'))
      (regularCentralProduct PX) (regularCentralProduct PX)
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg XX)) where
  toExternalProduct := BimodCatB.ExternalProduct.regular (regularCentralProduct PX).toProduct
  centering_eq p p' m m' :=
    PrTensorLemmas.eq_of_whiskerRight_hom_comp_eq (regularCentralProduct PX).toProduct.functor
      (a := (MonoidalCategory.tensorObj
          ((PrTensorLemmas.regularCentralAlg X).functor.obj p).1 m,
        MonoidalCategory.tensorObj
          ((PrTensorLemmas.regularCentralAlg X').functor.obj p').1 m'))
      (b := (MonoidalCategory.tensorObj m
          ((PrTensorLemmas.regularCentralAlg X).functor.obj p).1,
        MonoidalCategory.tensorObj m'
          ((PrTensorLemmas.regularCentralAlg X').functor.obj p').1))
      ((regularCentralProduct PX).centralIso p p') _ _ _ _ _
      ((regularCentralProduct PX).centralIso_halfBraiding p p' m m')

end Regular

variable (k : Type u) [Field k]

/-- The identity centered bimodule of the vector spaces as the product of two copies of
itself, through the tensor product of vector spaces. -/
noncomputable def vectIdentityProduct :
    CenteredBimod.Product
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
      (regularCentralProduct (vectTensorProduct k)) (regularCentralProduct (vectTensorProduct k))
      (CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k))) :=
  regularIdentityProduct (vectTensorProduct k)

end BraidedDualizability
