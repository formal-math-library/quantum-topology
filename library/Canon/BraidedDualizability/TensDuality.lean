/-
Dual objects in the Morita 3-category of tensor categories in the presentable setting.
-/
import Canon.BraidedDualizability.Product
import Canon.PrTensor.ExternalProduct
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Duals of tensor categories

The Morita 3-category `Tens` of Brochier, Jordan and Snyder has tensor categories in the
presentable setting as objects, bimodule categories as 1-morphisms, cocontinuous bimodule
functors as 2-morphisms and bimodule transformations as 3-morphisms. Its 1-morphisms compose
by the relative Deligne–Kelly product, its monoidal product is the Deligne–Kelly product and
its unit object is the category of vector spaces.

* `BraidedDualizability.TensDuality C D`: an evaluation and a coevaluation that exhibit `D`
  as a dual of `C` in `Tens`. The object `C` is 1-dualizable when such a `D` exists.

Products and composites enter through their presentations `PrTensor.TensCat.Product`,
`PrTensor.BimodCatB.ExternalProduct` and `PrTensor.BimodCatB.Composite`; an equivalence of
1-morphisms is an equivalence in `PrTensor.BimodCatB.bicategory`.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k]

/-- A duality between tensor categories `C` and `D` in the presentable setting, exhibiting
`D` as a dual of `C` in the symmetric monoidal Morita 3-category `Tens`. It consists of
products `C ⊠ D` and `D ⊠ C`, an evaluation, which is a bimodule category from `C ⊠ D` to
`Vect`, and a coevaluation, which is a bimodule category from `Vect` to `D ⊠ C`, such that
both zigzags are identities in the homotopy category:
* the composite of `id_C ⊠ coev : C ⊠ Vect → C ⊠ (D ⊠ C)` with
  `ev ⊠ id_C : (C ⊠ D) ⊠ C → Vect ⊠ C` is equivalent to `C` as a `C`–`C`-bimodule category;
* the composite of `coev ⊠ id_D : Vect ⊠ D → (D ⊠ C) ⊠ D` with
  `id_D ⊠ ev : D ⊠ (C ⊠ D) → D ⊠ Vect` is equivalent to `D` as a `D`–`D`-bimodule category.

The two bracketings of a triple product are identified by an associativity constraint, and
`C ⊠ Vect`, `Vect ⊠ C` by the unit constraints with `C`.

Convention: duals are those of the homotopy category of `Tens`, so the two equivalences carry no coherence; a dual is asked on one side, the product being symmetric; identities, products and composites are the bimodule categories so presented.

See more: brochier-jordan-snyder-dualizability p.24
See more: brochier-jordan-snyder-dualizability p.57
See more: dsps-dualizable-tensor-categories p.21 -/
structure TensDuality (C D : TensCat k) where
  /-- The product `C ⊠ D`. -/
  prod : TensCat k
  /-- `prod` is presented as the Deligne–Kelly product of `C` and `D`. -/
  prodPresentation : TensCat.Product C D prod
  /-- The product `D ⊠ C`. -/
  prod' : TensCat k
  /-- `prod'` is presented as the Deligne–Kelly product of `D` and `C`. -/
  prodPresentation' : TensCat.Product D C prod'
  /-- The evaluation, a 1-morphism from `C ⊠ D` to the unit object. -/
  ev : BimodCatB prod (BrTensCat.vect k).toTensCat
  /-- The coevaluation, a 1-morphism from the unit object to `D ⊠ C`. -/
  coev : BimodCatB (BrTensCat.vect k).toTensCat prod'
  /-- The zigzag `(ev ⊠ id_C) ∘ (id_C ⊠ coev) ≃ id_C`. -/
  zigzag : ∃ (W : TensCat k) (T : TensCat.Product C prod' W) (T' : TensCat.Product prod C W)
      (U : TensCat.Product C (BrTensCat.vect k).toTensCat C)
      (U' : TensCat.Product (BrTensCat.vect k).toTensCat C C)
      (I : BimodCatB C W) (J : BimodCatB W C) (Z : BimodCatB C C),
    IsAssociatedProduct prodPresentation.functor prodPresentation'.functor T.functor T'.functor ∧
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular C) coev U T I) ∧
          Nonempty (BimodCatB.ExternalProduct ev (BimodCatB.regular C) T' U' J) ∧
            Nonempty (BimodCatB.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatB.regular C))
  /-- The zigzag `(id_D ⊠ ev) ∘ (coev ⊠ id_D) ≃ id_D`. -/
  zigzag' : ∃ (W : TensCat k) (T : TensCat.Product D prod W) (T' : TensCat.Product prod' D W)
      (U : TensCat.Product D (BrTensCat.vect k).toTensCat D)
      (U' : TensCat.Product (BrTensCat.vect k).toTensCat D D)
      (I : BimodCatB D W) (J : BimodCatB W D) (Z : BimodCatB D D),
    IsAssociatedProduct prodPresentation'.functor prodPresentation.functor T.functor T'.functor ∧
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (BimodCatB.ExternalProduct coev (BimodCatB.regular D) U' T' I) ∧
          Nonempty (BimodCatB.ExternalProduct (BimodCatB.regular D) ev T U J) ∧
            Nonempty (BimodCatB.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatB.regular D))

end BraidedDualizability
