import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# The tensor product of two pseudonatural transformations

Two pseudonatural transformations `σ` and `τ` between homomorphisms to a bicategory with a tensor
product have a tensor product, the value of the tensor homomorphism at the pair.  Its naturality
squares are the tensor products `tensorNat` of those of `σ` and `τ`.

## Main definitions

* `Checks.TensorTransformation.prod σ τ`: the pair of two transformations.

## Main results

* `Checks.TensorTransformation.naturality_tensor`: the naturality squares of the tensor product.
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Checks.TensorTransformation

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {M : Type u} [Bicategory.{w, v} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

/-- The pair of two pseudonatural transformations, between the products of the homomorphisms. -/
def prod {F F' : A ⥤ᵖ M} {G G' : B ⥤ᵖ N} (σ : F ⟶ F') (τ : G ⟶ G') :
    F.prod G ⟶ F'.prod G' where
  app X := σ.app X.1 ×ₘ τ.app X.2
  naturality f := Iso.prod (σ.naturality f.1) (τ.naturality f.2)
  naturality_naturality η :=
    Prod.ext (σ.naturality_naturality η.1) (τ.naturality_naturality η.2)
  naturality_id X := Prod.ext (σ.naturality_id X.1) (τ.naturality_id X.2)
  naturality_comp f g := Prod.ext (σ.naturality_comp f.1 g.1) (τ.naturality_comp f.2 g.2)

/-- The naturality square of the tensor product of two pseudonatural transformations at a pair of
1-morphisms is the tensor product of their naturality squares. -/
theorem naturality_tensor (S : TensorAssociator M) {F F' : A ⥤ᵖ M} {G G' : B ⥤ᵖ M} (σ : F ⟶ F')
    (τ : G ⟶ G') {X X' : A} {Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (Pseudofunctor.StrongTrans.postWhisker (prod σ τ) S.tensor).naturality (f ×ₘ g) =
      S.tensorNat (σ.naturality f) (τ.naturality g) :=
  rfl

end Checks.TensorTransformation
