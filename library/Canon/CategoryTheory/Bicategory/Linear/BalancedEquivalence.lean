/-
Balanced equivalences to the category made by the image of a balanced pseudomonoid.
-/
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory

/-!
# Balanced equivalences to the category of an image

For a symmetric monoidal homomorphism `Z` to finite semisimple linear categories and a balanced
pseudomonoid `P` of its source, the image of `P` makes a balanced braided monoidal category of
`Z P`.  This file says when a given equivalence is one of balanced braided monoidal categories.

## Main definition

* `DeligneSymMonBicat.IsBalancedEquivalenceOfImage V Z P θ E`: the equivalence `E` is balanced
  braided monoidal for the image of `P`.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory MonoidalCategory

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k) {M : SymMonBicat.{w₁, v₁, u₁}}
  (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat) (P : BalancedPseudomonoid M)

/-- The equivalence `E` from the category `C` to `Z A`, where `A` is the carrier of `P`, is an
*equivalence of balanced braided monoidal categories* for the structure that the image of `P`
gives to `Z A`: `θ` is a twist of the braided category `C`, the functor of `E` is `k`-linear
braided monoidal (`IsBraidedEquivalenceOfImage`), and it carries `θ_X` to the component at `E X`
of the image of the twist of `P`.  The category `C` with `θ` is the balanced category of the
image when some equivalence is one.

See more: bdsv-modular-categories-bordism p.45
Convention: a braided monoidal equivalence that preserves the twist, with the category of an image as target, whose monoidal structure is not built but named by the cells. -/
def IsBalancedEquivalenceOfImage {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (E : C ≌ V.imageObj Z P.carrier) : Prop :=
  TensorCat.IsTwist θ ∧ V.IsBraidedEquivalenceOfImage Z P E ∧
    ∀ X : C, E.functor.map (θ.hom.app X) =
      (appIso (C := V.imageObj Z P.carrier) (D := V.imageObj Z P.carrier)
        (Z.mapTwist P.twist) (E.functor.obj X)).hom

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
