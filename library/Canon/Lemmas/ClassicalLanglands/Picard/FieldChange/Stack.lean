import Canon.ClassicalLanglands.Picard.Prestack
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.InverseImage
import Canon.Lemmas.ClassicalLanglands.Picard.FieldChange.Product
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictFieldMap

/-!
# The Picard stack after a change of the base ring

Let `K` be an algebra over `k` and `X` a scheme over `k`.  The line bundles on the products of `X_K`
with spectra over `K` are those on the products of `X` over `k`, so the Picard stack of `X_K` is the
restriction of that of `X` to algebras over `K`.

## Main definitions

* `ClassicalLanglands.picardFieldChange K X`: the morphism from the Picard stack of `X_K` to the
  restriction of that of `X`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.LineBundleTensor
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open CommAlgCat (restrictScalarsAlgebraMap)

noncomputable section

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (X : Over (Spec (CommRingCat.of k)))

/-- The isomorphism of products with the spectrum of an algebra over `K`, as a map of values of
functors. -/
def productChange (A : CommAlgCat.{u} K) : (tensorLeft X ⋙ Over.forget _).obj
      ((algSpec (CommRingCat.of k)).rightOp.obj ((restrictScalarsAlgebraMap k K).obj A)).unop ⟶
    (tensorLeft (fieldChange K X) ⋙ Over.forget _).obj
      ((algSpec (CommRingCat.of K)).rightOp.obj A).unop :=
  (productFieldChange K X A).hom

theorem productChange_naturality (A B : CommAlgCat.{u} K) (f : A ⟶ B) :
    productChange K X B ≫ baseMap (F := tensorLeft (fieldChange K X) ⋙ Over.forget _)
        (H := (algSpec (CommRingCat.of K)).rightOp) f =
      baseMap (F := tensorLeft X ⋙ Over.forget _) (H := (algSpec (CommRingCat.of k)).rightOp)
        ((restrictScalarsAlgebraMap k K).map f) ≫ productChange K X A :=
  productFieldChange_naturality K X f

/-- The line bundles on the products with `X_K` over `K`, as line bundles on those with `X`. -/
private def linePoints : Pseudofunctor.Grothendieck (points
      (tensorLeft (fieldChange K X) ⋙ Over.forget _) (algSpec (CommRingCat.of K)).rightOp) ⥤
    Pseudofunctor.Grothendieck (points (tensorLeft X ⋙ Over.forget _)
      (algSpec (CommRingCat.of k)).rightOp) :=
  changePoints (productChange K X) (productChange_naturality K X)

/-- The points of the Picard stack of `X_K` as points of that of `X`: a line bundle on the product
of `X_K` and the spectrum of `A` over `K` goes to its inverse image on the product over `k`. -/
def picardFieldPoints : Pseudofunctor.Grothendieck (picardPoints (fieldChange K X)) ⥤
    Pseudofunctor.Grothendieck (picardPoints X) :=
  linePoints K X

theorem picardFieldPoints_comp_forget :
    picardFieldPoints K X ⋙ Pseudofunctor.Grothendieck.forget (picardPoints X) =
      Pseudofunctor.Grothendieck.forget (picardPoints (fieldChange K X)) ⋙
        restrictScalarsAlgebraMap k K :=
  rfl

/-- **The Picard stack of `X_K`** as the restriction of that of `X` to algebras over `K`. -/
def picardFieldChange : (picardPrestack (fieldChange K X)).toBasedCategory ⥤ᵇ
    ((picardPrestack X).restrictField K).toBasedCategory :=
  toRestrictField (Y := picardPrestack (fieldChange K X)) (V := picardPrestack X)
    (picardFieldPoints K X) (picardFieldPoints_comp_forget K X)

end ClassicalLanglands

end
