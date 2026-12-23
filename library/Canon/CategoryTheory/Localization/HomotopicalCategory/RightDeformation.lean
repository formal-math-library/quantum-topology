import Canon.CategoryTheory.Localization.HomotopicalCategory
import Mathlib.CategoryTheory.ObjectProperty.Basic

universe v u

open CategoryTheory

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [HomotopicalCategory C]

/-- A *right deformation* of a homotopical category `C` is an endofunctor `R : C ⥤ C` together
with a natural weak equivalence `r : 𝟭 C ⟶ R`, i.e. a natural transformation *from* the identity
each of whose components is a weak equivalence (fibrant replacement).
Original citation: Riehl, Categorical Homotopy Theory, p. 20.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definition 8.1(iv); Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 4.1.6;
Malkiewich, Spectra and stable homotopy theory, Definition 5.2.17.
Catalogue: ht-def-right-deformation. -/
structure RightDeformation where
  /-- The endofunctor `R`. -/
  functor : C ⥤ C
  /-- The natural transformation `r : 1 ⟹ R`. -/
  ι : 𝟭 C ⟶ functor
  weakEquivalence_ι_app (X : C) : weakEquivalences C (ι.app X)

variable {C}

/-- Given a right deformation `(R, r)` of `C`, an object property `P` (the full subcategory
`P.FullSubcategory`) is a *subcategory of fibrant objects* for it if it contains the image of
`R`: every `R X` satisfies `P`. It need not be the image itself, nor maximal, nor replete.
Original citation: Riehl, Categorical Homotopy Theory, p. 20.
See more: Shulman, Comparing composites of left and right derived functors, arXiv:0706.2868,
Definition 8.1(ii),(iv); Remark 8.14.
Catalogue: ht-def-fibrant-objects. -/
def RightDeformation.IsFibrantObjects (R : RightDeformation C) (P : ObjectProperty C) : Prop :=
  ∀ X : C, P (R.functor.obj X)

end HomotopicalAlgebra
