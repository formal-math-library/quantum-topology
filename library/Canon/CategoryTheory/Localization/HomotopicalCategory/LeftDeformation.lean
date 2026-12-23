import Canon.CategoryTheory.Localization.HomotopicalCategory
import Mathlib.CategoryTheory.ObjectProperty.Basic

universe v v' u u'

open CategoryTheory MorphismProperty

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [HomotopicalCategory C]

/-- A *left deformation* of a homotopical category `C` is an endofunctor `Q : C ⥤ C` together
with a natural weak equivalence `q : Q ⟶ 𝟭 C`, i.e. a natural transformation *to* the identity
each of whose components is a weak equivalence.

Original citation: Riehl, Categorical Homotopy Theory, Definition 2.2.1.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.1.5; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 3.1.
Catalogue: ht-def-left-deformation. -/
structure LeftDeformation where
  /-- The endofunctor `Q`. -/
  functor : C ⥤ C
  /-- The natural transformation `q : Q ⟹ 1`. -/
  ι : functor ⟶ 𝟭 C
  weakEquivalence_ι_app (X : C) : weakEquivalences C (ι.app X)

variable {C}

/-- Given a left deformation `(Q, q)` of `C`, an object property `P` (the full subcategory
`P.FullSubcategory`) is a *subcategory of cofibrant objects* for it if it contains the image of
`Q`: every `Q X` satisfies `P`. It need not be the image itself, nor maximal, nor replete.

Original citation: Riehl, Categorical Homotopy Theory, Remark 2.2.2.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1.
Catalogue: ht-def-cofibrant-objects. -/
def LeftDeformation.IsCofibrantObjects (Q : LeftDeformation C) (P : ObjectProperty C) : Prop :=
  ∀ X : C, P (Q.functor.obj X)

variable {D : Type u'} [Category.{v'} D] [HomotopicalCategory D]

/-- A *left deformation for* a functor `F : C ⥤ D` between homotopical categories is a left
deformation `(Q, q)` of `C` together with a subcategory of cofibrant objects `C_Q` for it on
which `F` is homotopical: `F` sends weak equivalences between objects of `C_Q` to weak
equivalences of `D`.

Original citation: Riehl, Categorical Homotopy Theory, Definition 2.2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1.
Catalogue: ht-def-left-deformable-functor. -/
structure _root_.CategoryTheory.Functor.LeftDeformation (F : C ⥤ D) where
  /-- The left deformation `(Q, q)` of the source. -/
  deformation : HomotopicalAlgebra.LeftDeformation C
  /-- The subcategory of cofibrant objects `C_Q`. -/
  cofibrantObjects : ObjectProperty C
  isCofibrantObjects : deformation.IsCofibrantObjects cofibrantObjects
  map_weakEquivalence {X Y : C} (f : X ⟶ Y) (hX : cofibrantObjects X) (hY : cofibrantObjects Y)
    (hf : weakEquivalences C f) : weakEquivalences D (F.map f)

/-- A functor `F : C ⥤ D` is *left deformable* if it admits a left
deformation in the sense of `Functor.LeftDeformation`.

Original citation: Riehl, Categorical Homotopy Theory, Definition 2.2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 3.1.
Catalogue: ht-def-left-deformable-functor. -/
def _root_.CategoryTheory.Functor.IsLeftDeformable (F : C ⥤ D) : Prop :=
  Nonempty F.LeftDeformation

end HomotopicalAlgebra
