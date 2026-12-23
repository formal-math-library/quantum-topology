import Canon.CategoryTheory.Localization.HomotopicalCategory
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived

universe v v' u u'

open CategoryTheory HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {M : Type u} [Category.{v} M] [HomotopicalCategory M]
  {N : Type u'} [Category.{v'} N] [HomotopicalCategory N]

/-- A *(point-set) left derived functor* of a functor `F : M ⥤ N` between homotopical categories
is a homotopical functor `LF : M ⥤ N` (it sends weak equivalences to weak equivalences) […]

functor of `F`. Concretely, the functor `HoM ⥤ HoN` induced by `δ·LF`, together with
`fac.hom ≫ δλ`, is a right Kan extension of `δ·F` along `γ`. Here `γ` and `δ` are the
localizations of `M` and `N` at their weak equivalences.

Original citation: Riehl, Categorical Homotopy Theory, Definition 2.1.19.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.5 (with 2.4); Riehl, Homotopical categories, arXiv:1904.00886, Definition 4.1.2.
Catalogue: ht-def-left-derived-functor-3. -/
structure IsPointSetLeftDerivedFunctor (LF : M ⥤ N) {F : M ⥤ N} (ε : LF ⟶ F) : Prop where
  /-- `LF` is homotopical. -/
  homotopical : weakEquivalences M ≤ (weakEquivalences N).inverseImage LF
  /-- The induced functor on homotopy categories, with `δλ`, is a total left derived functor. -/
  isLeftDerivedFunctor :
    (Localization.lift (LF ⋙ (weakEquivalences N).Q)
      (fun _ _ f hf => (weakEquivalences N).Q_inverts _ (homotopical f hf))
      (weakEquivalences M).Q).IsLeftDerivedFunctor
      ((Localization.fac (LF ⋙ (weakEquivalences N).Q)
        (fun _ _ f hf => (weakEquivalences N).Q_inverts _ (homotopical f hf))
        (weakEquivalences M).Q).hom ≫ whiskerRight ε (weakEquivalences N).Q)
      (weakEquivalences M)

/-- A *(point-set) right derived functor* of a functor `F : M ⥤ N` between homotopical
categories is a homotopical functor `RF : M ⥤ N` with a natural transformation `ρ : F ⟶ RF`
such that `δρ : δ·F ⟹ δ·RF` is a total right derived functor of `F`. Concretely, the functor
`HoM ⥤ HoN` induced by `δ·RF`, together with `δρ ≫ fac.inv`, is a left Kan extension of `δ·F`
along `γ`. This is the dual of `Functor.IsPointSetLeftDerivedFunctor`.

Original citation: Riehl, Categorical Homotopy Theory, p. 20.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, dual
of Definition 2.5 (see remark after Definition 2.3); Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-right-derived-functor-2. -/
structure IsPointSetRightDerivedFunctor (RF : M ⥤ N) {F : M ⥤ N} (η : F ⟶ RF) : Prop where
  /-- `RF` is homotopical. -/
  homotopical : weakEquivalences M ≤ (weakEquivalences N).inverseImage RF
  /-- The induced functor on homotopy categories, with `δρ`, is a total right derived functor. -/
  isRightDerivedFunctor :
    (Localization.lift (RF ⋙ (weakEquivalences N).Q)
      (fun _ _ f hf => (weakEquivalences N).Q_inverts _ (homotopical f hf))
      (weakEquivalences M).Q).IsRightDerivedFunctor
      (whiskerRight η (weakEquivalences N).Q ≫
        (Localization.fac (RF ⋙ (weakEquivalences N).Q)
          (fun _ _ f hf => (weakEquivalences N).Q_inverts _ (homotopical f hf))
          (weakEquivalences M).Q).inv)
      (weakEquivalences M)

end CategoryTheory.Functor
