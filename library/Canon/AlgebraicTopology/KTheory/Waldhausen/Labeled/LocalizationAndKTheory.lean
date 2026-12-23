import Canon.AlgebraicTopology.KTheory.Waldhausen.Labeled

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace SSet

/-- A localization `C ⟶ wC⁻¹C` of `C` at its labeled edges.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.18.
Catalogue: ht-not-comparison-morphism-from-a-virtual-waldhausen-category-to-it. -/
structure LabeledLocalization (C : LabeledWaldhausenQCat.{u}) where
  /-- `wC⁻¹C` -/
  target : SSet.{u}
  /-- the canonical functor `C ⟶ wC⁻¹C` -/
  loc : C.carrier ⟶ target
  isLocalization : IsLocalizationAt C.labeled.mem loc

/-- `γ_{(C,wC)} : B(C, wC) ⟶ wC⁻¹C` on the fibre over `m`: `X ↦ X₀`, then `C ⟶ wC⁻¹C`; the
realization `|·|_{NΔᵒᵖ}` of these components is not constructed here.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 9.18.
Catalogue: ht-not-comparison-morphism-from-a-virtual-waldhausen-category-to-it. -/
def LabeledLocalization.comparison {C : LabeledWaldhausenQCat.{u}} (L : LabeledLocalization C)
    (m : SimplexCategoryᵒᵖ) : ((labeledB C).obj m : SSet.{u}) ⟶ L.target :=
  sectionEval C m ≫ L.loc

/-- `K(C, wC) = K(B(C, wC))`: loops on the realization of `(m, n) ↦ ιS_n(B_m(C, wC), B†)`, the
levels `S_n(B_m)` as data identified with `waldhausenS` and natural in `m` by restriction.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 10.8.
Catalogue: ht-def-k-theory-space-of-a-labeled-waldhausen-category. -/
structure LabeledKTheory (C : LabeledWaldhausenQCat.{u}) where
  /-- the bisimplicial ∞-category `(m, n) ↦ S_n(B_m(C, wC))` -/
  levels : SimplexCategoryᵒᵖ ⥤ SimplicialObject SSet.{u}
  iso (m : SimplexCategoryᵒᵖ) :
    levels.obj m ≅ waldhausenS ((labeledB C).obj m) (labeledIngressive C m)
  iso_naturality ⦃m k : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ k) (n : SimplexCategoryᵒᵖ) :
    (levels.map θ).app n ≫ (iso k).hom.app n ≫ Subcomplex.ι _ ≫ Subcomplex.ι _ =
      (iso m).hom.app n ≫ Subcomplex.ι _ ≫ Subcomplex.ι _ ≫ (ihom _).map ((labeledB C).map θ)

/-- The space `K(C, wC)`, loops at `x`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 10.8.
Catalogue: ht-def-k-theory-space-of-a-labeled-waldhausen-category. -/
abbrev LabeledKTheory.space {C : LabeledWaldhausenQCat.{u}} (L : LabeledKTheory C)
    (x : toTop.obj (realizationH (Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj
      (L.levels ⋙ (Functor.whiskeringRight _ _ _).obj coreFunctor)))) : Type u :=
  LoopSpace (toTop.obj (realizationH (Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj
    (L.levels ⋙ (Functor.whiskeringRight _ _ _).obj coreFunctor)))) x

end SSet
