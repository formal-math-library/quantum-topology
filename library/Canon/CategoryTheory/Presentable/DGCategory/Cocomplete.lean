import Canon.CategoryTheory.Presentable.DGCategory

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- An ∞-category `X` *has small direct sums* (small coproducts): every diagram
`p : K ⟶ X` indexed by a discrete simplicial set `K` (no nondegenerate simplices of dimension
`≥ 1`) with small sets of simplices, the empty one included, has a colimit cocone.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Introduction, p. xvi,
footnote 5.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Introduction, §2.2,
footnote 5.
Catalogue: ht-def-cocomplete-category-2. -/
def HasSmallCoproducts.{w', u'} (X : SSet.{u'}) : Prop :=
  ∀ (K : SSet.{u'}) [K.HasDimensionLT 1] (_ : ∀ n, Small.{w'} (K.obj n)) (p : K ⟶ X),
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- A *cocomplete DG category*: a DG category (here: its underlying stable ∞-category) that
contains all small (infinite) direct sums. The mention is realised by `SSet.IsCocomplete` (all
small colimits, canonical); this is its restriction to stable ∞-categories, and it implies the
direct sums of the source's wording, `SSet.HasSmallCoproducts`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Introduction, p. xvi,
footnote 5.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Introduction, §2.2,
footnote 5.
Catalogue: ht-def-cocomplete-category-2. -/
def IsCocompleteStable.{w', u'} (X : SSet.{u'}) : Prop :=
  IsStable X ∧ IsCocomplete.{w'} X

/-- `Fun^L(X, Y)`, the full sub-∞-category of `Fun(X, Y)` on the functors preserving
small colimits.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §0.6.5, prose.
Catalogue: ht-con-spectra-stable-homotopy-theory. -/
noncomputable def cocontinuousFunctors.{w', u'} (X Y : SSet.{u'}) :
    ((ihom X).obj Y).Subcomplex :=
  fullSubcomplex _ fun F => PreservesSmallColimits.{w'} (homOfVertex F)

/-- The ∞-category of spectra `Sptr`, the unit of the Lurie tensor product on cocomplete
(presentable) stable ∞-categories with colimit-preserving functors, recorded by the universal
property of the unit: a `w'`-presentable stable ∞-category `carrier` with an object `sphere` such
that for every `w'`-presentable stable ∞-category `C`, evaluation at `sphere`,
`Fun^L(carrier, C) ⟶ C`, is a categorical equivalence. The carrier and `C` live in
`SSet.{w' + 1}`, strictly above the smallness universe `w'`; at lower universes the property is
satisfied by `Δ[0]`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Chapter 1, §0.6.5, prose.
Catalogue: ht-con-spectra-stable-homotopy-theory. -/
structure SpectraCategory.{w'} where
  /-- The underlying ∞-category `Sptr`. -/
  carrier : SSet.{w' + 1}
  /-- The sphere spectrum `𝕊`, the object at which `Fun^L(Sptr, C) ≃ C` evaluates. -/
  sphere : carrier _⦋0⦌
  isPresentable : IsPresentable.{w'} carrier
  isStable : IsStable carrier
  /-- `Sptr` is the unit: `Fun^L(Sptr, C) ⟶ C`, `F ↦ F(𝕊)`, is an equivalence. -/
  isUnit (C : SSet.{w' + 1}) : IsPresentable.{w'} C → IsStable C →
    IsCategoricalEquivalence ((cocontinuousFunctors.{w'} carrier C).ι ≫ evalAt C sphere)

end SSet
