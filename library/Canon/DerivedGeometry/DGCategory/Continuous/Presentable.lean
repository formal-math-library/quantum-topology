import Canon.DerivedGeometry.DGCategory.Continuous

/-!
# The infinity-category of presentable DG categories

In the book of Gaitsgory and Rozenblyum a cocomplete infinity-category is presentable by
convention.  The DG categories of `DerivedGeometry.DGCatCont k` have all small colimits and need not
be presentable: the sheaves on a prestack with very many components are among them.  The presentable
ones form a full subcategory.

## Main definitions

* `AdditionalLemmas.presentableDGCat k`: the infinity-category of presentable DG categories.
-/

universe u

open CategoryTheory SSet Simplicial DerivedGeometry InfinityCat

namespace AdditionalLemmas

/-- The infinity-category `DGCat_cont` of the DG categories that are presentable: the full
subcategory of `DerivedGeometry.DGCatCont k` on the DG categories whose underlying infinity-category
is presentable.  Its maps are the linear functors that preserve small colimits.

See more: gaitsgory-rozenblyum-vol1 p.126 ; gaitsgory-rozenblyum-vol1 p.53
Convention: cocomplete means presentable, as always in the source (note 8 on its p. 88); small means of the universe of `k`. -/
noncomputable def presentableDGCat (k : Type u) [CommRing k] : (DGCatCont k).Subcomplex :=
  InfinityCat.fullSubcomplex (DGCatCont k) {C |
    have := (CatInfty.obj ((DGCatCont.underlying k).app _ C)).property
    InfinityCat.IsPresentable.{u} (CatInfty.obj ((DGCatCont.underlying k).app _ C)).obj}

end AdditionalLemmas
