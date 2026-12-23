import Canon.AlgebraicGeometry.Spectral.AbelianVariety.Biextension
import Canon.Lemmas.ComplementaryLemmas.Spectral.ProductPowers
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Maps into a commutative monoid object take values in commutative monoids

## Main results

* `ComplementaryLemmas.Spectral.isCMonValued_mapsTo`: maps into a commutative monoid object.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed Simplicial SSet

namespace ComplementaryLemmas.Spectral

open AlgebraicGeometry.Spectral

/-- Maps into a commutative monoid object form a functor with values in commutative monoids. -/
theorem isCMonValued_mapsTo {D : SSet.{w}} [Quasicategory D]
    {M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ D} (hM : IsSegalCommMonoid M) :
    IsCMonValued (mapsTo M) :=
  ProductPowers.isCMonValued_mapsInto hM (IsPullback.of_hasPullback _ _)

end ComplementaryLemmas.Spectral
