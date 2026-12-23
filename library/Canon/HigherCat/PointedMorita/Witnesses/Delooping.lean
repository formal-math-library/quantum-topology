import Canon.HigherCat.MoritaGamma.Witnesses.Delooping
import Canon.HigherCat.PointedMorita.Witnesses.Monoid

/-!
# The Morita category of a commutative monoid as a Morita category with one multiplication

For a commutative monoid `M` whose only invertible element is the unit, the delooping of the
powers of `M` is a Morita `Γ`-object of `M` with one multiplication
(`Canon.HigherCat.MoritaGamma.Witnesses.Delooping`).  It is therefore a Morita category of the
symmetric monoidal `(∞, 1)`-category of `M` with discrete levels.

## Main statements

* `HigherCat.isEvenHigherMoritaGamma_elementsGamma_monoid_one`: the delooping is the Morita
  category of the symmetric monoidal `(∞, 1)`-category of `M`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat InfinityCat.SymmetricMonoidalSanity NUpleSimplicialSpace MoritaGammaSanity

variable (M : Type u) [CommMonoid M]

/-- For a commutative monoid `M` whose only invertible element is the unit, the `Γ`-object
whose value at `⟨k⟩` is the delooping of `M^k` is a Morita category, with one multiplication,
of the symmetric monoidal `(∞, 1)`-category of `M`. -/
theorem isEvenHigherMoritaGamma_elementsGamma_monoid_one (hM : ∀ x : M, IsUnit x → x = 1) :
    IsEvenHigherMoritaGamma (m := 0)
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) 1
      (elementsGamma (monoidFunctor M) 1) :=
  ⟨_, _, isRowPresentation_monoid M,
    isMoritaRows_constRows_zero_of_isMoritaGamma (isMoritaGamma_elementsGamma_monoid_one M hM)⟩

end HigherCat
