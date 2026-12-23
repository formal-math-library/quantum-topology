import Canon.HigherCat.NUple

/-!
# Extension of n-uple simplicial spaces

An `(∞, n)`-category can be regarded as an `(∞, n+1)`-category with only identity
`(n+1)`-morphisms.  For n-uple simplicial spaces this is the *extension* functor, which makes an
n-uple simplicial space constant in a new last index.  The functor in the other direction, which
discards the noninvertible `(n+1)`-morphisms, is the truncation of
`Canon.HigherCat.Truncation`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.extensionFunctor n`: the extension functor from n-uple to
  (n+1)-uple simplicial spaces.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The *extension* functor from n-uple to (n+1)-uple simplicial spaces.  The extension of `X`
is the (n+1)-uple simplicial space that is constant in the new last index: its level at a
multi-index `(k_1, …, k_n, k)` is the level of `X` at `(k_1, …, k_n)`, and all maps in the last
direction are identities; a map of n-uple simplicial spaces is extended by the same maps of
levels.  It regards an `(∞, n)`-category as an `(∞, n+1)`-category whose `(n+1)`-morphisms are
all invertible.

See more: calaque-scheimbauer-infinity-n-cobordisms p.16
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: stated for every n-uple simplicial space, where the source extends complete n-fold Segal spaces; the constant index is the new last one, as in the source's formula `ε(X)_{•,…,•,k} = X_{•,…,•}`, where the sentence before it says the first index. -/
def extensionFunctor (n : ℕ) : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj X := X.extension
  map f := Functor.whiskerLeft (initFunctor n).op f

end NUpleSimplicialSpace

end HigherCat
