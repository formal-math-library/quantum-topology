import Canon.HigherCat.HoInvertible
import Canon.HigherCat.NCategory

/-!
# (n,m)-categories

An (n,m)-category is an n-category all of whose morphisms of dimension above `m` are
invertible; `n` may be infinite. In the model of n-uple complete Segal spaces, a morphism of
dimension `k + 1` of a diagram is a morphism of dimension `k` of one of its spaces of arrows,
and an arrow is invertible when its class in the homotopy category is an isomorphism.

## Main definitions

* `HigherCat.AreInvertibleAbove m X`: every morphism of `X` of dimension above `m` is
  invertible.
* `HigherCat.IsNMCategory n m X`: the diagram `X` is an (n,m)-category.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- Every morphism of dimension above `m` of the N-uple simplicial space `X` is invertible.

The condition is given by recursion on the number `N` of directions. Without a direction there
is nothing to ask. With a direction, a morphism of dimension `k + 1` of `X` is a morphism of
dimension `k` of the space of arrows between two objects of `X`; so for `m + 1` the condition is
the condition for `m` on all the spaces of arrows, and for `0` it asks this of all the spaces of
arrows and asks that every arrow of `X`, a point of the level `(1, 0, …, 0)`, be invertible:
that its class in the homotopy category of the simplicial space of the levels `(k, 0, …, 0)`
be an isomorphism. -/
def AreInvertibleAbove : ℕ → {N : ℕ} → NUpleSimplicialSpace.{u} N → Prop
  | _, 0, _ => True
  | 0, _ + 1, X =>
    (∀ f : (X.zeroSlice _⦋1⦌) _⦋0⦌, IsHoInvertible X.zeroSlice f) ∧
      ∀ x y : X.Obj, AreInvertibleAbove 0 (X.homSpace x y)
  | m + 1, _ + 1, X => ∀ x y : X.Obj, AreInvertibleAbove m (X.homSpace x y)

/-- An (n,m)-category: an n-category in which every k-morphism with `m < k ≤ n` is invertible.
Here `n` is a natural number or `∞`, and the (n,m)-category is an N-uple simplicial space `X`.

If `n` is finite, `X` has `n` directions and is an n-category: an n-fold complete Segal space
whose n-morphisms between two parallel (n-1)-morphisms form a homotopically discrete space. If
`n = ∞`, `X` is an `(∞, N)`-category, an N-fold complete Segal space, for any `N`: it has
k-morphisms for every `k`, those of dimension above `N` being the paths, the homotopies of
paths and so on of its spaces, which are invertible.

In both cases every morphism of `X` of dimension above `m` is invertible: for `m < k ≤ N`, every
k-morphism, an arrow of the iterated space of arrows between two parallel (k-1)-morphisms, has
an invertible class in the homotopy category. So an `(∞, 0)`-category without directions is a
space, a Kan complex, and the arrows between two objects of an `(∞, m + 1)`-category form an
`(∞, m)`-category.

See more: lurie-classification-tft-cobordism-hypothesis p.16
See more: lurie-classification-tft-cobordism-hypothesis p.17
See more: lurie-classification-tft-cobordism-hypothesis p.16

Convention: the source fixes no model; the one taken is that of n-uple complete Segal spaces, with the n-categories of `IsNCategory` (n directions) and the (∞,N)-categories of `IsInftyNCategory`; for `m ≥ N`, in particular outside the source's `m ≤ n`, nothing is asked of invertibility. -/
def IsNMCategory (n : ℕ∞) (m : ℕ) {N : ℕ} (X : NUpleSimplicialSpace.{u} N) : Prop :=
  (n = ⊤ ∧ IsInftyNCategory X ∨ n = N ∧ IsNCategory X) ∧ AreInvertibleAbove m X

end HigherCat
