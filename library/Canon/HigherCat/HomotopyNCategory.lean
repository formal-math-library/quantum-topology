import Canon.HigherCat.DwyerKan
import Canon.HigherCat.NCategory
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The homotopy n-category of an `(∞, n)`-category

An `(∞, n)`-category `D` has a homotopy n-category: it keeps the morphisms of every dimension
below `n` and replaces the spaces of n-morphisms by their sets of path components, that is, it
identifies isomorphic n-morphisms. It is determined up to equivalence, so it is given here by a
property of a map `D ⟶ C` to an n-category `C`.

## Main definitions

* `HigherCat.IsHomotopyNCategory f`: the map `f` exhibits its target as the homotopy n-category
  of its source.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- A map of n-uple simplicial spaces is an equivalence on the morphisms below dimension `n` and
a bijection on the isomorphism classes of n-morphisms. By recursion on `n`: for `n = 0` it
induces a bijection on path components, and for `n + 1` it is essentially surjective and induces
such a map on the n-uple spaces of arrows between any two objects. -/
def IsBijectiveOnTopClasses :
    {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} n} → (X ⟶ Y) → Prop
  | 0, _, _, f => Function.Bijective (SSet.mapπ₀ (f.app (op (zeroIndex 0))))
  | _ + 1, X, Y, f =>
      (∀ y : Y.Obj, ∃ x : X.Obj, IsEquivalentObj Y (objMap f x) y) ∧
        ∀ x x' : X.Obj, IsBijectiveOnTopClasses (homSpaceMap f x x')

/-- A map `f : X ⟶ Y` of n-uple simplicial spaces exhibits `Y` as the homotopy n-category of `X`:
the source is an n-fold Segal space, the target is an n-category, and `f` loses nothing but the
difference between isomorphic n-morphisms. So the k-morphisms of `Y` for `k < n` are those of
`X` up to equivalence, and between two parallel (n-1)-morphisms the n-morphisms of `Y` are the
path components of the space of n-morphisms of `X`. For `n = 0` the set `Y` is the set of path
components of the space `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.23
Convention: the homotopy n-category is given by a property of a map, as a completion is; it is stated for n-fold Segal spaces, complete or not, and the n-categories are those of `IsNCategory`; for n = 0 the source may be any simplicial set. -/
def IsHomotopyNCategory {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) : Prop :=
  IsNFoldSegal X ∧ IsNCategory Y ∧ IsBijectiveOnTopClasses f

end HigherCat
