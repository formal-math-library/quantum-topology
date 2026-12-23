import Canon.HigherCat.LoopGamma

/-!
# The n-fold looping of a symmetric monoidal (n+1)-fold Segal space

Looping an `(∞, n + 1)`-category `n` times at an object leaves an `(∞, 1)`-category: its
objects are the `n`-morphisms from the object to itself, between the iterated identities, and
its morphisms are the `(n + 1)`-morphisms between these.  For a functor out of Segal's category
`Γ` with values in (n+1)-uple simplicial spaces this is the `n`-fold looping of
`Canon.HigherCat.LoopGamma`, taken in the first `n` directions; the last direction remains.

## Main definitions

* `HigherCat.nFoldLoopGamma n A e`: the `n`-fold looping of a `Γ`-object `A` of (n+1)-uple
  simplicial spaces at the object `e` of `A⟨0⟩`, a `Γ`-object of simplicial spaces.
* `HigherCat.nFoldLoopGammaMap n Z h`: the map of `n`-fold loopings induced by a map `Z` of
  `Γ`-objects.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The functor renumbering the `n + 1` directions of an (n+1)-uple simplicial space as `1 + n`
directions, in the same order: its level at a multi-index of length `1 + n` is the level at the
same entries, read as a multi-index of length `n + 1`. -/
def renumberFunctor (n : ℕ) :
    NUpleSimplicialSpace.{u} (n + 1) ⥤ NUpleSimplicialSpace.{u} (1 + n) :=
  (Functor.whiskeringLeft _ _ _).obj
    (Functor.pi' fun j : Fin (n + 1) => Pi.eval (fun _ : Fin (1 + n) => SimplexCategory)
      (Fin.cast (Nat.add_comm n 1) j)).op

/-- The `n`-fold looping of a functor `A` from Segal's category `Γ` to (n+1)-uple simplicial
spaces at an object `e` of the value `A⟨0⟩`: the functor from `Γ` to simplicial spaces, which
are 1-uple simplicial spaces, whose value at `⟨m⟩` is the `n`-fold iterated looping of `A⟨m⟩`,
in its first `n` directions, at the image of `e` under the unique morphism from `⟨0⟩` to
`⟨m⟩`.  For a symmetric monoidal `(∞, n + 1)`-category it is the symmetric monoidal
`(∞, 1)`-category of `n`-fold endomorphisms of the unit.

See more: calaque-scheimbauer-infinity-n-cobordisms p.23
See more: calaque-scheimbauer-infinity-n-cobordisms p.18
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the `n`-fold case of `loopGamma`, one direction left, for every functor from `Γ`; the object `e` of `A⟨0⟩` whose images are the base objects is an argument, where the source picks one out of the weakly contractible `A⟨0⟩`; the `n + 1` directions are renumbered as `1 + n` by the order-preserving identification, so the directions looped are those with indices `0, …, n - 1`, in this order (`loopGamma` always loops along the first direction), and the retained one has index `n`, the last. -/
noncomputable def nFoldLoopGamma (n : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (A.obj (0 : ℕ)).Obj) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} 1 :=
  loopGamma n (A ⋙ renumberFunctor n) e

/-- The map of `n`-fold loopings induced by a map `Z` of functors from Segal's category `Γ` to
(n+1)-uple simplicial spaces: the natural transformation from the `n`-fold looping of `A` at an
object `e` of `A⟨0⟩` to the `n`-fold looping of `A'` at an object `e'` of `A'⟨0⟩` that is the
image of `e` under `Z`, whose components are the maps that the components of `Z` induce on
iterated loopings.

See more: calaque-scheimbauer-infinity-n-cobordisms p.72
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: the case of `loopGammaMap` with one direction left, the one with index `n`, as in `nFoldLoopGamma`; the image of the base object is named `e'`, with the equality `h` as an argument, on which the map does not depend. -/
noncomputable def nFoldLoopGammaMap (n : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (Z : A ⟶ A')
    {e : (A.obj (0 : ℕ)).Obj} {e' : (A'.obj (0 : ℕ)).Obj}
    (h : ((Z.app (0 : ℕ)).app (op fun _ : Fin (n + 1) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    nFoldLoopGamma n A e ⟶ nFoldLoopGamma n A' e' :=
  loopGammaMap n (Functor.whiskerRight Z (renumberFunctor n)) h

end HigherCat
