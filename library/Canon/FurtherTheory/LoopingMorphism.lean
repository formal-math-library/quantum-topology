import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.BoundaryTheory
import Canon.FurtherTheory.ForgetIntervals
import Canon.HigherCat.SymmMonoidalFunctor

/-!
# The morphism from bordisms to looped bordisms

Bordisms of dimension `n = d + k` cut along `d` directions are equivalent to the `k`-fold looping,
at the empty bordism, of those cut along all `n` directions: looped bordisms forget their intervals
in `k` directions. For completed bordism categories this gives a morphism of symmetric monoidal `(∞,
d)`-categories from the `(∞, d)`-category of `n`-dimensional bordisms to the looping of the `(∞,
n)`-category of bordisms, by the universal property of the completion. It need not be an
equivalence, as completion and looping do not commute.

## Main definitions

* `FurtherTheory.IsExtensionAlong i c Φ`: the symmetric monoidal functor `Φ` extends the map `c`
  along `i`, up to homotopy.
* `FurtherTheory.IsLoopingMorphism A B hb Φ`: the symmetric monoidal functor `Φ` is the morphism
  from a bordism `(∞, d)`-category `A` to the looping of a bordism `(∞, n)`-category `B`.
-/

open CategoryTheory HigherCat HigherBord

namespace FurtherTheory

/-- The image of the empty bordism in a bordism `(∞, d)`-category. -/
abbrev emptyObj {n d : ℕ} (A : BordGamma n d) : (A.obj.obj (0 : ℕ)).Obj :=
  NUpleSimplicialSpace.objMap (A.incl.app (0 : ℕ)) (PBordGamma.empty n d 0)

/-- The symmetric monoidal functor `Φ` extends the map `c` along the map `i`, up to homotopy: its
restriction along `i` lies in the path component of `c`, in the space of symmetric monoidal
functors. -/
def IsExtensionAlong {d : ℕ} {P A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (i : P ⟶ A)
    (c : P ⟶ T) (Φ : SymmMonoidalFunctor A T) : Prop :=
  SSet.π₀.mk (X := (symmMonoidalFun P T).core)
      (NUpleSimplicialSpace.objMap (symmMonoidalFun.precomp i T) Φ) =
    SSet.π₀.mk (symmMonoidalFun.ofNatTrans c)

/-- The symmetric monoidal functor `Φ` is the morphism of symmetric monoidal `(∞, d)`-categories
from a bordism `(∞, d)`-category `A` of `n`-dimensional manifolds, `n = d + k`, to the looping,
`n - d` times at the image `b` of the empty bordism, of a bordism `(∞, n)`-category `B`. It is the
one that the universal property of the completion `A.incl` gives for the inverse of the equivalence
`u` that forgets intervals, followed by the looping of the completion `B.incl`. Here `u` is put on
the other side: restricted along `u` followed by `A.incl`, the functor `Φ` is homotopic to the
looping of `B.incl`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.53
See more: calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: the equivalence PBord ≃ Ω(PBord) of the source is the map u of Theorem 7.4, used without an inverse; the universal property fixes the morphism up to homotopy, so Φ is any symmetric monoidal functor with this restriction. -/
def IsLoopingMorphism {d k : ℕ} (A : BordGamma (d + k) d) (B : BordGamma (d + k) (d + k))
    {b : (B.obj.obj (0 : ℕ)).Obj} (hb : emptyObj B = b)
    (Φ : SymmMonoidalFunctor A.obj (loopGamma k B.obj b)) : Prop :=
  IsExtensionAlong (forgetIntervals (d + k) d k ≫ A.incl) (loopGammaMap k B.incl hb) Φ

end FurtherTheory
