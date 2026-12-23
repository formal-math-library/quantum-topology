/-
The symmetric monoidal functor that a symmetric monoidal functor induces on endomorphisms of the
unit.
-/
import Canon.HigherCat.MonoidalFun
import Canon.FurtherNotions.UnitEndomorphisms

/-!
# The functor on endomorphisms of the unit

A symmetric monoidal functor keeps the unit, so it sends endomorphisms of the unit to endomorphisms
of the unit.  A field theory thus gives an ordinary field theory on the closed manifolds of some
dimension and the bordisms between them.  It is again symmetric monoidal.

## Main definitions

* `FurtherNotions.loopedFunctor k Z`: the functor that `Z` induces on `k`-fold loopings at the unit.
-/

universe u

open CategoryTheory HigherCat

namespace FurtherNotions

/-- The symmetric monoidal functor `Ωᵏ Z` that a symmetric monoidal functor `Z` from `F` to `A`
induces on the `k`-fold loopings at the unit.  By theorem `FurtherNotions.exists_comp_loopedFunctor_eq`
it is, up to equivalences of the loopings, the restriction of the strict model of `Z` to the
loopings at any unit object of `F` and at its image.  It is a map of functors out of Segal's
category `Γ`.  At `⟨1⟩` it sends a closed cell of `F` to the value of `Z` there, and over `⟨m⟩` it
does so for `m` closed cells side by side.

See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: calaque-scheimbauer-infinity-n-cobordisms p.72
Convention: `Z` keeps units only up to homotopy, so the target is the looping of a resolution of `A`, `unitEndomorphisms`; defined for all functors `F`, `A` out of `Γ`. -/
noncomputable def loopedFunctor (k : ℕ) {n : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (Z : (symmMonoidalFun F A).Obj) :
    closedCellsGamma k F ⟶ unitEndomorphisms k A :=
  closedCellsGammaMap k (symmMonoidalFun.strictify Z)

end FurtherNotions
