/-
The looping of a symmetric monoidal higher category at its unit, for functors up to homotopy.
-/
import Canon.HigherCat.ClosedCellsGamma
import Canon.Lemmas.HigherCat.Strictification

/-!
# Endomorphisms of the unit

The endomorphisms of the unit of a symmetric monoidal higher category form a symmetric monoidal
higher category of one dimension less.  A symmetric monoidal functor keeps the unit only up to
homotopy.  It acts on the endomorphisms of the unit once its target is replaced by an equivalent
resolution.

## Main definitions

* `FurtherNotions.unitEndomorphisms k A`: the `k`-fold looping of `A` at the unit.
-/

universe u

open CategoryTheory HigherCat

namespace FurtherNotions

/-- The `k`-fold looping `Ωᵏ A` of a symmetric monoidal higher category `A` at its unit, again a
functor out of Segal's category `Γ`.  For `k = 1` it consists of the endomorphisms of the unit and
the higher morphisms between these, for `k = 2` of the endomorphisms of the identity of the unit,
and so on.  For a symmetric monoidal `A` it is equivalent to the loopings of the values `A⟨m⟩` at
the images of any object of `A⟨0⟩`: `FurtherNotions.exists_loopGamma_hom_unitEndomorphisms`.

See more: haioun-wrt-boundary-crane-yetter p.36
See more: calaque-scheimbauer-infinity-n-cobordisms p.23
Convention: the looping of a levelwise equivalent resolution of `A`, the target of the strict models of functors to `A`; it is relative to all of the value at `⟨0⟩`, which is contractible for symmetric monoidal `A`, so that no unit object is chosen; defined for every `A`. -/
noncomputable def unitEndomorphisms (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  closedCellsGamma k (symmMonoidalFun.resolution A)

end FurtherNotions
