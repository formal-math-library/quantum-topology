/-
The value of a symmetric monoidal functor on all closed cells at once.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.Strictification

/-!
# The map of closed cells given by a field theory

A symmetric monoidal functor respects units only up to homotopy, so it sends the closed cells
of its source to closed cells of the resolution of its target. Unlike the relation
`HigherCat.symmMonoidalFun.IsClosedValue`, this map also sends the arrows and paths between
closed cells, which is how diffeomorphisms of closed manifolds act on invariants.

## Main definitions

* `HigherCat.symmMonoidalFun.closedCellsValue k Z`: the map of closed cells induced by `Z`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The functor `Ωᵏ Z` induced on `k`-fold loopings at the unit by the symmetric monoidal functor
`Z` from `F` to `A`, a homotopy coherent map of functors from Segal's category `Γ`: the map
induced by the strict model of `Z`, from the closed cells of `F` to those of the resolution of
`A`. In a bordism category it sends a closed `k`-manifold to its invariant, a `k`-dimensional
endomorphism of the unit of the target, and it is natural in the bordisms and diffeomorphisms
of such manifolds that the remaining `n` directions and the spaces of cells carry.

See more: lurie-classification-tft-cobordism-hypothesis p.89
See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: calaque-scheimbauer-infinity-n-cobordisms p.72
Convention: the closed cells are the k-fold looping at the unit, taken relative to all of `A⟨0⟩` (contractible if monoidal), so no base point is chosen; the value lies in that of a levelwise equivalent resolution of `A`, as `Z` keeps units only up to homotopy; `F`, `A` are any functors from `Γ`. -/
noncomputable def symmMonoidalFun.closedCellsValue (k : ℕ) {n : ℕ}
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (Z : (symmMonoidalFun F A).Obj) :
    closedCells k F ⟶ closedCells k (symmMonoidalFun.resolution A) :=
  closedCellsMap k (symmMonoidalFun.strictify Z)

end HigherCat
