/-
Loops at the unit of the target of a field theory as closed cells of its resolution.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.Strictification

/-!
# Loops at the unit in the closed cells of the resolution

A value of a field theory at a closed manifold may be given as a loop at the unit of the target
`A`, while the map of closed cells of the theory lands in the resolution of `A`. The map of
this file brings the loops there, so that the two can be compared.

## Main definitions

* `HigherCat.symmMonoidalFun.loopComparison k A e`: the map from the `k`-fold looping at the
  image of `e` to the closed cells of the resolution.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The map of n-uple simplicial spaces from the `k`-fold looping of `A⟨1⟩` at the image of the
object `e` of the unit part `A⟨0⟩` to the closed cells of dimension `k` of the resolution of
`A`. A `k`-fold loop, an endomorphism of the iterated identities of the image of `e`, is a
closed cell of `A` with iterated identities of `e` as its ends in `A⟨0⟩`, joined to its faces
by the paths of the loop, and this closed cell is carried along the unit of the resolution. So
the loops `Ωᵏ C` at the unit, where sources put the invariants of closed `k`-manifolds, are
compared with the values of a field theory.

See more: lurie-classification-tft-cobordism-hypothesis p.103
See more: lurie-classification-tft-cobordism-hypothesis p.4
Convention: `e` is an argument, a unit object in the sources, and `A` is any functor from `Γ`; the map is the comparison only, and that it is an equivalence for Kan levels and a contractible unit part is proved, not built in. -/
noncomputable def symmMonoidalFun.loopComparison (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj) :
    iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶
      closedCells k (symmMonoidalFun.resolution A) :=
  closedCells.ofLoop k A e ≫ closedCellsMap k (symmMonoidalFun.resolutionUnit A)

end HigherCat
