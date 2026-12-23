import Canon.InfinityCat.Cofinal
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Left cofinal and right cofinal maps of simplicial sets

A map `f : S ⟶ T` of simplicial sets is left cofinal when, for every right fibration `X ⟶ T`,
restriction along `f` is a homotopy equivalence from the sections of `X` over `T` to the maps
`S ⟶ X` over `T`: these are the cofinal maps.  It is right cofinal when its opposite
`S.op ⟶ T.op` is left cofinal.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {S T : SSet.{u}}

/-- A map `f : S ⟶ T` of simplicial sets is *left cofinal* if it is cofinal: for every right
fibration `q : X ⟶ T`, restriction along `f` is a homotopy equivalence from the simplicial set
`Map_T(T, X)` of sections of `q` to the simplicial set `Map_T(S, X)` of maps from `S` to `X`
over `T`.

See more: lurie-dag-x p.7
See more: lurie-dag-x p.8
See more: lurie-ha p.13
See more: lurie-ha p.13
Convention: where the source asks for a homotopy equivalence of Kan complexes, the restriction map is asked to have a homotopy inverse as a map of simplicial sets, as for `IsCofinal`. -/
def IsLeftCofinal (f : S ⟶ T) : Prop :=
  IsCofinal f

/-- A map `f : S ⟶ T` of simplicial sets is *right cofinal* if the opposite map
`S.op ⟶ T.op` between the opposite simplicial sets is left cofinal.

See more: lurie-dag-x p.7
See more: lurie-dag-x p.8
See more: lurie-ha p.13
See more: lurie-ha p.13 -/
def IsRightCofinal (f : S ⟶ T) : Prop :=
  IsLeftCofinal (opFunctor.map f)

end InfinityCat
