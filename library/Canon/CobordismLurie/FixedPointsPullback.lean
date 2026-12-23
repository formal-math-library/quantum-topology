import Canon.Lemmas.HigherCat.FixedPointMap

/-!
# Pullback to the universal space

Homotopy fixed points are the equivariant maps out of the universal space of the group, while the
cobordism hypothesis for a structure group produces equivariant maps out of the total space of a
classifying bundle. An equivariant map from the first to the second space compares the two.

## Main definitions

* `CobordismLurie.pullbackToUniversalSpace u Y`: the pullback of equivariant maps along an
  equivariant map `u` from the universal space.
-/

universe u

open CategoryTheory Simplicial

namespace CobordismLurie

open HigherCat

variable {G P : SSet.{u}} [GrpObj G] [ModObj G P]

/-- The pullback along an equivariant map `u` from the universal space of the simplicial group
`G` to `P`: an equivariant map `a : P → Y`, or a simplex of such maps, goes to the composite
`e ↦ a (u e)`, a homotopy fixed point of `Y`.

See more: standard textbooks -/
def pullbackToUniversalSpace (u : (homotopyFixedPoints G P) _⦋0⦌) (Y : SSet.{u}) [ModObj G Y] :
    (equivariantHom G P Y).toSSet ⟶ homotopyFixedPoints G Y :=
  homotopyFixedPoints.precomp u

end CobordismLurie
