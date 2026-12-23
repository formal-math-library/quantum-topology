/-
Borel equivariant cohomology.
-/
import Canon.AlgebraicTopology.GeneralizedCohomology.Theory
import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Canon.Topology.GSpace.UniversalFree

/-!
# Borel equivariant cohomology

A generalized cohomology theory `E` on spaces and a topological group `G` give a cohomology of
`G`-spaces: the value of `E` on the homotopy orbit space `EG ×_G A`, the orbits of the diagonal
action on the product of a universal free `G`-space with `A`.  The definition takes the model of
`EG` as an argument; two models give naturally isomorphic functors, because there are equivariant
maps between them in both directions which are inverse to each other up to equivariant homotopy.

## Main definitions

* `TopGSpace.borelConstruction EG`: the functor `A ↦ EG ×_G A`.
* `Action.borelCohomology E EG hEG n`: the functor `A ↦ Eⁿ(EG ×_G A)`.
-/

universe u

open CategoryTheory MonoidalCategory

/-- The functor `A ↦ EG ×_G A`: the orbit space of the diagonal action of `G` on the product of
the `G`-space `EG` with a `G`-space `A`, with the quotient topology. -/
noncomputable def TopGSpace.borelConstruction {G : Type u} [Group G] [TopologicalSpace G]
    (EG : TopGSpace G) : TopGSpace G ⥤ TopCat.{u} where
  obj A := Action.orbitSpace.obj (EG.obj ⊗ A.obj)
  map f := Action.orbitSpace.map (EG.obj ◁ f.hom)
  map_id A := (congrArg Action.orbitSpace.map (whiskerLeft_id _ _)).trans
    (Action.orbitSpace.map_id _)
  map_comp f g := (congrArg Action.orbitSpace.map (whiskerLeft_comp _ f.hom g.hom)).trans
    (Action.orbitSpace.map_comp _ _)

namespace Action

/-- Borel equivariant cohomology associated with a generalized cohomology theory `E`, in degree
`n : ℤ`: the contravariant functor sending a `G`-space `A` to the absolute group
`Eⁿ(EG ×_G A)` of the homotopy orbit space, for a universal free `G`-space `EG`.

See more: schwede-global-homotopy-theory p.460
See more: lurie-elliptic-survey p.11
Convention: the model `EG` is an argument, any `G`-space with `TopGSpace.IsUniversalFree`, and a change of model gives a naturally isomorphic functor; `G` is any topological group, wider than the compact Lie groups of the source, and `A` any `G`-space with jointly continuous left action, cofibrant or not; products carry the product topology; `Eⁿ` of a space is `Eⁿ` of that space with the empty subspace. -/
noncomputable def borelCohomology {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (E : TopPair.GeneralizedCohomologyTheory.{u}) (EG : TopGSpace G)
    (_hEG : TopGSpace.IsUniversalFree G EG) (n : ℤ) :
    (TopGSpace G)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (TopGSpace.borelConstruction EG ⋙ TopPair.incl).op ⋙ E.A n

end Action
