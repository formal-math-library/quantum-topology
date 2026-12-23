import Canon.CobordismProgram.DomainWall.Proofs.PairsTwo
import Canon.CobordismProgram.DomainWall.Proofs.StepPairs
import Canon.CobordismProgram.DomainWall.Statements

/-!
# The cobordism hypothesis with domain walls: proof

The bordisms with a domain wall are replaced by collared bordisms, filtered by the index of the
critical points on the wall.  These are generated from those with regular wall by a cap and
families of cancelling pairs, so field theories with a wall are determined by their value on the
crossing, by induction on the dimension of the wall.

## Main results

* `CobordismProgram.cobordism_hypothesis_framed_domain_wall_proved`: the theorem.
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram

/-- **The cobordism hypothesis with domain walls.**

Route: the source gets this as an example of 4.3.11, which follows from its relative
hypothesis 4.3.19 for the cone of a functor, itself reduced to the cobordism hypothesis by formal
properties of cones that it leaves out.  No cone is formed here: the bordisms with a wall are
treated directly, as the source treats bordisms without one, by induction on the dimension of the
wall (`Wall.cobordism_hypothesis_framed_domain_wall_of_step`).  The bordisms without wall are
`HigherBord.cobordism_hypothesis_framed_proved`; they classify what is off the wall, as in
`Walls.isWeakEquivalence_precomp_lowerWallMap`.  The comparison of bordisms carrying framed
functions on the wall with all bordisms is `Wall.isLocal_toCollarTop_forgetCollar`; the free
generation by a cap and cancelling pairs is `Collar.exists_attached_wallCap` and
`Transfer.isPairAttached_toCollar_pairOldMap`; unique extension over a step at units is
`CobordismGeneral.Values.extendsOver_pair_boundary`; that the cap must go to a universal one and
that the later steps are automatic are `Wall.mk_mem_classesOver_collarPairOldMap_minimum` and
`Wall.mk_mem_classesOver_collarPairOldMap`.  The deduction from lower dimensions, the halves of
the regular walls with the universal caps, is `Walls.isWeakEquivalence_wallBase`; what is carried
through the induction is `Walls.IsWallPairsForm`.  Departures: as the bordisms are framed, the
equivariant data become one cap and families of pairs over spaces of framings and no structure
group acts; functions are asked to be regular only near the wall, after a collar; walls of
dimension zero and one are `Line.isWeakEquivalence_evalCrossing` and
`Wall.cobordism_hypothesis_framed_domain_wall_dimension_two`, by strands and planar chains, with
`Wall.isWallPairsForm_two` starting the induction; that the functors form an ∞-groupoid is
`Wall.isEssentiallyConstant_symmMonoidalFun_pBordFrWallGamma`, from the two sides and not from
the duals of bordisms; evaluation on the crossing gives one morphism directly, where the source has
two objects and a morphism out of the unit into their product. -/
theorem cobordism_hypothesis_framed_domain_wall_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrWallGamma n (n + 1)) C) ∧
      IsWeakEquivalence (PBordFrWallGamma.evalCrossing n C) :=
  Wall.cobordism_hypothesis_framed_domain_wall_of_pairsTwo
    (fun _ hC hd ↦ Wall.isWallPairsForm_two hC hd) n C hC hd

end CobordismProgram
