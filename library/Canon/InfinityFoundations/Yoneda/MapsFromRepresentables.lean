import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow

/-!
# The maps out of the values of a functor

For a functor `u : C ⟶ B` the maps `u c ⟶ b` form a simplicial set over `Cᵒᵖ × B`: the twisted
arrows of `B` pulled back along `uᵒᵖ × B`.  For a Yoneda embedding `u` these are the maps of
presheaves out of the representable ones.

## Main definitions

* `InfinityFoundations.mapsFromRepresentables u`: the maps out of the values of `u`.
* `InfinityFoundations.mapsFromRepresentables.proj u`: their projection to `Cᵒᵖ × B`.
* `InfinityFoundations.mapsFromRepresentables.ofArrows u`: the action of `u` on arrows.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits SSet

noncomputable section

namespace InfinityFoundations

variable {C : SSet.{w + 1}}

/-- Twisted arrows are natural. -/
theorem edgewiseSubdivision_map_twistedDiagonal {X Y : SSet.{w + 1}} (f : X ⟶ Y) :
    edgewiseSubdivision.map f ≫ twistedDiagonal Y =
      twistedDiagonal X ≫ (opFunctor.map f ⊗ₘ f) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> ext d x
  · exact (NatTrans.naturality_apply f
      (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).op x).symm
  · exact (NatTrans.naturality_apply f
      (AugmentedSimplexCategory.inr' d.unop d.unop).op x).symm

/-- The twisted arrows of `B` pulled back along `uᵒᵖ × B`, for a functor `u : C ⟶ B`: over
`(c, b)` lie the maps from `u c` to `b`.  For `u` a Yoneda embedding `C ⟶ P(C)` these are the
maps of presheaves out of the representable ones.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.274; Cisinski (2019), Higher Categories and Homotopical Algebra, p.257.
See more: Lurie, Kerodon, Variant 8.2.3.8; lurie-ha p.804
Convention: C and B are any simplicial sets of one universe; the usual ones are infinity-categories. -/
def mapsFromRepresentables {B : SSet.{w + 1}} (u : C ⟶ B) : SSet.{w + 1} :=
  pullback (twistedDiagonal B) (opFunctor.map u ▷ B)

/-- The projection to `Cᵒᵖ × B` of the maps out of the values of a functor `u : C ⟶ B`: a map
`u c ⟶ b` lies over `(c, b)`.  As for `mapsFromRepresentables`, any simplicial sets `C` and `B`
will do, the usual ones are infinity-categories.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.274; Cisinski (2019), Higher Categories and Homotopical Algebra, p.257.
See more: Lurie, Kerodon, Variant 8.2.3.8; lurie-ha p.804 -/
def mapsFromRepresentables.proj {B : SSet.{w + 1}} (u : C ⟶ B) :
    mapsFromRepresentables u ⟶ C.op ⊗ B :=
  pullback.snd _ _

/-- The action of `u` on arrows, from the twisted arrows of `C` to the maps out of its values. -/
def mapsFromRepresentables.ofArrows {B : SSet.{w + 1}} (u : C ⟶ B) :
    edgewiseSubdivision.obj C ⟶ mapsFromRepresentables u :=
  pullback.lift (edgewiseSubdivision.map u) (twistedDiagonal C ≫ (C.op ◁ u)) (by
    rw [edgewiseSubdivision_map_twistedDiagonal, Category.assoc, tensorHom_def'])

end InfinityFoundations
