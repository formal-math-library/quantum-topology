/-
Vertices and edges under maps of coherent nerves given by simplicial functors.
-/
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# Maps of coherent nerves on vertices and edges

* `ChainFactorization.mapOfEnriched_app_edge`: the map of nerves given by a simplicial functor sends
  the edge of a morphism to the edge of its image.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace ChainFactorization

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- A map of coherent nerves given by a simplicial functor sends the edge of a morphism to the
edge of the image of the morphism. -/
theorem mapOfEnriched_app_edge (F : EnrichedFunctor SSet.{v} C D) {a b : C} (f : a ⟶ b) :
    (CoherentNerve.mapOfEnriched F).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve D).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((CoherentNerve.underlying F).map f)) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun g => CoherentNerve.ofOrderFunctor (C := D)
    (CoherentNerve.down.{v} 1 ⋙ ComposableArrows.mk₁ g)) ?_
  refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
  exact congrArg (CoherentNerve.underlying F).map
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)

end ChainFactorization
