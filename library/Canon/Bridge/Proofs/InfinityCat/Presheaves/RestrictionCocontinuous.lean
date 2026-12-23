import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtensionCocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Restriction

/-!
# Presheaves as a free cocompletion

Restriction along a lifted Yoneda embedding is an equivalence from the maps of lifted presheaves
that preserve small colimits to all maps out of the lifted category: the pointwise left extensions
exist, preserve small colimits and restrict back, and every map preserving small colimits is one.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6.

## Main result

* `InfinityFoundations.isEquivalence_restriction_cocontinuousFunctors`
-/

open CategoryTheory Simplicial MonoidalClosed SSet

universe v w

namespace InfinityFoundations

open InfinityCat

/-- Restriction along a lifted Yoneda embedding is an equivalence from the functors preserving
small colimits to all functors. -/
theorem isEquivalence_restriction_cocontinuousFunctors {C : SSet.{w + 1}} [SSet.Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] {j : C ⟶ SSet.presheaves.{w} C} (hj : IsYonedaEmbedding j)
    {E : SSet.{max (w + 1) v}} [SSet.Quasicategory E] (hE : InfinityCat.HasSmallColimits.{w} E) :
    InfinityCat.IsEquivalence
      ((InfinityCat.cocontinuousFunctors.{w}
          (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C)) E).ι ≫
        (pre (SSet.uliftFunctor.{v, w + 1}.map j)).app E) := by
  have : SSet.kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : SSet.Quasicategory C.op := JoyalHorn.quasicategory_op
  exact isEquivalence_restriction_of_extended _ _
    (hasColimitsAlong_ulift_of_hasSmallColimits hE)
    (KanExtensions.isInvertibleTransformation_toBase
      (isFullyFaithful_ulift_of_isYonedaEmbedding hj))
    (diagramVertex_inclBase_comp_mem_cocontinuousFunctors hj)
    (isExtendedAt_of_mem_cocontinuousFunctors hj)

end InfinityFoundations
