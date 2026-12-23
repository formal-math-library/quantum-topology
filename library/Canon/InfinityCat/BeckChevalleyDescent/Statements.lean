import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.BeckChevalleyDescent
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.PreservedRealization
import Canon.InfinityCat.SplitSimplicialObject

/-!
# Beck–Chevalley descent

For an augmented cosimplicial infinity-category whose squares of bottom cofaces are adjointable,
the map from the augmentation to the totalisation has a fully faithful adjoint, provided that the
coaugmentation preserves the realisations, or totalisations, of the objects that it splits; it is
an equivalence when the coaugmentation is moreover conservative.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **Beck–Chevalley descent.**  Let `p` be a coCartesian fibration over the nerve of the
augmented simplex category, thought of as an augmented cosimplicial infinity-category `C^•`.
A comparison map `θ` from `C⁻¹` to the totalisation of `C^•` and a coaugmentation `G : C⁻¹ ⟶ C⁰`
exist, and for all such `θ` and `G` the following hold.  If for every map `α : m ⟶ n` of finite,
possibly empty, linear orders the square of the bottom cofaces over `α` is left adjointable, and
every `G`-split simplicial object of `C⁻¹` has a realisation that `G` preserves, then `θ` has a
fully faithful left adjoint, and it is an equivalence if `G` is conservative.  If the squares
are right adjointable and every `G`-split cosimplicial object of `C⁻¹` has a totalisation that
`G` preserves, then `θ` has a fully faithful right adjoint, and it is an equivalence if `G` is
conservative.

Catalogue: qt-thm-w-gl-beck-chevalley-descent
First proved or stated (we believe): Bénabou, Roubaud (1970), Monades et descente (classical case); Lurie, Higher Algebra (∞-categorical case). -/
theorem beckChevalleyDescent {X : SSet.{u}}
    (p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)) [InnerFibration p]
    (hp : IsCoCartesianFibration p) :
    (∃ θ : augmentationCategory p ⟶ totalization p, IsTotalizationComparison p θ) ∧
      (∃ G : augmentationCategory p ⟶ zerothCategory p, IsCoaugmentation p G) ∧
      ∀ θ : augmentationCategory p ⟶ totalization p, IsTotalizationComparison p θ →
        ∀ G : augmentationCategory p ⟶ zerothCategory p, IsCoaugmentation p G →
          ((∀ ⦃m n : AsSmall.{u} AugmentedSimplexCategory⦄ (α : m ⟶ n),
              IsLeftAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
                (AugDelta.bottomCoface n)) →
            (∀ V : SimplicialObjectIn (augmentationCategory p).obj,
              IsGSplit G.hom V → HasPreservedRealization G.hom V) →
            (∃ L : totalization p ⟶ augmentationCategory p,
                Nonempty (Adjunction L θ) ∧ IsFullyFaithful L.hom) ∧
              (IsConservative G.hom → IsEquivalence θ.hom)) ∧
          ((∀ ⦃m n : AsSmall.{u} AugmentedSimplexCategory⦄ (α : m ⟶ n),
              IsRightAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
                (AugDelta.bottomCoface n)) →
            (∀ V : CosimplicialObjectIn (augmentationCategory p).obj,
              IsFSplit G.hom V → HasPreservedTotalization G.hom V) →
            (∃ R : totalization p ⟶ augmentationCategory p,
                Nonempty (Adjunction θ R) ∧ IsFullyFaithful R.hom) ∧
              (IsConservative G.hom → IsEquivalence θ.hom)) :=
  sorry

end InfinityCat
