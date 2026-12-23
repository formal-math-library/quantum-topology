import Canon.InfinityCat.BeckChevalleyDescent.Proofs.Left
import Canon.InfinityCat.BeckChevalleyDescent.Proofs.Right
import Canon.InfinityCat.BeckChevalleyDescent.Statements

/-!
# Beck–Chevalley descent: the proof

The comparison map is restriction of coCartesian sections to the simplex category, through an
equivalence; the two forms of descent give this restriction an adjoint with invertible unit,
respectively counit.

## Main results

* `InfinityCat.beckChevalleyDescent_proved`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- Beck–Chevalley descent holds.

Route: Lurie's corollary, without its appeal to monadicity; by result cited:
* the limit of the cosimplicial infinity-category is modelled by coCartesian sections, so the
  comparison map is restriction of sections after an equivalence:
  `isEquivalence_evalPoint`, `IsTotalizationComparison.exists_isEquivalence_comp`.
* Theorem 4.7.5.2 (adjoints for the limit and their base change): a departure, pasting the
  squares of bottom cofaces, `AugDelta.preservesUniversalAlong_fromPoint`, gives initial arrows
  into the values of the sections, `exists_isStronglyInitial_augmentedEval`, which the last
  cofaces carry to initial ones, `isStronglyInitial_lastShiftEval`; Corollary 4.7.4.18 and
  Proposition 4.7.5.1, used in its proof, are not needed.
* Theorem 4.7.3.5, Corollary 4.7.3.16 and Remark 4.7.3.17 (monadic functors compared over the
  term in degree zero): a departure, these arrows form a diagram of sections that becomes split
  on the orders with a marked greatest element, where restriction is the coaugmentation,
  `hasPreservedRealization_toLastShiftSections`, and its preserved realisation is an initial
  section under the given one, with invertible arrow,
  `exists_isStronglyInitial_restrictToTotalization`.
* Hence a left adjoint with invertible unit, `exists_adjunction_of_invertible_initial`, which
  is fully faithful, `Adjunction.isFullyFaithful_of_unit`; restriction is conservative when the
  coaugmentation is, `isConservative_restrictToTotalization`, and then an equivalence,
  `Adjunction.isEquivalence_right_of_unit`.
* The form for right adjoints is proved dually by `beckChevalleyDescent_right`, with terminal
  arrows, `exists_isStronglyFinal_augmentedEval`, and preserved totalisations. -/
theorem beckChevalleyDescent_proved {X : SSet.{u}}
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
              (IsConservative G.hom → IsEquivalence θ.hom)) := by
  obtain ⟨G₀, hG₀⟩ := hp.exists_isAssociatedFunctor
    (nerve.edgeMk (AugDelta.bottomCoface AugDelta.point))
  refine ⟨exists_isTotalizationComparison p hp, ⟨ObjectProperty.homMk G₀, hG₀⟩,
    fun θ hθ G hG => ⟨fun h hreal => ?_, fun h hlim => ?_⟩⟩
  · exact beckChevalleyDescent_left hp hθ hG h hreal
  · exact beckChevalleyDescent_right hp hθ hG h hlim

end InfinityCat
