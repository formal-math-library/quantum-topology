import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionCocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.InfinityFoundations.Yoneda.Statements
import Canon.Lemmas.FurtherTheory.Yoneda.Proofs.Presheaves
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# The Yoneda lemma and presheaves as a free cocompletion: proof

For an infinity-category the assertions of `InfinityFoundations.yoneda_and_presheaves` are proved
in `Canon/Bridge/Proofs/InfinityCat/Presheaves`.  A small simplicial set `S` is replaced by a
small infinity-category `C` under it by an inner anodyne map; this changes neither the presheaves
nor the maps into an infinity-category, up to equivalence.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1, Lemma 5.1.5.2, Theorem 5.1.5.6.

## Main result

* `InfinityFoundations.yoneda_and_presheaves_proved`
-/

universe v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet

namespace InfinityFoundations

/-- The Yoneda lemma and the universal property of presheaves, proved.

Route: Proposition 5.1.3.1 of *Higher topos theory* is `isFullyFaithful_of_isYonedaEmbedding_small`,
Lemma 5.1.5.2, made natural, is `exists_isYonedaEvaluation`, and the colimits of Corollary 5.1.2.4
are `InfinityCat.hasSmallColimits_presheaves`.  In the proof of Theorem 5.1.5.6, Corollary 4.3.2.16
is `InfinityCat.isEquivalence_restriction_of_extended`; part (1) of Lemma 5.1.5.5 is
`diagramVertex_inclBase_comp_mem_cocontinuousFunctors` with its converse
`isExtendedAt_of_mem_cocontinuousFunctors`, and part (2) is
`InfinityCat.KanExtensions.exists_isLeftExtended`, over the colimits of
`hasColimitsAlong_ulift_of_hasSmallColimits`; together they give
`isEquivalence_restriction_cocontinuousFunctors`.  Departures: the twisted arrows replace
straightening in the description of the Yoneda embedding, and all of these are proved for
infinity-categories; a simplicial set gets them through an inner anodyne map into one
(`FurtherTheory.exists_small_innerAnodyne_quasicategory`,
`FurtherTheory.isEquivalence_restriction_presheaves_of_innerAnodyne`). -/
theorem yoneda_and_presheaves_proved :
    (∀ (C : SSet.{w + 1}) [Quasicategory C], (∀ n, Small.{w} (C.obj n)) →
      (∃ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j) ∧
        InfinityCat.HasSmallColimits.{w} (presheaves.{w} C) ∧
        ∀ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j →
          InfinityCat.IsFullyFaithful j ∧
          (∀ χ, InfinityCat.IsEquivalenceOver (twistedDiagonal C)
              (classifiedFibration.proj (adjointFunctor j)) χ →
            ∃ φ, IsYonedaMap j χ φ ∧
              InfinityCat.IsEquivalenceOver (mapsFromRepresentables.proj j)
                (classifiedFibration.proj (evaluation C)) φ) ∧
          ∀ E : SSet.{max (w + 1) v}, Quasicategory E → InfinityCat.HasSmallColimits.{w} E →
            InfinityCat.IsEquivalence
              ((InfinityCat.cocontinuousFunctors.{w}
                  (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} C)) E).ι ≫
                (pre (SSet.uliftFunctor.{v, w + 1}.map j)).app E)) ∧
      ∀ S : SSet.{w + 1}, (∀ n, Small.{w} (S.obj n)) →
        (∃ y : S ⟶ presheaves.{w} S, IsSimplicialSetYonedaEmbedding y) ∧
          InfinityCat.HasSmallColimits.{w} (presheaves.{w} S) ∧
          ∀ y : S ⟶ presheaves.{w} S, IsSimplicialSetYonedaEmbedding y →
            ∀ E : SSet.{max (w + 1) v}, Quasicategory E → InfinityCat.HasSmallColimits.{w} E →
              InfinityCat.IsEquivalence
                ((InfinityCat.cocontinuousFunctors.{w}
                    (SSet.uliftFunctor.{v, w + 1}.obj (presheaves.{w} S)) E).ι ≫
                  (pre (SSet.uliftFunctor.{v, w + 1}.map y)).app E) := by
  refine ⟨fun C _ hC ↦ ⟨exists_isYonedaEmbedding C, InfinityCat.hasSmallColimits_presheaves C,
    fun j hj ↦ ⟨isFullyFaithful_of_isYonedaEmbedding_small hj, fun χ hχ ↦ ?_,
      fun E _ hE ↦ isEquivalence_restriction_cocontinuousFunctors hj hE⟩⟩,
    fun S hS ↦ ⟨?_, FurtherTheory.hasSmallColimits_presheaves_of_simplicialSet S, ?_⟩⟩
  · obtain ⟨φ, hφ, he⟩ := exists_isYonedaEvaluation hj hχ
    exact ⟨φ, ⟨hj, hχ, hφ.1, hφ.2⟩, he⟩
  · obtain ⟨C, f, _, hC, hf⟩ := FurtherTheory.exists_small_innerAnodyne_quasicategory S hS
    obtain ⟨j, hj⟩ := exists_isYonedaEmbedding C
    exact ⟨_, C, f, j, ‹_›, hC, hf, hj, InfinityCat.areNaturallyEquivalent_refl _⟩
  · rintro y ⟨C, f, j, _, hC, hf, hj, hy⟩ E _ hE
    exact (FurtherTheory.isEquivalence_restriction_presheaves_of_innerAnodyne hC hf hj E hE)
      |>.of_areNaturallyEquivalent
        ((SSet.Ulift.areNaturallyEquivalent_map hy).pre.symm.comp_left _)

end InfinityFoundations
