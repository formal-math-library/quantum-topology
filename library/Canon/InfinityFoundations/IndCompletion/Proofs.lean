import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndObjects
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.InfinityCat.TStructure
import Canon.InfinityFoundations.IndCompletion.Statements
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.SatakeTheory.IndCompletion.Criterion
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.UniversalProperty

/-!
# Proof of the universal property of the Ind-completion

For a regular cardinal `κ`, `Ind_κ(C)` is the full part of the presheaves on which a Yoneda
embedding has `κ`-filtered slices; it is dense there with `κ`-compact values, so pointwise
extensions preserve small `κ`-filtered colimits and restriction is an equivalence, and the same
compact generators recognise the equivalences.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.3.5.11, Corollary 5.3.5.4.

## Main results

* `InfinityFoundations.indCategory_universalProperty_proved`
* `InfinityFoundations.ind_completion_proved`: small filtered colimits, in the words of
  `InfinityCat.IsFilteredExtension`.
-/

universe v w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Cardinal SSet SatakeTheory

namespace InfinityFoundations

/-- **The universal property, recognition and description of the Ind-category.**

Route: Higher topos theory, Propositions 5.3.5.10 and 5.3.5.11 and Corollary 5.3.5.4, with these
lemmas for the results cited there. Corollary 4.3.2.16: `isEquivalence_restriction_of_extended`.
Lemma 5.3.5.8: `isCardinalContinuous_inclBase_comp`, that pointwise extensions are `κ`-continuous,
and `isColimitCocone_comp_of_isCardinalContinuous`, by which `κ`-continuous functors are such
extensions. Here we depart from the book: the first follows from the compactness of the values of
`j`, with no cocomplete enlargement of the target (Lemmas 5.3.5.7 and 5.1.5.5), and the second from
the density of `j` (Lemma 5.1.5.3: `isExtendedAt_proj_of_isYonedaEmbedding`) and its `κ`-filtered
slices (Corollary 5.3.5.4: `IndCompletion.isCardinalFiltered_comma_of_mem_indCategory`). Proposition
5.1.3.1: `isFullyFaithful_of_isYonedaEmbedding_small`. Proposition 5.3.5.5:
`isCardinalCompact_app_of_isYonedaEmbedding`. Proposition 5.1.3.2:
`isHomotopyEquivalence_mapSpaceMap_coconeApex`. The two parts of Proposition 5.3.5.11:
`isFullyFaithful_of_isCardinalContinuous` and `isEquivalence_iff_isCardinalIndCompletion`. The left
exact presheaves, last in Corollary 5.3.5.4: `indCategory_eq_fullSubcomplex_isLeftExact`. Both are
the presheaves whose elements are cofiltered (`mem_indCategory_iff`): Proposition 5.3.5.3 is
`SSet.presheaves.isCardinalFiltered_elements_op_of_mem`, and by the Yoneda lemma for slices (Lemma
5.1.5.2: `isCardinalFiltered_comma_of_elements`) such a presheaf is a filtered colimit of
representable ones; here we depart from the book again, which uses Proposition 5.3.3.3, and take
cones over finite diagrams in the elements (`SSet.presheaves.isCardinalFiltered_elements_op` and,
for the converse, `SSet.presheaves.isLeftExact_of_isCardinalFiltered_elements_op`). Everything is
lifted to the universe of the target. -/
theorem indCategory_universalProperty_proved (C : SSet.{w + 1}) [Quasicategory C]
    (hC : ∀ n, Small.{w} (C.obj n)) :
    (∃ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j) ∧
      (∀ (κ : Cardinal.{w}) (hκ : κ.IsRegular) (j : C ⟶ presheaves.{w} C), IsYonedaEmbedding j →
        ∃ j' : C ⟶ (indCategory C κ hκ : SSet.{w + 1}), j' ≫ (indCategory C κ hκ).ι = j ∧
          ∀ (D : SSet.{max (w + 1) v}) [Quasicategory D], HasCardinalFilteredColimits κ D →
            InfinityCat.IsEquivalence
              ((cardinalContinuousFunctors κ
                  (SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1})) D).ι ≫
                (pre (SSet.uliftFunctor.{v, w + 1}.map j')).app D) ∧
            ∀ (f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D)
              (F : SSet.uliftFunctor.{v, w + 1}.obj (indCategory C κ hκ : SSet.{w + 1}) ⟶ D),
              IsCardinalContinuous κ F →
                InfinityCat.AreNaturallyEquivalentOver (stdSimplex.isTerminalObj₀.from D)
                  (SSet.uliftFunctor.{v, w + 1}.map j' ≫ F) f →
                (InfinityCat.IsEquivalence F ↔ IsCardinalIndCompletion κ f)) ∧
      (HasFiniteColimits C → indCategory C ℵ₀ isRegular_aleph0 =
        InfinityCat.fullSubcomplex (presheaves.{w} C)
          {X | IsLeftExact (homOfVertex (C := C.op) (D := infinityCategoryOfSpaces.{w}) X)}) := by
  refine ⟨exists_isYonedaEmbedding C, fun κ hκ j hj ↦ ?_,
    fun h ↦ indCategory_eq_fullSubcomplex_isLeftExact h⟩
  obtain ⟨j', hj', h⟩ := IndCompletion.exists_universalProperty_indCategory.{w, v} hκ hj
  refine ⟨j', hj', fun D _ hD ↦ ⟨(h D hD).1, fun f F hF he ↦ (h D hD).2 f F hF ?_⟩⟩
  obtain ⟨H, h₀, h₁, -, hH⟩ := he.exists_invertibleTransformation
  exact ⟨H, h₀, h₁, hH⟩

/-- The universal property, recognition and description of `Ind(C)` for small filtered colimits,
with the three conditions of the recognition written out.

Route: that of `indCategory_universalProperty_proved`, with its lemmas and its departures from
Higher topos theory, Propositions 5.3.5.10 and 5.3.5.11, at the cardinal `ℵ₀`. -/
theorem ind_completion_proved (C : SSet.{w + 1}) [Quasicategory C]
    (hC : ∀ n, Small.{w} (C.obj n)) :
    (∃ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j) ∧
      (∀ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j →
        ∃ j' : C ⟶ (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1}),
          j' ≫ (indCategory C ℵ₀ isRegular_aleph0).ι = j ∧
          ∀ D : SSet.{max (w + 1) v}, Quasicategory D → InfinityCat.HasFilteredColimits.{w} D →
            InfinityCat.IsEquivalence
              ((InfinityCat.filteredColimitFunctors.{w}
                  (SSet.uliftFunctor.{v, w + 1}.obj
                    (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1})) D).ι ≫
                (pre (SSet.uliftFunctor.{v, w + 1}.map j')).app D) ∧
            ∀ (f : SSet.uliftFunctor.{v, w + 1}.obj C ⟶ D)
              (F : SSet.uliftFunctor.{v, w + 1}.obj
                  (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1}) ⟶ D),
              InfinityCat.IsFilteredExtension.{w} (SSet.uliftFunctor.{v, w + 1}.map j') f F →
                (InfinityCat.IsEquivalence F ↔
                  InfinityCat.IsFullyFaithful f ∧
                    (∀ x, IsCardinalCompact.{w} ℵ₀ (f.app _ x)) ∧
                    InfinityCat.GeneratesUnderFilteredColimits.{w}
                      (Set.range fun x => f.app (Opposite.op ⦋0⦌) x))) ∧
      InfinityCat.IsClosedUnderFilteredColimits.{w} (presheaves.{w} C)
        ((indCategory C ℵ₀ isRegular_aleph0).obj (Opposite.op ⦋0⦌)) ∧
      (∀ j : C ⟶ presheaves.{w} C, IsYonedaEmbedding j →
        ∀ j' : C ⟶ (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1}),
          j' ≫ (indCategory C ℵ₀ isRegular_aleph0).ι = j →
            InfinityCat.GeneratesUnderFilteredColimits.{w}
              (Set.range fun c => j'.app (Opposite.op ⦋0⦌) c)) ∧
      (HasFiniteColimits C → indCategory C ℵ₀ isRegular_aleph0 =
        InfinityCat.fullSubcomplex (presheaves.{w} C)
          {X | IsLeftExact (homOfVertex (C := C.op) (D := infinityCategoryOfSpaces.{w}) X)}) := by
  refine ⟨exists_isYonedaEmbedding C, fun j hj ↦ ?_, fun K hKs p c hK hc hk ↦ ?_,
    fun j hj j' hj' ↦ ?_, fun h ↦ indCategory_eq_fullSubcomplex_isLeftExact h⟩
  · obtain ⟨j', hj', h⟩ :=
      IndCompletion.exists_universalProperty_indCategory.{w, v} isRegular_aleph0 hj
    exact ⟨j', hj', fun D _ hD ↦ ⟨(h D hD).1, fun f F hF ↦
      ((h D hD).2 f F hF.1 hF.2).trans (IndCompletion.isCardinalIndCompletion_iff hD f)⟩⟩
  · obtain ⟨P, e, -, hP⟩ :=
      IndCompletion.exists_indCategory_eq_fullSubcomplex (C := C) isRegular_aleph0
    rw [e, InfinityCat.vertex_mem_fullSubcomplex_iff]
    exact hP K hKs p c hK hc fun k ↦ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (e ▸ hk k)
  · obtain ⟨-, -, -, -, -, hgen⟩ :=
      IndCompletion.isCardinalIndCompletion_indCategory isRegular_aleph0 hj hj'
    exact hgen

end InfinityFoundations
