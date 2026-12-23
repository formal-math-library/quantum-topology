import Canon.Bridge.Proofs.InfinityCat.Presheaves.AccessiblePresentable
import Canon.InfinityFoundations.PresentableLocalisation.Proofs.Clauses
import Canon.InfinityFoundations.PresentableLocalisation.Proofs.Conditions
import Canon.InfinityFoundations.PresentableLocalisation.Proofs.Forward
import Canon.InfinityFoundations.PresentableLocalisation.Statements
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits

/-!
# Presentable infinity-categories and their localisations: proof

## Main results

* `InfinityFoundations.presentableCategories_and_localisation_proved`: the theorem.
-/

universe w u v

open CategoryTheory MonoidalClosed Simplicial

namespace InfinityFoundations

/-- **Presentable infinity-categories**: their equivalent descriptions, limits and localisations.

Route: the results that the proof of Theorem 5.5.1.1 in Lurie, *Higher topos theory*, cites are
`InfinityCat.IsColimitCocone.isCardinalCompact` (a colimit of compact objects over fewer than `κ`
cells is compact, 5.3.4.15), `isFullyFaithful_of_isYonedaEmbedding_small` (5.1.3.1),
`InfinityCat.exists_filteredGenerators` (colimits of generators as filtered ones, 4.2.3.11),
`InfinityCat.IsPresentable.exists_isEquivalence_indCategory_of_generators` (5.3.5.11 and 5.4.2.2),
`InfinityCat.hasColimitsOfShape_of_isLeftAdjoint_ι` (5.2.7.5) and
`InfinityCat.Adjunction.isCardinalCompact_app` (5.5.1.4). Departure: an idempotent completion of `D`
(5.5.1.3) and the adjoint on its compact presheaves (5.3.4.18, 5.3.5.12) are not used. `Ind_κ(D)` is
cocomplete as the category of presheaves local for the colimits of `D`
(`InfinityCat.hasSmallColimits_indCategory_of_compact`), and it has only a small set of compact
objects (`InfinityCat.exists_small_compact_closure`).

Limits are final objects over a diagram (`InfinityCat.IsPresentable.hasSmallLimits`), in place of
representability (5.5.2.2, 5.5.2.3). The local object of 5.5.4.15 is the colimit of a small filtered
category of local equivalences out of an object (`InfinityCat.exists_localEquiv_isLocalObject`), in
place of the final object of the category of all maps out of it in the saturated class (5.5.5.14);
local objects give the left adjoint (`InfinityCat.exists_isLeftAdjoint_of_underObjects`, 5.2.7.8),
and they are closed under filtered colimits (`InfinityCat.isLocalObject_of_isColimitCocone`), in
place of 5.5.4.2. For 5.5.4.20, cocontinuous functors that invert `S` invert the unit
(`InfinityCat.isInvertibleEdge_app_unit`), without saturated classes (5.5.4.11) or Kan extensions
(4.3.2.15). -/
theorem presentableCategories_and_localisation_proved (C : SSet.{max u (w + 1)})
    [C.Quasicategory] :
    (InfinityCat.IsPresentable.{w} C ↔
      InfinityCat.IsAccessible.{w} C ∧ InfinityCat.HasSmallColimits.{w} C) ∧
    (InfinityCat.IsPresentable.{w} C ↔ InfinityCat.IsAccessible.{w} C ∧
      ∀ κ : Cardinal.{w}, κ.IsRegular → InfinityCat.HasCardinalColimits.{w} κ
        (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{w} κ x} :
          SSet.{max u (w + 1)})) ∧
    (InfinityCat.IsPresentable.{w} C ↔
      ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular), InfinityCat.IsCardinalAccessible.{w} κ hκ C ∧
        InfinityCat.HasCardinalColimits.{w} κ
          (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{w} κ x} :
            SSet.{max u (w + 1)})) ∧
    (InfinityCat.IsPresentable.{w} C ↔
      ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular) (D : SSet.{w + 1}) (_ : D.Quasicategory)
        (_ : ∀ n, Small.{w} (D.obj n)), InfinityCat.HasCardinalColimits.{w} κ D ∧
          InfinityCat.IsEquivalentTo C (SSet.indCategory D κ hκ : SSet.{w + 1})) ∧
    (InfinityCat.IsPresentable.{w} C ↔
      ∃ (D : SSet.{w + 1}) (_ : D.Quasicategory) (_ : ∀ n, Small.{w} (D.obj n))
        (P : Set ((SSet.presheaves D) _⦋0⦌)),
        InfinityCat.IsAccessibleFunctor.{w}
            (InfinityCat.fullSubcomplex (SSet.presheaves D) P).ι ∧
          (∃ L, InfinityCat.IsLeftAdjoint L (InfinityCat.fullSubcomplex (SSet.presheaves D) P).ι) ∧
          InfinityCat.IsEquivalentTo C
            (InfinityCat.fullSubcomplex (SSet.presheaves D) P : SSet.{w + 1})) ∧
    (InfinityCat.IsPresentable.{w} C ↔ SSet.IsPresentable.{w} C) ∧
    (InfinityCat.IsPresentable.{w} C → InfinityCat.HasSmallLimits.{w} C) ∧
    (InfinityCat.IsPresentable.{w} C → ∀ S : Set (C _⦋1⦌), Small.{w} S →
      (∃ _ : SSet.Quasicategory (InfinityCat.localSubcategory S : SSet.{max u (w + 1)}),
        InfinityCat.IsPresentable.{w} (InfinityCat.localSubcategory S : SSet.{max u (w + 1)})) ∧
      (∃ L, InfinityCat.IsLeftAdjoint L (InfinityCat.localSubcategory S).ι) ∧
      ∀ L, InfinityCat.IsLeftAdjoint L (InfinityCat.localSubcategory S).ι →
        ∀ E : SSet.{max (max u (w + 1)) v}, E.Quasicategory →
          InfinityCat.HasSmallColimits.{w} E →
          ∃ h : SSet.Subcomplex.range
              ((InfinityCat.cocontinuousFunctors.{w}
                  (SSet.uliftFunctor.{v}.obj (InfinityCat.localSubcategory S)) E).ι ≫
                (pre (SSet.uliftFunctor.{v}.map L)).app E) ≤
              InfinityCat.cocontinuousInvertingFunctors.{w} (ULift.down ⁻¹' S) E,
            InfinityCat.IsEquivalence (SSet.Subcomplex.lift _ h)) := by
  refine ⟨⟨fun hC => ⟨?_, hC.1⟩, fun h =>
      InfinityCat.isPresentable_of_isAccessible.{w, u} h.1 h.2⟩,
    ⟨fun hC => ⟨?_, fun κ hκ => InfinityCat.hasCardinalColimits_compact hκ hC.1⟩, ?_⟩,
    ⟨fun hC => ?_, fun ⟨_, _, hA, h⟩ => isPresentable_of_cardinalColimits_compact.{w, u} hA h⟩,
    ⟨fun hC => exists_isEquivalentTo_indCategory_cardinalColimits.{w, u} hC,
      fun ⟨_, hκ, _, _, _, h, he⟩ => isPresentable_of_cardinalColimits_small.{w, u} hκ h he⟩,
    ⟨fun hC => ?_, ?_⟩, isPresentable_iff_generators, fun hC => hC.hasSmallLimits,
    fun hC S _ => localisation_of_isPresentable.{w, u, v} C hC S⟩
  · obtain ⟨κ, hκ, D, hD, hDs, P, hP, -, -, he⟩ := exists_isEquivalentTo_indCategory.{w, u} hC
    exact ⟨κ, hκ, D, hD, hDs, hP ▸ he⟩
  · obtain ⟨κ, hκ, D, hD, hDs, P, hP, -, -, he⟩ := exists_isEquivalentTo_indCategory.{w, u} hC
    exact ⟨κ, hκ, D, hD, hDs, hP ▸ he⟩
  · rintro ⟨⟨κ, hκ, hD⟩, h⟩
    exact isPresentable_of_cardinalColimits_compact.{w, u} (hκ := hκ) hD (h κ hκ)
  · obtain ⟨κ, hκ, D, hD, hDs, P, hP, -, -, he⟩ := exists_isEquivalentTo_indCategory.{w, u} hC
    exact ⟨κ, hκ, ⟨D, hD, hDs, hP ▸ he⟩, InfinityCat.hasCardinalColimits_compact hκ hC.1⟩
  · obtain ⟨κ, hκ, D, hD, hDs, P, -, hacc, hL, he⟩ := exists_isEquivalentTo_indCategory.{w, u} hC
    exact ⟨D, hD, hDs, P, hacc, hL, he⟩
  · rintro ⟨D, hD, hDs, P, hacc, hL, he⟩
    exact isPresentable_of_reflective_presheaves.{w, u} C hDs hacc hL he

end InfinityFoundations
