import Canon.InfinityCat.BeckChevalleyDescent.Proofs.Left
import Canon.Lemmas.InfinityCat.Descent.AdjointFromFinal
import Canon.Lemmas.InfinityCat.Descent.RightUniversal

/-!
# Beck–Chevalley descent along right adjoints

When the squares of bottom cofaces are right adjointable and the coaugmentation preserves the
totalisations of the objects that it splits, the comparison map to the totalisation has a fully
faithful right adjoint, and is an equivalence if the coaugmentation is conservative.

## Main results

* `InfinityCat.exists_rightAdjoint_restrictToTotalization`: restriction of coCartesian sections to
  the simplex category has a right adjoint with invertible counit.
* `InfinityCat.beckChevalleyDescent_right`: the half of Beck–Chevalley descent for right adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {X : SSet.{u}} {p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)} [InnerFibration p]
  (hp : IsCoCartesianFibration p)
include hp

/-- Restriction of the coCartesian sections to the simplex category has a right adjoint with
invertible counit. -/
theorem exists_rightAdjoint_restrictToTotalization
    (h : ∀ ⦃m n : AsSmall.{u} AugmentedSimplexCategory⦄ (α : m ⟶ n),
      IsRightAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
        (AugDelta.bottomCoface n))
    {G : augmentationCategory p ⟶ zerothCategory p} (hG : IsCoaugmentation p G)
    (hlim : ∀ V : CosimplicialObjectIn (augmentationCategory p).obj,
      IsFSplit G.hom V → HasPreservedTotalization G.hom V) :
    ∃ (R : totalization p ⟶ augmentedSections p) (adj : Adjunction (restrictToTotalization p) R),
      IsInvertibleTransformation adj.counit :=
  exists_adjunction_of_invertible_final (restrictToTotalization p) fun dv => by
    obtain ⟨hd, hdc⟩ :=
      lift_const_sectionsEval (p := p) (whiskerRight_fst AugDelta.inclusion.{u} _) dv
    obtain ⟨u, φ, hu, hφu, ⟨I⟩⟩ := exists_isStronglyFinal_restrictToTotalization hp dv rfl
      (exists_isStronglyFinal_augmentedEval hp h hd)
      (fun i w L hw hL w' => isStronglyFinal_lastShiftEval_of_push hp h hd hdc i w L hw hL w')
      (hasPreservedTotalization_toLastShiftSections hp hG hlim)
    exact ⟨u, φ, hu, hφu,
      isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv φ)) rfl
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩⟩

/-- **Beck–Chevalley descent, for right adjoints.** -/
theorem beckChevalleyDescent_right {θ : augmentationCategory p ⟶ totalization p}
    (hθ : IsTotalizationComparison p θ)
    {G : augmentationCategory p ⟶ zerothCategory p} (hG : IsCoaugmentation p G)
    (h : ∀ ⦃m n : AsSmall.{u} AugmentedSimplexCategory⦄ (α : m ⟶ n),
      IsRightAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
        (AugDelta.bottomCoface n))
    (hlim : ∀ V : CosimplicialObjectIn (augmentationCategory p).obj,
      IsFSplit G.hom V → HasPreservedTotalization G.hom V) :
    (∃ R : totalization p ⟶ augmentationCategory p,
        Nonempty (Adjunction θ R) ∧ IsFullyFaithful R.hom) ∧
      (IsConservative G.hom → IsEquivalence θ.hom) := by
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  have : Quasicategory (totalization p).obj := (totalization p).property
  obtain ⟨R', adj', hε'⟩ := exists_rightAdjoint_restrictToTotalization hp h hG hlim
  obtain ⟨Φ, hg, hθg⟩ := hθ.exists_isEquivalence_comp hp
  refine ⟨?_, fun hc => (hg.comp ?_).of_areNaturallyEquivalent hθg.symm⟩
  · obtain ⟨R, ⟨adj⟩, hR⟩ := exists_rightAdjoint_square θ adj'
      (ΦC := Φ) (ΦD := ObjectProperty.homMk (𝟙 (totalization p).obj)) hg
      (isEquivalence_of_isIso (𝟙 (totalization p).obj))
      ((Category.comp_id θ.hom).symm ▸ hθg)
    refine ⟨R, ⟨adj⟩, adj.isFullyFaithful_of_counit
      (adj.isInvertibleTransformation_counit_iff_fullyFaithful.2 ?_)⟩
    obtain ⟨ff⟩ := adj'.isInvertibleTransformation_counit_iff_fullyFaithful.1 hε'
    obtain ⟨m⟩ := hR.nonempty_iso_hoFunctor
    have : (hoFunctor.map Φ.hom).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map hg
    have hff : ((hoFunctor.map R.hom).toFunctor ⋙
        (hoFunctor.map Φ.hom).toFunctor).FullyFaithful := by
      refine ff.ofIso ?_
      simp only [ObjectProperty.homMk_hom, Category.id_comp, hoFunctor.map_comp] at m
      exact m.symm
    exact ⟨hff.ofCompFaithful⟩
  · exact adj'.isEquivalence_left_of_counit hε'
      (isConservative_restrictToTotalization hp hG hc)

end InfinityCat
