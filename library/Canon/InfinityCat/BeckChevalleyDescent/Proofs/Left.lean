import Canon.InfinityCat.Conservative
import Canon.InfinityCat.FullyFaithful
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Descent.AdjointFromInitial
import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.Descent.Comparison
import Canon.Lemmas.InfinityCat.Descent.LeftDescent
import Canon.Lemmas.InfinityCat.Descent.LeftUniversal

/-!
# Beck–Chevalley descent along left adjoints

When the squares of bottom cofaces are left adjointable and the coaugmentation preserves the
realisations of the objects that it splits, the comparison map to the totalisation has a fully
faithful left adjoint, and is an equivalence if the coaugmentation is conservative.

## Main results

* `InfinityCat.exists_adjunction_restrictToTotalization`: restriction of coCartesian sections to
  the simplex category has a left adjoint with invertible unit.
* `InfinityCat.beckChevalleyDescent_left`: the half of Beck–Chevalley descent for left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {X : SSet.{u}} {p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)} [InnerFibration p]
  (hp : IsCoCartesianFibration p)
include hp

/-- Restriction of the coCartesian sections to the simplex category has a left adjoint with
invertible unit. -/
theorem exists_adjunction_restrictToTotalization
    (h : ∀ ⦃m n : AsSmall.{u} AugmentedSimplexCategory⦄ (α : m ⟶ n),
      IsLeftAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
        (AugDelta.bottomCoface n))
    {G : augmentationCategory p ⟶ zerothCategory p} (hG : IsCoaugmentation p G)
    (hreal : ∀ V : SimplicialObjectIn (augmentationCategory p).obj,
      IsGSplit G.hom V → HasPreservedRealization G.hom V) :
    ∃ (L : totalization p ⟶ augmentedSections p) (adj : Adjunction L (restrictToTotalization p)),
      IsInvertibleTransformation adj.unit :=
  exists_adjunction_of_invertible_initial (restrictToTotalization p) fun dv => by
    obtain ⟨hd, hdc⟩ :=
      lift_const_sectionsEval (p := p) (whiskerRight_fst AugDelta.inclusion.{u} _) dv
    exact exists_isStronglyInitial_restrictToTotalization hp dv rfl
      (exists_isStronglyInitial_augmentedEval hp h hd)
      (fun i w L hw h₀ h₁ hLw _ w' =>
        isStronglyInitial_lastShiftEval hp h hd hdc i w L hw h₀ h₁ hLw w')
      (hasPreservedRealization_toLastShiftSections hp hG hreal)

/-- Restriction to the simplex category detects invertible edges when the coaugmentation does. -/
theorem isConservative_restrictToTotalization
    {G : augmentationCategory p ⟶ zerothCategory p} (hG : IsCoaugmentation p G)
    (hc : IsConservative G.hom) : IsConservative (restrictToTotalization p).hom :=
  fun _ _ e he => isConservative_toLastShiftSections hp hG hc e (by
    have he' := he.map (coCartesianSectionsRestrict p
      (AugDelta.inclusion.{u} ▷ Δ[0] ≫ fst _ _) LastCoface.forget)
    exact isInvertibleEdge_of_edge_eq rfl he')

/-- **Beck–Chevalley descent, for left adjoints.** -/
theorem beckChevalleyDescent_left {θ : augmentationCategory p ⟶ totalization p}
    (hθ : IsTotalizationComparison p θ)
    {G : augmentationCategory p ⟶ zerothCategory p} (hG : IsCoaugmentation p G)
    (h : ∀ ⦃m n : AsSmall.{u} AugmentedSimplexCategory⦄ (α : m ⟶ n),
      IsLeftAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
        (AugDelta.bottomCoface n))
    (hreal : ∀ V : SimplicialObjectIn (augmentationCategory p).obj,
      IsGSplit G.hom V → HasPreservedRealization G.hom V) :
    (∃ L : totalization p ⟶ augmentationCategory p,
        Nonempty (Adjunction L θ) ∧ IsFullyFaithful L.hom) ∧
      (IsConservative G.hom → IsEquivalence θ.hom) := by
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  have : Quasicategory (totalization p).obj := (totalization p).property
  obtain ⟨L', adj', hu'⟩ := exists_adjunction_restrictToTotalization hp h hG hreal
  obtain ⟨Φ, hg, hθg⟩ := hθ.exists_isEquivalence_comp hp
  refine ⟨?_, fun hc => (hg.comp ?_).of_areNaturallyEquivalent hθg.symm⟩
  · obtain ⟨L, ⟨adj⟩, hL⟩ := exists_leftAdjoint_square θ adj'
      (ΦC := Φ) (ΦD := ObjectProperty.homMk (𝟙 (totalization p).obj)) hg
      (isEquivalence_of_isIso (𝟙 (totalization p).obj))
      ((Category.comp_id θ.hom).symm ▸ hθg)
    refine ⟨L, ⟨adj⟩, adj.isFullyFaithful_of_unit
      (adj.isInvertibleTransformation_unit_iff_fullyFaithful.2 ?_)⟩
    obtain ⟨ff⟩ := adj'.isInvertibleTransformation_unit_iff_fullyFaithful.1 hu'
    obtain ⟨m⟩ := hL.nonempty_iso_hoFunctor
    have : (hoFunctor.map Φ.hom).toFunctor.IsEquivalence := isEquivalence_hoFunctor_map hg
    have hff : ((hoFunctor.map L.hom).toFunctor ⋙
        (hoFunctor.map Φ.hom).toFunctor).FullyFaithful := by
      refine ff.ofIso ?_
      simp only [ObjectProperty.homMk_hom, Category.id_comp, hoFunctor.map_comp] at m
      exact m.symm
    exact ⟨hff.ofCompFaithful⟩
  · exact adj'.isEquivalence_right_of_unit hu'
      (isConservative_restrictToTotalization hp hG hc)

end InfinityCat
