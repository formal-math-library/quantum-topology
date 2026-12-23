import Canon.Bridge.Proofs.InfinityCat.Dualisable.ExteriorClause
import Canon.Bridge.Proofs.InfinityCat.Dualisable.MappingSpectrum
import Canon.Bridge.Proofs.InfinityCat.Dualisable.MappingSpectrumIndCompletion
import Canon.Bridge.Proofs.InfinityCat.Dualisable.OmegaInfinityExact
import Canon.Bridge.Proofs.InfinityCat.Dualisable.PairingClause
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraStable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SphereCompact
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.InfinityCat.CompactlyGeneratedDualisable.Statements

/-!
# Compactly generated stable infinity-categories are dualisable, proved

Spectra are presentable and stable with the sphere as compact universal point, so every
presentable stable infinity-category has a unitor, the pairing of the Ind-completions of a small
stable category and its opposite is a duality, and exterior products of generators compactly
generate tensor products, with exterior products of evaluations as evaluations.

See more: Gaitsgory–Rozenblyum, Chapter 1, Propositions 7.3.2 and 7.4.2.

## Main result

* `InfinityCat.compactlyGenerated_isDualisable_proved`
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

open InfinityFoundations (spectra omegaInfinity)

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- **Compactly generated stable categories are dualisable.**

Route: Gaitsgory–Rozenblyum, Chapter 1, Propositions 7.3.2 and 7.4.2. As there, the pairing is
perfect because colimit-preserving functors on the Ind-completion are exact functors on the small
category, `InfinityCat.IsIndCompletion.exists_isEquivalence_rightExact`, and these, to spectra, are
the Ind-completion of the opposite category,
`InfinityCat.exists_isIndCompletion_rightExactFunctors`, by
`InfinityFoundations.exists_isEquivalence_omegaInfinity_leftExact`. Departures: Lemma 7.3.3 is not
used; composition of colimit-preserving functors is a tensor product,
`InfinityCat.isStableTensorProduct_compositionHom`, as the points of spectra at the generators have
cocontinuous right adjoints, and `InfinityCat.exists_hasTriangleIdentities_of_isEquivalence` makes a
perfect pairing a duality. In place of the functor `h` of 7.4.4, exterior products of generators are
compact by `InfinityCat.IsStableTensorProduct.isCardinalCompact_app_of_point`, generate by
`InfinityCat.IsStableTensorProduct.isCompactlyGeneratedBy`, and exterior products of evaluations are
universal by `InfinityCat.IsExternalEvaluation.IsComposite.isMappingObject`. Spectra are the unit,
in the source by definition, by `InfinityFoundations.isEquivalence_evalAt_spectra` and
`InfinityCat.isStableTensorProduct_of_unit`; tensor products, which the source takes from Lurie,
exist by `InfinityCat.exists_isStableTensorProduct`. -/
theorem compactlyGenerated_isDualisable_proved :
    (∃ L : SSet.infinityCategoryOfSpaces.{w} ⟶ spectra.{w},
      IsLeftAdjoint L omegaInfinity.{w}) ∧
    ∀ L : SSet.infinityCategoryOfSpaces.{w} ⟶ spectra.{w}, IsLeftAdjoint L omegaInfinity.{w} →
    ∀ S : spectra.{w} _⦋0⦌, S = L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w} →
      (∀ (C : SSet.{w + 1}) (_ : C.Quasicategory), IsPresentable.{w} C →
        SSet.IsStableCategory C →
          ∃ (a : spectra.{w} ⊗ C ⟶ C) (η : C ⊗ Δ[1] ⟶ C),
            IsUnitor.{w} S a η ∧ IsStableTensorProduct.{w} a) ∧
      (∀ C₀ : SSet.{w + 1}, (∀ n, Small.{w} (C₀.obj n)) → SSet.IsStableCategory C₀ →
        (∃ (A A' : SSet.{w + 1}) (j : C₀ ⟶ A) (j' : C₀.op ⟶ A'),
          IsIndCompletion.{w} j ∧ IsIndCompletion.{w} j') ∧
        (∃ m : C₀.op ⊗ C₀ ⟶ spectra.{w}, IsMappingSpectrumFunctor m) ∧
        ∀ (A A' : SSet.{w + 1}) (j : C₀ ⟶ A) (j' : C₀.op ⟶ A'),
          IsIndCompletion.{w} j → IsIndCompletion.{w} j' →
          ∀ m : C₀.op ⊗ C₀ ⟶ spectra.{w}, IsMappingSpectrumFunctor m →
            (∃ e, IsBicocontinuousExtension.{w} j' j m e) ∧
            ∀ e, IsBicocontinuousExtension.{w} j' j m e → IsStableDuality.{w} S e ∧
              ∀ e', IsBicocontinuousExtension.{w} j' j m e' → AreEquivalentFunctors e e') ∧
      ∀ C₀ D₀ : SSet.{w + 1},
        (∀ n, Small.{w} (C₀.obj n)) → SSet.IsStableCategory C₀ →
        (∀ n, Small.{w} (D₀.obj n)) → SSet.IsStableCategory D₀ →
        ∀ (A B : SSet.{w + 1}) (j : C₀ ⟶ A) (k : D₀ ⟶ B),
          IsIndCompletion.{w} j → IsIndCompletion.{w} k →
          (∃ (T : SSet.{w + 1}) (P : A ⊗ B ⟶ T), IsStableTensorProduct.{w} P) ∧
          ∀ (T : SSet.{w + 1}) (P : A ⊗ B ⟶ T), IsStableTensorProduct.{w} P →
            IsCompactlyGeneratedBy.{w} T
              (P.app (op ⦋0⦌) '' (Set.range (j.app (op ⦋0⦌)) ×ˢ Set.range (k.app (op ⦋0⦌)))) ∧
            ∀ (aU : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w})
              (ηU : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w})
              (aA : spectra.{w} ⊗ A ⟶ A) (ηA : A ⊗ Δ[1] ⟶ A)
              (aB : spectra.{w} ⊗ B ⟶ B) (ηB : B ⊗ Δ[1] ⟶ B)
              (aT : spectra.{w} ⊗ T ⟶ T) (ηT : T ⊗ Δ[1] ⟶ T),
              IsUnitor.{w} S aU ηU → IsUnitor.{w} S aA ηA →
              IsUnitor.{w} S aB ηB → IsUnitor.{w} S aT ηT →
              ∀ (x x' : A _⦋0⦌) (y y' : B _⦋0⦌),
                x ∈ Set.range (j.app (op ⦋0⦌)) → y ∈ Set.range (k.app (op ⦋0⦌)) →
                (∃ M ev, IsMappingObject aA x (M := M) (y := x') ev) ∧
                (∃ N ev, IsMappingObject aB y (M := N) (y := y') ev) ∧
                ∀ (M N : spectra.{w} _⦋0⦌) (evA : SSet.Edge (aA.app (op ⦋0⦌) (M, x)) x')
                  (evB : SSet.Edge (aB.app (op ⦋0⦌) (N, y)) y'),
                  IsMappingObject aA x evA → IsMappingObject aB y evB →
                    (∃ ε, IsExternalEvaluation S aU ηU aA ηA aB ηB aT ηT P evA evB ε) ∧
                    ∀ ε, IsExternalEvaluation S aU ηU aA ηA aB ηB aT ηT P evA evB ε →
                      IsMappingObject aT (P.app (op ⦋0⦌) (x, y)) ε := by
  have hst := InfinityFoundations.isStableCategory_spectra.{w}
  have hS : ∀ L : SSet.infinityCategoryOfSpaces.{w} ⟶ spectra.{w},
      IsLeftAdjoint L omegaInfinity.{w} →
        SSet.IsCardinalCompact.{w} ℵ₀ (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w}) :=
    fun L hL => InfinityFoundations.isCardinalCompact_sphere hL le_rfl
  obtain ⟨_, hUp⟩ := InfinityFoundations.exists_isPresentable_spectra.{w}
  refine ⟨InfinityFoundations.exists_isLeftAdjoint_omegaInfinity, fun L hL S hLS => ?_⟩
  subst hLS
  have hev : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E →
      SSet.IsStableCategory E → IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} E).ι ≫
        SSet.evalAt E (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) :=
    fun E _ hE hEs => InfinityFoundations.isEquivalence_evalAt_spectra hL E hE hEs
  have hfilt : ∀ (D : SSet.QCat.{w + 1})
      (F : (⟨spectra.{w}, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ D)
      (G : D ⟶ ⟨spectra.{w}, inferInstance⟩), IsPresentable.{w} D.obj →
        SSet.IsStableCategory D.obj → InfinityCat.Adjunction F G →
          SSet.PreservesSmallColimits.{w} F.hom →
            SSet.IsCardinalCompact.{w} ℵ₀ (F.hom.app _
              (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})) →
              PreservesFilteredColimits.{w} G.hom :=
    fun D F G _ hDs adj _ hFS K hK p c hfil hc => by
      exact (mapsToColimit_iff_isColimitCocone G.hom c).2
        (adj.preservesColimitsOfShape_of_point hUp hst hDs (hS L hL) hev hFS K hfil _ _
          (isColimitCocone_of_sset hc))
  have hSu : ∃ e : SSet.Edge SSet.kanComplexNerve.point.{w} (omegaInfinity.{w}.app _
      (L.app (op ⦋0⦌) SSet.kanComplexNerve.point.{w})), IsUniversalArrow omegaInfinity.{w} e := by
    obtain ⟨v, -, -, hv⟩ := hL
    obtain ⟨e, -, he⟩ := hv SSet.kanComplexNerve.point.{w}
    exact ⟨e, he⟩
  refine ⟨fun C hCq hC hCs => ?_, fun C₀ hsmall hC₀ => ?_,
    fun C₀ D₀ hC₀s hC₀ hD₀s hD₀ A B j k hj hk => ?_⟩
  · obtain ⟨a, η, ha, hη⟩ := exists_isUnitConstraint hC (hev C hCq hC hCs)
    exact ⟨a, η, ⟨ha, hη, hSu, ⟨hCq, hC⟩, hCs⟩, isStableTensorProduct_of_unit ha ⟨η, hη⟩ hC hCs hev⟩
  · have := hC₀.quasicategory
    have : SSet.Quasicategory C₀.op := SSet.JoyalHorn.quasicategory_op
    have : ∀ n, Small.{w} (C₀.op.obj n) := fun n => inferInstanceAs (Small.{w} (C₀.obj _))
    obtain ⟨A, j, hj⟩ := exists_isIndCompletion C₀
    obtain ⟨A', j', hj'⟩ := exists_isIndCompletion C₀.op
    refine ⟨⟨A, A', j, j', hj, hj'⟩, exists_isMappingSpectrumFunctor hC₀ hst,
      fun A A' j j' hj hj' m hm => ?_⟩
    exact exists_isStableDuality_of_isIndCompletion hUp hst (hS L hL) hSu hev hC₀ hj hj' hm.1 hm.2.1
      (exists_isIndCompletion_rightExactFunctors
        (hasFiniteColimits_of_stable (isStableCategory_op hC₀))
        (InfinityFoundations.exists_isEquivalence_omegaInfinity_leftExact hC₀ hst) hm)
  · have := hC₀.quasicategory
    have := hD₀.quasicategory
    obtain ⟨_, hAp⟩ := IsIndCompletion.isPresentable.{w, w + 1} hj
      (hasFiniteColimits_of_stable hC₀)
    obtain ⟨_, hBp⟩ := IsIndCompletion.isPresentable.{w, w + 1} hk
      (hasFiniteColimits_of_stable hD₀)
    have hAs := IsIndCompletion.isStableCategory.{w, w + 1} hj hC₀
    have hBs := IsIndCompletion.isStableCategory.{w, w + 1} hk hD₀
    refine ⟨exists_isStableTensorProduct hAp hBp hBs, fun T P hP =>
      ⟨isCompactlyGeneratedBy_exteriorProducts hev hUp hst hfilt hj hk hAp hAs hBp hBs hP, ?_⟩⟩
    intro aU ηU aA ηA aB ηB aT ηT hu ha hb ht x x' y y' hx hy
    obtain ⟨hA, hB, h⟩ := exteriorEvaluations_isMappingObject hev hUp hst hfilt hj hk hAp hAs hBp
      hBs hP hu.1 ha.1 hb.1 ht.1 hu.2.1 ha.2.1 hb.2.1 ht.2.1 x x' y y' hx hy
    refine ⟨hA, hB, fun M N evA evB hevA hevB => ?_⟩
    obtain ⟨⟨ε, hε⟩, h⟩ := h M N evA evB hevA hevB
    exact ⟨⟨ε, hP, ⟨hu, ha, hb, ht⟩, ⟨hevA, hevB⟩, hε⟩, fun ε hε => h ε hε.2.2.2⟩

end InfinityCat
