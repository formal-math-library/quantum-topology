import Canon.InfinityCat.Localization
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.GapColimits
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.FurtherNotions.GluedExcision.LittleIntervals
import Canon.FurtherNotions.IsotopyEquivalences

/-!
# The disc-like subsets that contain both ends are cofinal up to isotopy

No disc-like open subset of `[-1, 1]` that contains both ends contains `(-1, 1)`, so these subsets
are not cofinal in the partially ordered set of all disc-like open subsets.  They are cofinal in the
∞-category that arises from it when isotopy equivalences are inverted.

## Main result

* `ComparisonTheorems.RelativeTensor.isCofinal_containsEnds_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat Set FactorizationHomology
  IntervalOp FurtherNotions.GluedExcision CobordismGeneral.Localisation

namespace ComparisonTheorems.RelativeTensor

/-- **The disc-like subsets that contain both ends are cofinal up to isotopy**: they are so in every
localization of all disc-like subsets at the isotopy equivalences. -/
theorem isCofinal_containsEnds_comp {D : SSet.{u + 1}}
    {L : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⟶ D}
    (hL : InfinityCat.IsLocalization L (IntervalModules.isotopyEquivalences (Icc (-1) 1))) :
    InfinityCat.IsCofinal (nerveMap Disc.containsEnds.ι ≫ L) := by
  have := hL.1
  have hL' := isLocalizationAt_mem_of_isLocalization hL
  have hinv {E : SSet.{u + 1}} [Quasicategory E] (d : D ⟶ E) {U U' : Disc.{u} (Icc (-1 : ℝ) 1)}
      (a : U ⟶ U') (ha : IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1) :
      IsInvertibleEdge (Edge.mk' ((L ≫ d).app (op ⦋1⦌) (ComposableArrows.mk₁ a))) :=
    (isInvertibleEdge_iff_edge _).2
      (LocalizationExistence.isInvertibleEdge_app d (hL'.1 (ComposableArrows.mk₁ a) ha))
  have key {E : SSet.{u + 1}} [Quasicategory E] {h : D ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
      (hh : IsColimitCocone h x) :
      IsColimitCocone ((nerveMap Disc.containsEnds.ι ≫ L) ▷ Δ[1] ≫ h) x := by
    rw [comp_whiskerRight, Category.assoc]
    refine (isColimitCocone_containsEnds_iff ?_ ?_).2
      ((isColimitCocone_whiskerRight_iff_of_isLocalizationAt hL' hh.1).2 hh)
    · rw [ι₁_comp_assoc, hh.1, comp_const]
    · rw [ι₀_comp_assoc]
      exact hinv _
  refine (Export.isCofinal_iff_o _).2 (KanExtensions.isCofinal_of_isContractible_underSlices _
    (KanExtensions.isContractible_underSlices_of_isCofinalForColimits fun E _ d =>
      ⟨⟨fun ⟨h, x, h₀, hh⟩ => ⟨_, x, by rw [ι₀_comp_assoc, h₀], key hh⟩,
        fun ⟨h, x, h₀, hh⟩ => ?_⟩, fun _ _ _ => key⟩))
  obtain ⟨c, hc₀, hc⟩ := (hasColimitAt_containsEnds_iff (x := x) (hinv d)).1
    ⟨h, by rw [h₀, Category.assoc], hh⟩
  obtain ⟨b, hb, hb'⟩ := exists_isColimitCocone_of_isLocalizationAt hL'
    isColimitCocone_const_disc hc fun e he => by
      rw [hc₀]
      exact LocalizationExistence.isInvertibleEdge_app d (hL'.1 e he)
  obtain ⟨b', h₀', hb''⟩ := hb.exists_of_areNaturallyEquivalent_of_apex (p' := d)
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL' ‹_›
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent (by
        rw [← hc₀, ← ι₀_comp_assoc]
        exact hb'.comp_left ι₀)))))
  exact ⟨b', x, h₀', hb''⟩

end ComparisonTheorems.RelativeTensor
