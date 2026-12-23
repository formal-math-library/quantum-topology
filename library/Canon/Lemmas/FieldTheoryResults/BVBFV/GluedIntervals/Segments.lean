/-
Two segments glued at a point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.QuantisationTheory.BVBFV.CutInterval
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PairingValue
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.SegmentData
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.NoCoordinates

/-!
# Two segments glued at a point

The states of two segments are paired along the point between them and pushed forward to the fields
of the whole segment, which has no residual fields.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.exists_series_segments`
* `FieldTheoryResults.BVBFV.GluedIntervals.series_segments_eq`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

/-- Two segments with the `A`-representation at the left glue to one. -/
theorem gluedPart_leftEnd : gluedPart leftEnd leftEnd = leftEnd := by
  ext (u | u) <;> simp [gluedPart, outerEnds, leftEnd, Subsingleton.elim u 0]

/-- The glued segment has no residual fields. -/
theorem isEmpty_res_glued {gf : GaugeFixing (interval (gluedPart leftEnd leftEnd))}
    (c : ResidualBases gf) : IsEmpty c.gaugeData.Res := by
  revert gf
  rw [gluedPart_leftEnd]
  exact isEmpty_res

variable (c₀ : ResidualBases mixedGauge) {gf₂ gf₁ : GaugeFixing (interval leftEnd)}
  (c₂ : ResidualBases gf₂) (c₁ : ResidualBases gf₁) {s : Set Ends} (hs : s = leftEnd)
  (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s)) [Subsingleton G.S]
  {gf : GaugeFixing (interval s)} (c : ResidualBases gf)
  (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × (c₂.gaugeData.Res ⊕ c₁.gaugeData.Res) → ℝ)

include hs in
/-- The states of two segments can be paired and pushed forward over every subspace, as there are no
residual fields, without terms with vertices. -/
theorem _root_.Supplements.exists_series_segments (y : G.S) : ∃ F Ψ,
    (∀ l K, PowerSeries.coeff (K + 1) (Ψ l) = 0) ∧
    IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
      (segmentSeries c₀ c₂) (segmentSeries c₀ c₁) F ∧
    ∀ L, IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg)
      c.gaugeData.deg M L F Ψ := by
  subst hs
  have := isEmpty_res c₂
  have := isEmpty_res c₁
  have := isEmpty_res c
  obtain ⟨F, hF⟩ := exists_pairing_segments c₀ c₂ c₁ G y
  have h₂ := segmentSeries_mem c₀ c₂
  have h₁ := segmentSeries_mem c₀ c₁
  exact ⟨F, _, fun l K => coeff_pairing_succ c₀ c₂ c₁ G y hF _ K,
    (isSeriesSeamPairing_iff (seamContractible_point G y h₂ h₁) h₂ h₁).2 hF,
    fun _ => (isSeriesPushforward_noCoordinates_iff hF.1).2 rfl⟩

include hs in
/-- The states of two segments can be paired and pushed forward, without terms with vertices. -/
theorem exists_series_segments (y : G.S) : ∃ F L Ψ, (∀ l K, PowerSeries.coeff (K + 1) (Ψ l) = 0) ∧
    IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
      (segmentSeries c₀ c₂) (segmentSeries c₀ c₁) F ∧
    IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg)
      c.gaugeData.deg M L F Ψ := by
  obtain ⟨F, Ψ, h0, hF, h⟩ := Supplements.exists_series_segments c₀ c₂ c₁ hs G c M y
  exact ⟨F, ⊥, Ψ, h0, hF, h ⊥⟩

variable {y : G.S} (h₁ : G.seam₁ y = (Sum.inr 0 : Ends)) (h₂ : G.seam₂ y = (Sum.inl 0 : Ends))
  (hsign : pointSign G.seamOrientation y = 1)
  (ho₁ : G.outer (Sum.inl 0 : Ends) = Sum.inl (Sum.inl 0 : Ends))
  (ho₂ : G.outer (Sum.inr 0 : Ends) = Sum.inr (Sum.inr 0 : Ends))

include hs h₁ h₂ hsign ho₁ ho₂ in
/-- The result is one on no fields and `-i/ħ` times the values on a field at either end. -/
theorem series_segments_eq {F L Ψ}
    (hF : IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
      (segmentSeries c₀ c₂) (segmentSeries c₀ c₁) F)
    (hI : IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₂.gaugeData.deg c₁.gaugeData.deg)
      c.gaugeData.deg M L F Ψ)
    (α : sideForms 0 (interval s).N s 0) (β : sideForms 0 (interval s).N sᶜ 0) :
    Ψ [] = 1 ∧ Ψ [boundaryField c.gaugeData true α, boundaryField c.gaugeData false β] =
      PowerSeries.C (hbarMonomial (-Complex.I *
        ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) * (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1)) := by
  subst hs
  have := isEmpty_res c₂
  have := isEmpty_res c₁
  have := isEmpty_res c
  have m₂ := segmentSeries_mem c₀ c₂
  have m₁ := segmentSeries_mem c₀ c₁
  replace hF := (isSeriesSeamPairing_iff (seamContractible_point G y m₂ m₁) m₂ m₁).1 hF
  obtain rfl := (isSeriesPushforward_noCoordinates_iff hF.1).1 hI
  have hC : ∀ {l x}, PowerSeries.coeff 0 (F l) = x → F l = PowerSeries.C x := fun {l x} h => by
    refine PowerSeries.ext fun K => ?_
    rw [PowerSeries.coeff_C]
    rcases K with _ | K
    · rw [h, if_pos rfl]
    · rw [coeff_pairing_succ c₀ c₂ c₁ G y hF, if_neg K.succ_ne_zero]
  exact ⟨(hC (coeff_pairing_nil c₀ c₂ c₁ G y hF)).trans (map_one _),
    hC (coeff_pairing_pair c₀ c₂ c₁ G h₁ h₂ hsign ho₁ ho₂ rfl hF α β)⟩

end FieldTheoryResults.BVBFV.GluedIntervals

end
