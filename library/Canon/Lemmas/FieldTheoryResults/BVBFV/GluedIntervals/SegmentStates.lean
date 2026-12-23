/-
The states of segments and their multiples.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GraphSum
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Scaling
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.Segments
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# The states of segments

Without interaction a segment with one `A`-end has one state, which is its own pushforward.
Multiples of the states of two segments are glued to the product of the factors on no fields.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.isState_segment_iff`
* `FieldTheoryResults.BVBFV.GluedIntervals.isPushforward_segment`
* `FieldTheoryResults.BVBFV.GluedIntervals.exists_series_scaled`

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

variable (c₀ : ResidualBases mixedGauge) {gf : GaugeFixing (interval leftEnd)}
  (c : ResidualBases gf) {V : BFLikeTheory 0 (interval leftEnd).M (1 : Unit → ℤ)}
  (hV : V.toInteraction = FreeModel.freeFamily 0 Unit (interval leftEnd))

include hV in
/-- The segment has one state, as its torsion is one. -/
theorem isState_segment_iff {Ψ} :
    (ResidualSpace.ofBases c₀).IsState V Ψ ↔ Ψ = segmentSeries c₀ c₀ := by
  have := isEmpty_res c₀
  have hs : segmentSeries c₀ c₀ = segmentState c₀ := funext fun l => by
    refine congrArg (segmentState c₀) ?_
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
    obtain ⟨x | a, v⟩ := x
    · exact isEmptyElim x.2.2
    · rfl
  rw [isState_iff, hV, state_segment, hs]
  refine ⟨?_, fun h => ⟨1, 0, ?_, ?_⟩⟩
  · rintro ⟨z, e, h, rfl⟩
    rw [C_hbarMonomial_eq_one ((isTorsionFactor_segment_iff c₀).1 h)]
    exact one_smul _ _
  · rw [isTorsionFactor_segment_iff, HahnSeries.single_zero_one]
  · rw [C_hbarMonomial_eq_one HahnSeries.single_zero_one]
    exact h.trans (one_smul _ _).symm

include hV in
/-- The graphs of the segment give its state. -/
theorem graphSum_segment : (ResidualSpace.ofBases c₀).graphSum V = segmentSeries c₀ c₀ := by
  have := isEmpty_res c₀
  rw [ResidualSpace.graphSum_eq_feynmanState, hV]
  funext l
  refine congrArg (segmentState c₀) (Eq.symm ?_)
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
  obtain ⟨x | a, v⟩ := x
  · exact isEmptyElim x.2.2
  · rfl

/-- Every series on the segment is its own pushforward. -/
theorem isPushforward_segment {Ψ : List (c₀.gaugeData.variables Unit).Point → StateRing}
    (hΨ : Ψ ∈ formalFunctionals _ StateRing) (R L) :
    (ResidualSpace.ofBases c₀).IsPushforward (ResidualSpace.ofBases c₀) (ι := Unit) R L Ψ Ψ := by
  have := isEmpty_res c₀
  have : IsEmpty (ResidualSpace.ofBases c₀).Res := isEmpty_res c₀
  refine ⟨⟨fun b t => isEmptyElim t, fun t => isEmptyElim t, fun t => isEmptyElim t,
      fun u => isEmptyElim u, fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).1 _ _,
      fun q _ _ _ _ _ => @Subsingleton.elim _ (subsingleton_left q).2 _ _⟩,
    (isSeriesPushforward_noCoordinates_iff hΨ).2 (funext fun l => congrArg Ψ (Eq.symm ?_))⟩
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id l)
  obtain ⟨x | a, v⟩ := x
  · exact isEmptyElim x.2.2
  · rfl

/-- A multiple of the state of a segment. -/
def scaledSeries (z : ℂ) : List (c₀.gaugeData.variables Unit).Point → StateRing :=
  constantCoefficient z 0 • segmentSeries c₀ c₀

/-- It is a formal functional. -/
theorem scaledSeries_mem (z : ℂ) : scaledSeries c₀ z ∈ formalFunctionals _ StateRing :=
  Submodule.smul_mem _ _ (segmentSeries_mem c₀ c₀)

/-- With the factor one it is the state. -/
theorem scaledSeries_one : scaledSeries c₀ 1 = segmentSeries c₀ c₀ := by
  rw [scaledSeries, constantCoefficient, C_hbarMonomial_eq_one HahnSeries.single_zero_one, one_smul]

/-- Multiples of the states of two segments can be glued, with the product of the factors as the
value on no fields; the subspace is any, as there are no residual fields. -/
theorem _root_.Supplements.exists_series_scaled {s : Set Ends} (hs : s = leftEnd)
    (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s)) [Subsingleton G.S]
    {gf : GaugeFixing (interval s)} (c : ResidualBases gf)
    (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × (c₀.gaugeData.Res ⊕ c₀.gaugeData.Res) → ℝ)
    (y : G.S) (z₂ z₁ : ℂ) : ∃ F Ψ, (∀ l K, PowerSeries.coeff (K + 1) (Ψ l) = 0) ∧
      Ψ [] = PowerSeries.C (hbarMonomial (z₂ * z₁) 0) ∧
      IsSeriesSeamPairing (deg₁ := c₀.gaugeData.deg) (deg₂ := c₀.gaugeData.deg) G
        (scaledSeries c₀ z₂) (scaledSeries c₀ z₁) F ∧
      ∀ L, IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₀.gaugeData.deg c₀.gaugeData.deg)
        c.gaugeData.deg M L F Ψ := by
  subst hs
  have := isEmpty_res c₀
  have := isEmpty_res c
  obtain ⟨F, hF⟩ := exists_pairing_segments c₀ c₀ c₀ G y
  have h₂ := scaledSeries_mem c₀ z₂
  have h₁ := scaledSeries_mem c₀ z₁
  have hF' := QuantisationTheory.BVBFV.GluedState.isCompositeSeamPairing_smul G hF z₂ z₁ 0 0
  have hC : constantCoefficient z₂ 0 * constantCoefficient z₁ 0 =
      PowerSeries.C (hbarMonomial (z₂ * z₁) 0) := by
    simp [constantCoefficient, hbarMonomial]
  rw [hC] at hF'
  refine ⟨_, _, fun l K => ?_, ?_,
    (isSeriesSeamPairing_iff (seamContractible_point G y h₂ h₁) h₂ h₁).2 hF',
    fun _ => (isSeriesPushforward_noCoordinates_iff hF'.1).2 rfl⟩
  · rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, coeff_pairing_succ c₀ c₀ c₀ G y hF,
      mul_zero]
  · refine PowerSeries.ext fun K => ?_
    rw [List.map_nil, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
    rcases K with _ | K
    · rw [coeff_pairing_nil c₀ c₀ c₀ G y hF, mul_one, if_pos rfl]
    · rw [coeff_pairing_succ c₀ c₀ c₀ G y hF, mul_zero, if_neg K.succ_ne_zero]

/-- Multiples of the states of two segments can be glued, with the product of the factors as the
value on no fields. -/
theorem exists_series_scaled {s : Set Ends} (hs : s = leftEnd)
    (G : BoundaryGluing (interval leftEnd) (interval leftEnd) (interval s)) [Subsingleton G.S]
    {gf : GaugeFixing (interval s)} (c : ResidualBases gf)
    (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × (c₀.gaugeData.Res ⊕ c₀.gaugeData.Res) → ℝ)
    (y : G.S) (z₂ z₁ : ℂ) : ∃ F L Ψ, (∀ l K, PowerSeries.coeff (K + 1) (Ψ l) = 0) ∧
      Ψ [] = PowerSeries.C (hbarMonomial (z₂ * z₁) 0) ∧
      IsSeriesSeamPairing (deg₁ := c₀.gaugeData.deg) (deg₂ := c₀.gaugeData.deg) G
        (scaledSeries c₀ z₂) (scaledSeries c₀ z₁) F ∧
      IsSeriesPushforward 0 (interval s).aPart (Sum.elim c₀.gaugeData.deg c₀.gaugeData.deg)
        c.gaugeData.deg M L F Ψ := by
  obtain ⟨F, Ψ, h0, h1, hF, h⟩ := Supplements.exists_series_scaled c₀ hs G c M y z₂ z₁
  exact ⟨F, ⊥, Ψ, h0, h1, hF, h ⊥⟩

end FieldTheoryResults.BVBFV.GluedIntervals

end
