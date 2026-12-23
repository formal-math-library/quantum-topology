/-
The redshirt fields of two intervals glued at a point.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.Carried
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.Redshirt
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedSeries

/-!
# The redshirt fields of two intervals

The interval without an `A`-end is glued to one with an `A`-end at the seam.  If the other end is an
`A`-end as well, then the whole has no residual fields, and those of the pieces are all integrated
out.  Otherwise the constant field of the first piece is carried over, and there are no redshirt
fields.  In both cases the functionals of the pieces can be paired and pushed forward over the
redshirt fields.

## Main results

* `Supplements.exists_series_redshirt`, `Supplements.exists_series_carried`
-/

open Set
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.GluedIntervals IntervalModel IntervalPropagator
  QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open ComplementPair in
/-- The functionals of two intervals that glue to one without residual fields can be paired, and
pushed forward over the redshirt fields. -/
theorem exists_series_redshirt {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) univ))}
    (c : ResidualBases gf) (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ) :
    ∃ F Ψ, IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
        leftValue rightValue F ∧
      IsSeriesPushforward 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
        c.gaugeData.deg M (redshirtFields 0 pairDeg M) F Ψ := by
  have := ComplementPair.isEmpty_res c
  have : IsEmpty (Bool × Unit × c.gaugeData.Res) := ⟨fun x => isEmptyElim x.2.2⟩
  have hb := fun P : PolarisedManifold 0 => isResidualPairing_residualPairing P
  obtain ⟨_, C, f₂, f₁, rfl⟩ := exists_isReducedEmbedding gluing
  have hC : IsReducedEmbedding gluing (C.embedding f₂ f₁) := ⟨C, f₂, f₁, rfl⟩
  obtain ⟨L, hL⟩ := ZeroSection.exists_submodule C
  obtain ⟨F, hF⟩ := exists_pairing
  obtain ⟨Ψ₀, κ, hI⟩ := exists_isFibreIntegral_complementPair c hF (hb _) (hb _) (hb _)
    (hC.isCompatibleIdentification (hb _) (hb _) (hb _)) (ZeroSection.isLagrangianIn hL f₂ f₁)
    fun g v hv => ZeroSection.eq_zero_of_seamForm hL _ _ hv
  obtain ⟨z, -, rfl, -⟩ := value_of_isFibreIntegral c hF ⟨_, hI⟩
  have hM : redshirtFields 0 pairDeg M = _ :=
    (congrArg (redshirtFields 0 pairDeg) (Subsingleton.elim _ _)).trans
      (redshirtFields_eq_iSup (c₂ := left) (c₁ := right) (c := c) (ι := Unit) f₂ f₁ hL)
  rw [Subsingleton.elim (identificationMatrix left right c Unit (C.embedding f₂ f₁)) M] at hI
  refine ⟨F, _, isSeriesSeamPairing_redshirt_iff.2 hF, isSeriesPushforward_iff.2
    ⟨hF.1, ⟨fun x => isEmptyElim x, fun v w => by simp [coordinatePairing]⟩, Ψ₀, z, -1, ?_, rfl⟩⟩
  exact hM.symm ▸ hI

open CarriedField in
/-- The functionals of two intervals with a field that is carried over can be paired, and pushed
forward over the redshirt fields. -/
theorem exists_series_carried {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) leftEnd))}
    (c : ResidualBases gf) {j : Fin (c.rank 0)}
    {M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ} {r : ℝ}
    (hM : ∀ inA, M (inA, (), ⟨0, j⟩) (inA, (), Sum.inl constant) = bif inA then r else r⁻¹)
    (hr : r ≠ 0) (hoff : ∀ inA x y, M (inA, (), x) (!inA, (), y) = 0) :
    ∃ F Ψ, IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
        coordinateValue rightOne F ∧
      IsSeriesPushforward 0 (interval (gluedPart (∅ : Set Ends) leftEnd)).aPart pairDeg
        c.gaugeData.deg M (redshirtFields 0 pairDeg M) F Ψ := by
  obtain ⟨F, Ψ₀, z, hF, h⟩ := exists_isFibreIntegral_carriedField c hM hr hoff
  have hL : redshirtFields 0 pairDeg M = ⊥ := by
    obtain ⟨m, de, e, f, -, -, -, h₁, h₂, h₃, h₄, h₅, -⟩ := h
    refine redshirtFields_eq ⟨h₁, h₂, h₃, h₄, h₅⟩ fun v hv => ?_
    rw [(Submodule.mem_bot ℝ).1 hv]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨F, _, isSeriesSeamPairing_carried_iff.2 hF, isSeriesPushforward_iff.2
    ⟨hF.1, (isSymplecticEmbedding_carried_iff c hM hoff).2 (inv_mul_cancel₀ hr), Ψ₀, z, 0,
      hL ▸ h, rfl⟩⟩

end Supplements
