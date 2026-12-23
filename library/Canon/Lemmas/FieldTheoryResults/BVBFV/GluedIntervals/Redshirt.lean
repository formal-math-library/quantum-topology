/-
Two intervals whose residual fields are all integrated out.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.ComplementPair
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.NoCoordinates

/-!
# Two intervals whose residual fields are integrated out

The interval without an `A`-end is glued to the one with two of them.  The whole has no residual
fields, so those of the pieces are all integrated out.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.exists_series_redshirt`
* `FieldTheoryResults.BVBFV.GluedIntervals.series_redshirt_sq`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

open ComplementPair

variable {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) univ))} (c : ResidualBases gf)
  (M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ)

/-- The functionals of one vertex are paired by their product, as nothing sits on the seam. -/
theorem isSeriesSeamPairing_redshirt_iff {F} :
    IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
      leftValue rightValue F ↔ IsCompositeSeamPairing gluing leftValue rightValue F := by
  have : Subsingleton gluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  have h₂ : leftValue ∈ formalFunctionals _ StateRing :=
    Submodule.smul_mem _ _ (residualValue_mem _ _)
  have h₁ : rightValue ∈ formalFunctionals _ StateRing := residualValue_mem _ _
  exact isSeriesSeamPairing_iff
    (seamContractible_point gluing (0 : EuclideanSpace ℝ (Fin 0)) h₂ h₁) h₂ h₁

/-- They can be paired and pushed forward. -/
theorem exists_series_redshirt : ∃ F L Ψ,
    IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
      leftValue rightValue F ∧
    IsSeriesPushforward 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
      c.gaugeData.deg M L F Ψ := by
  have := ComplementPair.isEmpty_res c
  have : IsEmpty (Bool × Unit × c.gaugeData.Res) := ⟨fun x => isEmptyElim x.2.2⟩
  obtain ⟨F, hF⟩ := exists_pairing
  obtain ⟨-, -, -, Φ, -, -, -, -, Ψ₀, κ, L, hL⟩ := ComplementPair.exists_isFibreIntegral c hF
  obtain ⟨z, -, rfl, -⟩ := value_of_isFibreIntegral c hF ⟨L, hL⟩
  rw [Subsingleton.elim (identificationMatrix left right c Unit Φ) M] at hL
  exact ⟨F, L, _, isSeriesSeamPairing_redshirt_iff.2 hF, isSeriesPushforward_iff.2
    ⟨hF.1, ⟨fun x => isEmptyElim x, fun v w => by simp [coordinatePairing]⟩, Ψ₀, z, -1, hL, rfl⟩⟩

/-- **The integral of the product of the two coordinates is one up to sign.** -/
theorem series_redshirt_sq {F L Ψ}
    (hF : IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
      leftValue rightValue F)
    (hI : IsSeriesPushforward 0 (interval (gluedPart (∅ : Set Ends) univ)).aPart pairDeg
      c.gaugeData.deg M L F Ψ) :
    ((PowerSeries.coeff 1 (Ψ [])).coeff 0) ^ 2 = 1 := by
  obtain ⟨-, -, Ψ₀, z, d, hL, rfl⟩ := isSeriesPushforward_iff.1 hI
  obtain ⟨z', hz', hκ, h1, -⟩ :=
    value_of_isFibreIntegral c (isSeriesSeamPairing_redshirt_iff.1 hF) ⟨L, hL⟩
  obtain ⟨rfl, rfl⟩ := (single_eq_single_iff hz').1 hκ
  rw [Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul, hbarMonomial,
    ← LaurentPolynomial.single_eq_C_mul_T, show (0 : ℤ) = -1 + 1 from rfl,
    AddMonoidAlgebra.coeff_single_mul_add]
  exact h1

end FieldTheoryResults.BVBFV.GluedIntervals

end
