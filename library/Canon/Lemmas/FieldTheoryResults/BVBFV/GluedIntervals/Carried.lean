/-
A residual field of a piece that survives the gluing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.CarriedField
import Canon.Lemmas.FieldTheoryResults.BVBFV.GluedIntervals.NoCoordinates

/-!
# A residual field that is carried over

The interval without an `A`-end is glued to one with an `A`-end at the seam.  The constant field of
the first piece is the one residual field of the whole.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.isSymplecticEmbedding_carried_iff`
* `FieldTheoryResults.BVBFV.GluedIntervals.exists_series_carried`
* `FieldTheoryResults.BVBFV.GluedIntervals.series_carried_eq`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

open CarriedField

variable {gf : GaugeFixing (interval (gluedPart (∅ : Set Ends) leftEnd))} (c : ResidualBases gf)
  {j : Fin (c.rank 0)} {M : Bool × Unit × c.gaugeData.Res → Bool × Unit × PairRes → ℝ} {r : ℝ}

/-- The pairing with the constant one on the second piece. -/
theorem isSeriesSeamPairing_carried_iff {F} :
    IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
      coordinateValue rightOne F ↔ IsCompositeSeamPairing gluing coordinateValue rightOne F := by
  have : Subsingleton gluing.S := inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  exact isSeriesSeamPairing_iff (seamContractible_point gluing (0 : EuclideanSpace ℝ (Fin 0))
    coordinateValue_mem one_mem) coordinateValue_mem one_mem

variable (hM : ∀ inA, M (inA, (), ⟨0, j⟩) (inA, (), Sum.inl constant) = bif inA then r else r⁻¹)

include hM in
/-- **The coordinate of the first piece becomes the sign of `r` times the coordinate of the
whole**, if the constant field of the whole is `r` times that of the piece. -/
theorem series_carried_eq {F L Ψ}
    (hF : IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
      coordinateValue rightOne F)
    (hI : IsSeriesPushforward 0 (interval (gluedPart (∅ : Set Ends) leftEnd)).aPart pairDeg
      c.gaugeData.deg M L F Ψ) (hr : r ≠ 0) :
    Ψ [glued c j] = algebraMap ℝ StateRing (|r|⁻¹ * r) := by
  obtain ⟨-, -, Ψ₀, z, d, hL, rfl⟩ := isSeriesPushforward_iff.1 hI
  obtain ⟨hκ, hv⟩ :=
    value_of_isFibreIntegral c hM (isSeriesSeamPairing_carried_iff.1 hF) ⟨L, hL⟩
  obtain ⟨rfl, rfl⟩ := (single_eq_single_iff (by simpa using hr)).1 hκ
  refine (congrArg (PowerSeries.C (hbarMonomial ((|r|⁻¹ : ℝ) : ℂ) 0) * ·) hv).trans ?_
  rw [map_mul]
  congr 1
  refine PowerSeries.ext fun K => ?_
  rw [PowerSeries.coeff_C, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_one]
  split_ifs
  · simp [hbarMonomial, Algebra.smul_def]
  · simp

/-- A matrix between the two single residual fields is symplectic if its entries are inverse. -/
theorem isSymplecticEmbedding_carried_iff {a b : ℝ}
    (hM : ∀ inA, M (inA, (), ⟨0, j⟩) (inA, (), Sum.inl constant) = bif inA then a else b)
    (hoff : ∀ inA x y, M (inA, (), x) (!inA, (), y) = 0) :
    IsSymplecticEmbedding 0 pairDeg c.gaugeData.deg M ↔ b * a = 1 := by
  obtain ⟨j', hj⟩ := exists_coordinate c
  replace hj : ∀ r : c.gaugeData.Res, r = ⟨0, j⟩ := fun r => (hj r).trans (hj _).symm
  let u : Unique c.gaugeData.Res := ⟨⟨⟨0, j⟩⟩, hj⟩
  let u' : Unique PairRes := ⟨⟨Sum.inl constant⟩, eq_constant⟩
  have hd : (default : c.gaugeData.Res) = ⟨0, j⟩ := rfl
  have hd' : (default : PairRes) = Sum.inl constant := rfl
  have h0 : ∀ (v : Bool × Unit × c.gaugeData.Res → ℝ) inA,
      (∑ x, v x • M x) (inA, (), Sum.inl constant) =
        v (inA, (), ⟨0, j⟩) * bif inA then a else b := fun v inA => by
    rw [Finset.sum_apply, Finset.sum_eq_single (inA, (), ⟨0, j⟩) (fun x _ hx => ?_)
      fun h => absurd (Finset.mem_univ _) h]
    · exact congrArg (v _ * ·) (hM inA)
    · obtain ⟨b, ⟨⟩, x⟩ := x
      obtain rfl : b = !inA := by
        cases b <;> cases inA <;> first | rfl | exact absurd (by rw [hj x]) hx
      refine mul_eq_zero_of_right _ ?_
      simpa using hoff (!inA) x (Sum.inl constant)
  have h1 : ∀ v w : Bool × Unit × c.gaugeData.Res → ℝ,
      coordinatePairing 0 pairDeg (∑ x, v x • M x) (∑ x, w x • M x) =
        b * a * coordinatePairing 0 c.gaugeData.deg v w := fun v w => by
    simp only [coordinatePairing, Fintype.sum_unique, hd, hd', h0, cond_true, cond_false]
    rw [Nat.cast_zero, zero_mul, zero_mul]
    ring
  refine ⟨fun h => ?_, fun h => ⟨fun x y hxy => ?_, fun v w => by rw [h1, h, one_mul]⟩⟩
  · have h2 := (h1 1 1).symm.trans (h.2 1 1)
    refine mul_right_cancel₀ ?_ (h2.trans (one_mul _).symm)
    simp [coordinatePairing, koszulSign]
  · obtain ⟨inA, ⟨⟩, x⟩ := x
    obtain ⟨inA', ⟨⟩, y⟩ := y
    obtain rfl | rfl : inA' = inA ∨ inA' = !inA := by cases inA <;> cases inA' <;> simp
    · refine absurd ?_ hxy
      rw [hj x, eq_constant y]
      cases inA' <;> rfl
    · exact hoff _ _ _

include hM in
/-- Such pushforwards exist. -/
theorem exists_series_carried (hr : r ≠ 0)
    (hoff : ∀ inA x y, M (inA, (), x) (!inA, (), y) = 0) : ∃ F L Ψ,
    IsSeriesSeamPairing (deg₁ := right.gaugeData.deg) (deg₂ := left.gaugeData.deg) gluing
      coordinateValue rightOne F ∧
    IsSeriesPushforward 0 (interval (gluedPart (∅ : Set Ends) leftEnd)).aPart pairDeg
      c.gaugeData.deg M L F Ψ := by
  obtain ⟨F, Ψ₀, z, hF, L, hL⟩ := exists_isFibreIntegral c hM hr hoff
  exact ⟨F, L, _, isSeriesSeamPairing_carried_iff.2 hF, isSeriesPushforward_iff.2
    ⟨hF.1, (isSymplecticEmbedding_carried_iff c hM hoff).2 (inv_mul_cancel₀ hr), Ψ₀, z, 0, hL, rfl⟩⟩

end FieldTheoryResults.BVBFV.GluedIntervals

end
