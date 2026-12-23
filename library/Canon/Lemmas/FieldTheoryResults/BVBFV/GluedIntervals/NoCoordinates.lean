/-
Pushforwards of series without residual coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.NoCoordinates
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# Pushforwards without residual coordinates

Without residual coordinates there is nothing to integrate: a series is pushed forward to the same
series of boundary fields.

## Main results

* `FieldTheoryResults.BVBFV.GluedIntervals.isSeriesPushforward_noCoordinates_iff`
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV IntervalModel IntervalPropagator QuantisationTheory.BVBFV.SegmentGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.GluedIntervals

/-- A monomial that is one as a Laurent series is one as a constant series. -/
theorem C_hbarMonomial_eq_one {z : ℂ} {d : ℤ} (h : HahnSeries.single d z = (1 : LaurentSeries ℂ)) :
    (PowerSeries.C (hbarMonomial z d) : StateRing) = 1 := by
  rw [← map_one PowerSeries.C]
  congr 1
  refine LaurentPolynomial.ext fun e => ?_
  have h1 := congrArg (fun s : LaurentSeries ℂ => s.coeff e) h
  rw [coeff_hbarMonomial, show (1 : LaurentPolynomial ℂ) = hbarMonomial 1 0 by simp [hbarMonomial],
    coeff_hbarMonomial]
  rw [← HahnSeries.single_zero_one] at h1
  simp only [HahnSeries.coeff_single] at h1
  convert h1 using 2

/-- Without residual coordinates a series is pushed forward to itself. -/
theorem isSeriesPushforward_noCoordinates_iff {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {aPart : Set N}
    {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] [IsEmpty ρ] [IsEmpty ρ'] {deg : ρ → ℕ}
    {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    {Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    IsSeriesPushforward n aPart deg deg' M L F Ψ ↔ Ψ = fun l => F (l.map sameField) := by
  constructor
  · intro h
    obtain ⟨-, -, Ψ₀, z, d, hI, rfl⟩ := isSeriesPushforward_iff.1 h
    obtain ⟨hz, hΨ⟩ := fibreIntegral_noCoordinates ⟨L, hI⟩
    rw [C_hbarMonomial_eq_one hz, one_smul]
    exact funext hΨ
  · rintro rfl
    have : IsEmpty (Bool × ι × ρ) := ⟨fun x => isEmptyElim x.2.2⟩
    obtain ⟨L', hI⟩ := isFibreIntegral_noCoordinates (M := M) (deg' := deg') hF
    obtain rfl : L' = L := Subsingleton.elim _ _
    refine isSeriesPushforward_iff.2 ⟨hF, ⟨fun x => isEmptyElim x.2.2, fun v w => by
      simp [coordinatePairing]⟩, _, 1, 0, by rwa [HahnSeries.single_zero_one], ?_⟩
    rw [C_hbarMonomial_eq_one HahnSeries.single_zero_one, one_smul]

/-- The value at one of a constant series. -/
theorem valueAtOne_C {W : GradedSpace.{0}} {Φ : List W.Point → StateRing}
    {φ : List W.Point → LaurentSeries ℂ} (h : IsValueAtOne Φ φ) {l : List W.Point} {z : ℂ} {d : ℤ}
    (hl : Φ l = PowerSeries.C (hbarMonomial z d)) : φ l = HahnSeries.single d z := by
  ext e
  rw [(h l e).2, finsum_eq_single _ 0 fun K hK => by rw [hl, PowerSeries.coeff_C, if_neg hK]; rfl]
  rw [hl, PowerSeries.coeff_C, if_pos rfl, coeff_hbarMonomial, HahnSeries.coeff_single]
  split_ifs <;> rfl

end FieldTheoryResults.BVBFV.GluedIntervals

end
