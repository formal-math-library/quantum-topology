/-
The terms of the logarithm that enter a connected correlator.
-/
import Canon.Lemmas.Homfly.TorusKnot.Determined

/-!
# The terms of the logarithm in a connected correlator

The amplitude of a word of `h` letters is read off the first `h` terms of the logarithm of the
series of the invariants. When the empty diagram has the invariant `1` the series has the constant
term `1`, and no later term reaches the monomial of the word.

## Main results

* `ChecksLogarithmTerms.coeff_pow_eq_zero`: the later terms have the coefficient zero.
* `ChecksLogarithmTerms.connectedCorrelator_eq_sum`: with more terms the amplitude is the same.
-/

noncomputable section

open Homfly.TorusKnot SymmetricFunction

namespace ChecksLogarithmTerms

variable {K : Type*} [CommRing K] [Algebra ℚ K] {W : YoungDiagram → K} {h : ℕ}

/-- The constant term of the series is the invariant of the empty diagram. -/
theorem constantCoeff_generatingFunction (W : YoungDiagram → K) :
    MvPowerSeries.constantCoeff (generatingFunction W) = W ⊥ := by
  have hs : (YoungDiagram.finite_setOf_card (Finsupp.weight partWeight (0 : ℕ →₀ ℕ))).toFinset =
      {⊥} := by
    ext R
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, map_zero, Finset.mem_singleton]
    exact ⟨fun hR => YoungDiagram.ext (Finset.card_eq_zero.1 hR), fun hR => by subst hR; rfl⟩
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply,
    generatingFunction_eq_sum, hs, Finset.sum_singleton]
  have hbot : powerSumExpansion ⊥ = 1 := by
    rw [powerSumExpansion, SmallDiagrams.schur_bot, map_one]
  simp [hbot]

/-- A power of the series without its constant term has no monomial of fewer factors. -/
theorem coeff_pow_eq_zero (hW : W ⊥ = 1) (w : Fin h → ℕ+) {k : ℕ} (hk : h < k) :
    MvPowerSeries.coeff (∑ i, Finsupp.single ((w i : ℕ) - 1) 1)
      ((generatingFunction W - 1) ^ k) = 0 := by
  refine MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) ?_ ?_
  · rw [pow_one, map_sub, constantCoeff_generatingFunction, hW, map_one, sub_self]
  · simp only [map_sum, Finsupp.degree_single, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- The amplitude of a word of `h` letters is read off any number of terms from `h` on. -/
theorem connectedCorrelator_eq_sum (hW : W ⊥ = 1) (w : Fin h → ℕ+) {n : ℕ} (hn : h ≤ n) :
    connectedCorrelator W w =
      ((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun j k =>
          k.factorial * (j + 1) ^ k) •
        ∑ k ∈ Finset.Icc 1 n, ((-1) ^ (k + 1) / k : ℚ) •
          MvPowerSeries.coeff (∑ i, Finsupp.single ((w i : ℕ) - 1) 1)
            ((generatingFunction W - 1) ^ k) := by
  rw [connectedCorrelator]
  congr 1
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun k hk hk' => ?_
  rw [coeff_pow_eq_zero hW w (by simp only [Finset.mem_Icc] at hk hk'; omega), smul_zero]

end ChecksLogarithmTerms
