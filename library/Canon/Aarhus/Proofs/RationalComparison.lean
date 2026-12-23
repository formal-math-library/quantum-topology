import Canon.Aarhus.Proofs.LMOComparison
import Canon.LMO.NormalizedInvariant
import Canon.Lemmas.LMO.RationalSeries

/-!
# The comparison of the Århus integral with the LMO invariant over the rational numbers

Both invariants of a rational homology sphere are series of trivalent graphs with rational
coefficients.  The Århus integral is the LMO invariant rescaled by the order of the first homology.

## Main results

* `Aarhus.isValue_iff_isNormalizedValue`: the Århus integral is the rescaled LMO invariant.
* `Aarhus.exists_rational_eq_lmo`: the comparison for series with rational coefficients.
-/

open scoped Manifold

namespace Aarhus

open Jacobi

variable {M : BordismB.ClosedOrientedManifold 3}

/-- The first homology of a rational homology sphere has a finite order. -/
theorem firstHomologyOrder_ne_zero (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (Manifold3.firstHomologyOrder M.carrier : ℂ) ≠ 0 :=
  have := hM.2.2.2.2.2
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- **The Århus integral of a rational homology sphere is its rescaled LMO invariant**: the series
whose term of degree `n` is that of the LMO invariant divided by the `n`-th power of the order of
the first homology. -/
theorem isValue_iff_isNormalizedValue
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ) :
    IsValue M z ↔ LMO.IsNormalizedValue M z := by
  obtain ⟨⟨z₀, hz₀⟩, ⟨w₀, hw₀⟩, h⟩ := integral_eq_lmo_proved M hM
  have hne := firstHomologyOrder_ne_zero hM
  constructor
  · intro hz
    refine ⟨hM, w₀, hw₀, fun d => ?_⟩
    have := h z w₀ hz hw₀ d
    rw [inv_pow, eq_inv_smul_iff₀ (pow_ne_zero d hne)] at this
    exact this.symm
  · rintro ⟨-, w, hw, e⟩
    convert hz₀ using 1
    refine GradedCompletion.ext fun d => ?_
    rw [h z₀ w hz₀ hw d, inv_pow, eq_inv_smul_iff₀ (pow_ne_zero d hne)]
    exact (e d).symm

/-- **The comparison over the rational numbers.**  The Århus integral and the LMO invariant of a
rational homology sphere `M` are series `z` and `w` of trivalent graphs with rational coefficients,
each the only value, and the term of degree `n` of `z` is that of `w` divided by the `n`-th power of
the order of `H₁(M; ℤ)`. -/
theorem exists_rational_eq_lmo (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃ z w : Space.Completed ℚ,
      (∀ z', IsValue M z' ↔ z' = Space.Completed.baseChange (algebraMap ℚ ℂ) z) ∧
      (∀ w', LMO.IsValue M w' ↔ w' = Space.Completed.baseChange (algebraMap ℚ ℂ) w) ∧
      ∀ n : ℕ, GradedCompletion.component _ n z =
        (Manifold3.firstHomologyOrder M.carrier : ℚ)⁻¹ ^ n • GradedCompletion.component _ n w := by
  obtain ⟨⟨z₀, hz₀⟩, ⟨w₀, hw₀⟩, h⟩ := integral_eq_lmo_proved M hM
  have hne := firstHomologyOrder_ne_zero hM
  obtain ⟨z, hz⟩ := exists_baseChange_eq_of_isValue isReducedClosure_of_closesTo hz₀
  obtain ⟨k, L, hL, hS, hw⟩ := id hw₀
  obtain ⟨w, hw'⟩ := LMO.exists_baseChange_eq_omegaSeries M L hL hS
  have hw'' : Space.Completed.baseChange (algebraMap ℚ ℂ) w = w₀ := hw'.trans hw
  refine ⟨z, w, fun z' => ⟨fun hz' => ?_, fun e => e ▸ hz ▸ hz₀⟩,
    fun w' => ⟨fun hw' => ?_, fun e => e ▸ hw'' ▸ hw₀⟩, fun n => ?_⟩
  · rw [hz]
    exact GradedCompletion.ext fun d => (h z' w₀ hz' hw₀ d).trans (h z₀ w₀ hz₀ hw₀ d).symm
  · rw [hw'']
    exact GradedCompletion.ext fun d => smul_right_injective _
      (pow_ne_zero d (inv_ne_zero hne)) ((h z₀ w' hz₀ hw' d).symm.trans (h z₀ w₀ hz₀ hw₀ d))
  · refine Space.baseChange_rat_complex_injective ?_
    have := h z₀ w₀ hz₀ hw₀ n
    rw [← hz, ← hw'', Space.Completed.component_baseChange,
      Space.Completed.component_baseChange] at this
    rw [this, map_smulₛₗ]
    simp

end Aarhus
