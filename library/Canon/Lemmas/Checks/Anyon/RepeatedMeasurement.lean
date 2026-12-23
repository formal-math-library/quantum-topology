/-
Projective measurements of a Hilbert space can be repeated.
-/
import Canon.Anyon.MeasurementOnly.Measurement
import Canon.Lemmas.Checks.InnerProductSpace.ProjectionLength
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal projective measurements

An orthogonal projective measurement of a unit vector of a Hilbert space has orthogonal subspaces as
outcomes.  The probability of an outcome is the squared length of the projection, and the state
after it is the unit vector in the direction of the projection.  So the measurement may be repeated:
the same outcome is then certain, every other one is impossible, and the state does not change.

## Main results

* `Checks.Anyon.postMeasurement_eq_iff`: the state after an outcome is a unit vector of the outcome
  space, and the only one whose product with the old state is the root of the probability.
* `Checks.Anyon.outcomeProbability_postMeasurement`: the measurement made again.
* `Checks.Anyon.sum_outcomeProbability`: the probabilities of a complete measurement.
-/

open Anyon
open scoped InnerProductSpace

namespace Checks.Anyon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v u : E}

section

variable {K L : Submodule ℂ E} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]

/-- The probability of an outcome is the squared length of the projection. -/
theorem outcomeProbability_eq_norm_sq (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    outcomeProbability (inner ℂ) K.starProjection v = ‖K.starProjection v‖ ^ 2 := by
  rw [outcomeProbability, ProjectionLength.inner_starProjection_self K]
  exact Complex.ofReal_re _

/-- The product of a state with its projection is real, and it is the probability of the
outcome. -/
theorem ofReal_outcomeProbability (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    (outcomeProbability (inner ℂ) K.starProjection v : ℂ) = ⟪v, K.starProjection v⟫_ℂ := by
  rw [outcomeProbability_eq_norm_sq, ProjectionLength.inner_starProjection_self]
  rfl

/-- The state after an outcome is the projection divided by its length. -/
theorem postMeasurement_eq (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    postMeasurement (inner ℂ) K.starProjection v =
      ((‖K.starProjection v‖⁻¹ : ℝ) : ℂ) • K.starProjection v := by
  rw [postMeasurement, outcomeProbability_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **The state after an outcome** of positive probability is the unit vector of the outcome space
whose product with the old state is the root of the probability. -/
theorem postMeasurement_eq_iff (hv : 0 < outcomeProbability (inner ℂ) K.starProjection v) :
    u = postMeasurement (inner ℂ) K.starProjection v ↔ u ∈ K ∧ ‖u‖ = 1 ∧
      ⟪u, v⟫_ℂ = √(outcomeProbability (inner ℂ) K.starProjection v) := by
  rw [outcomeProbability_eq_norm_sq] at hv ⊢
  rw [postMeasurement_eq, Real.sqrt_sq (norm_nonneg _)]
  have h0 : K.starProjection v ≠ 0 := fun h => by simp [h] at hv
  have h1 := norm_pos_iff.2 h0
  constructor
  · rintro rfl
    refine ⟨K.smul_mem _ (K.starProjection_apply_mem v), ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
    · rw [inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm,
        ProjectionLength.inner_starProjection_self K, RCLike.ofReal_eq_complex_ofReal,
        Complex.conj_ofReal, ← Complex.ofReal_mul, sq, inv_mul_cancel_left₀ h1.ne']
  · rintro ⟨hu, hu1, h⟩
    have h2 : ⟪u, K.starProjection v⟫_ℂ = ‖u‖ * ‖K.starProjection v‖ := by
      rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 hu, h, hu1]
      simp
    have h3 := inner_eq_norm_mul_iff.1 h2
    rw [hu1] at h3
    rw [Complex.ofReal_inv, eq_inv_smul_iff₀ (by exact_mod_cast h1.ne')]
    simpa using h3

/-- **A measurement that is repeated** gives the same outcome with certainty and leaves the state as
it is, and an orthogonal outcome is impossible. -/
theorem outcomeProbability_postMeasurement
    (hv : 0 < outcomeProbability (inner ℂ) K.starProjection v) (hKL : K ⟂ L) :
    outcomeProbability (inner ℂ) K.starProjection
        (postMeasurement (inner ℂ) K.starProjection v) = 1 ∧
      postMeasurement (inner ℂ) K.starProjection (postMeasurement (inner ℂ) K.starProjection v) =
        postMeasurement (inner ℂ) K.starProjection v ∧
      outcomeProbability (inner ℂ) L.starProjection
        (postMeasurement (inner ℂ) K.starProjection v) = 0 := by
  obtain ⟨h1, h2, -⟩ := (postMeasurement_eq_iff hv).1 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [outcomeProbability_eq_norm_sq, K.starProjection_eq_self_iff.2 h1, h2, one_pow]
  · rw [postMeasurement_eq, K.starProjection_eq_self_iff.2 h1, h2, inv_one, Complex.ofReal_one,
      one_smul]
  · rw [outcomeProbability_eq_norm_sq, L.starProjection_apply_eq_zero_iff.2 (hKL h1), norm_zero,
      zero_pow two_ne_zero]

end

/-- The probabilities of the outcomes of a complete measurement add up to `1`. -/
theorem sum_outcomeProbability {ι : Type*} [Fintype ι] {K : ι → Submodule ℂ E}
    [∀ i, CompleteSpace (K i)]
    (hK : OrthogonalFamily ℂ (fun i => K i) fun i => (K i).subtypeₗᵢ) (hK' : ⨆ i, K i = ⊤)
    (hv : ‖v‖ = 1) :
    ∑ i, outcomeProbability (inner ℂ) (K i).starProjection v = 1 := by
  have h := congrArg (inner ℂ v) (hK.sum_projection_of_mem_iSup v (hK' ▸ Submodule.mem_top))
  rw [inner_sum, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow] at h
  simp only [outcomeProbability_eq_norm_sq]
  simpa only [ProjectionLength.inner_starProjection_self, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_sum, Complex.ofReal_eq_one] using h

end Checks.Anyon
