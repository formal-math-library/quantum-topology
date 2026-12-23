/-
Averages of series along the frames of one Lagrangian subspace.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameAverage

/-!
# Averages along all frames of a Lagrangian subspace

An average of a series along one frame of a Lagrangian subspace is its average along every other
one, for the quadratic weight in the new coordinates, and the constants of the Gaussian integrals
agree.

## Main results

* `FieldTheoryResults.BVBFV.IsFrameAverage.exists_of_frame`: the average along another frame.
-/

open scoped Manifold ContDiff Matrix
open BVBFV QuantisationTheory.BVBFV Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {L : Submodule ℝ (Bool × ι × ρ → ℝ)} {m m' : ℕ} {de : Fin m → ℤ} {de' : Fin m' → ℤ}
  {e f : Fin m → Bool × ι × ρ → ℝ} {e' f' : Fin m' → Bool × ι × ρ → ℝ}
  {q : Matrix (Fin m) (Fin m) ℝ} {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
  {Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}

/-- A graded symmetric matrix in new coordinates. -/
theorem congruence_symm {A : Matrix (Fin m) (Fin m') ℝ} (hA : ∀ t r, A t r ≠ 0 → de t = de' r)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (r s : Fin m') : (Aᵀ * q * A) r s = koszulSign ℝ (de' r) (de' s) * (Aᵀ * q * A) s r ∧
      (de' r + de' s ≠ 0 → (Aᵀ * q * A) r s = 0) := by
  have h (r s : Fin m') : (Aᵀ * q * A) r s = ∑ t, ∑ u, A t r * q t u * A u s := by
    rw [Matrix.mul_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
  refine ⟨?_, fun hrs => ?_⟩
  · rw [h, h, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : A t r = 0
    · simp [h1]
    by_cases h2 : A u s = 0
    · simp [h2]
    rw [(hq t u).1, hA t r h1, hA u s h2]
    ring
  · rw [h]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : A t r = 0
    · simp [h1]
    by_cases h2 : A u s = 0
    · simp [h2]
    rw [(hq t u).2 (by rwa [hA t r h1, hA u s h2]), mul_zero, zero_mul]

/-- **An average along one frame of a Lagrangian subspace is one along every other frame**, with the
same constant. -/
theorem IsFrameAverage.exists_of_frame (hF : F ∈ formalFunctions _ StateRing)
    (h : IsFrameAverage M L F Ψ de e f q) (hL : IsLagrangianFrame n deg M L de' e' f') :
    ∃ q', IsFrameAverage M L F Ψ de' e' f' q' ∧
      ∀ (σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ)
        (σ' : (Bool × ι × ρ') ⊕ Fin m' ⊕ Fin m' ≃ Bool × ι × ρ),
        (∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x)) →
        (∀ x, Even (coordinateDegree deg (σ' x)) ↔ Even (frameDegree deg' de' x)) →
        gaussianFactor de' q' (frameBerezinian deg' de' σ' M e' f') =
          gaussianFactor de q (frameBerezinian deg' de σ M e f) := by
  obtain ⟨hL₁, hdeg, horth, hdual, htop⟩ := h.frame
  obtain ⟨hL₂, hdeg', horth', hdual', htop'⟩ := hL
  have hspan := hL₁.trans hL₂.symm
  obtain rfl : m = m' := by
    have h1 := finrank_span_eq_card (linearIndependent_lines fun r s => (hdual r s).2)
    have h2 := finrank_span_eq_card (linearIndependent_lines fun r s => (hdual' r s).2)
    rw [Fintype.card_fin] at h1 h2
    rw [← h1, ← h2, hspan]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t r => coordinatePairing n deg (e' r) (f t)
  have hA : ∀ t r, A t r ≠ 0 → de t = de' r := fun t r h => by_contra fun hne => h
    (coordinatePairing_eq_zero_of_degrees (fun y => (hdeg' r y).1) (fun y => (hdeg t y).2)
      (by omega))
  have hee : ∀ r, e' r = ∑ t, A t r • e t := fun r =>
    eq_sum_of_mem_span_lines (fun r s => (hdual r s).2)
      (hspan ▸ Submodule.subset_span (Set.mem_range_self r))
  have hAdet : A.det ≠ 0 := by
    have h := congrArg Matrix.det (lineMatrix_mul_eq_one (fun r s => (hdual r s).2)
      (fun r s => (hdual' r s).2) hspan)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have hsymm := congruence_symm hA h.symm
  have hfac : frameFactor deg' de' F M e' (Aᵀ * q * A) =
      comap (lineChange _ de de' A) (frameFactor deg' de F M e q) := by
    rw [frameFactor, frameFactor, comap_mul,
      comap_exp _ (twist_neg_seriesQuadratic fun r s => (h.symm r s).2),
      comap_lineChange_fibreMap hF (fun r y => (hdeg r y).1) (fun r y => (hdeg' r y).1) hA hee,
      ← neg_one_smul StateRing (seriesQuadratic de q _), comap_smul,
      comap_lineChange_seriesQuadratic hA, neg_one_smul]
  have hmem := frameFactor_mem (deg' := deg') (M := M) (e := e) hF fun r s => (h.symm r s).1
  refine ⟨Aᵀ * q * A, ⟨⟨hL₂, hdeg', horth', hdual', htop'⟩, hsymm, ?_, fun r s => ?_, ?_⟩,
    fun σ σ' hσ hσ' => gaussianFactor_eq_of_lines σ σ' hdeg horth hdual htop hσ hdeg' horth' hdual'
      hσ' hspan fun r s => (h.symm r s).1⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hAdet h.det_ne_zero) hAdet
  · rw [hfac, comap_lineChange_cons hA hmem r 1, one_smul, map_sum]
    refine Finset.sum_eq_zero fun t _ => coeff_smul_eq_zero _ ?_
    rw [comap_lineChange_cons hA (insertion_mem hmem _) s 1, one_smul, map_sum]
    refine Finset.sum_eq_zero fun u _ => coeff_smul_eq_zero _ ?_
    rw [comap_nil]
    exact h.coeff_zero t u
  · have hu : IsUnit A.det := hAdet.isUnit
    have hqA : A * (Aᵀ * q * A)⁻¹ * Aᵀ = q⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
        Matrix.mul_one]
    intro l K
    rw [hfac]
    simp only [iterate_seriesContraction_comap_lineChange hA hqA hmem, comap_lineChange_map_param]
    exact h.average l K

end FieldTheoryResults.BVBFV
