/-
Small boxes of three-space at a node.
-/
import Canon.Lemmas.BareCurves.NodeBoxes

/-!
# Small boxes

A smooth family of maps of three-space with an invertible derivative gives coordinates on small
cubes.

## Main results

* `BareCurves.exists_isNodeBox`: the cubes.
-/

open Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Small boxes** from a family of maps of space. -/
theorem exists_isNodeBox {Θ : ℝ × R3 → R3} (hΘ : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Θ q) {e : ℤˣ}
    (he : 0 < (e : ℝ) * (fderiv ℝ (fun p => Θ (0, p)) 0).det) {O : Set R3} (hO : O ∈ 𝓝 (Θ 0)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ r, |r| ≤ δ₀ → IsNodeBox e O fun p => Θ (r, δ • p) := by
  have h0 : ContDiffAt ℝ ∞ Θ 0 := hΘ.self_of_nhds
  let A (q : ℝ × R3) : R3 →L[ℝ] R3 := (fderiv ℝ Θ q).comp (ContinuousLinearMap.inr ℝ ℝ R3)
  -- the derivative in the directions of space
  have hA {r δ : ℝ} {p : R3} (h : ContDiffAt ℝ ∞ Θ (r, δ • p)) :
      HasFDerivAt (fun p => Θ (r, δ • p)) (δ • A (r, δ • p)) p := by
    have h1 : HasFDerivAt (fun p : R3 => (r, δ • p)) (δ • ContinuousLinearMap.inr ℝ ℝ R3) p := by
      refine ((hasFDerivAt_const r p).prodMk ((hasFDerivAt_id p).const_smul δ)).congr_fderiv ?_
      ext v <;> simp
    refine ((h.differentiableAt (by simp)).hasFDerivAt.comp p h1).congr_fderiv ?_
    simp [A]
  have hA0 : fderiv ℝ (fun p => Θ (0, p)) 0 = A 0 := by
    have h1 := hA (r := 0) (δ := 1) (p := 0) (by rw [smul_zero]; exact h0)
    simp only [one_smul] at h1
    exact h1.fderiv
  rw [hA0] at he
  have hAc : ContinuousAt A 0 :=
    ((h0.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  -- the map is injective
  let B := (A 0).toContinuousLinearEquivOfDetNeZero (right_ne_zero_of_mul he.ne')
  obtain ⟨K, hK, hKA⟩ : ∃ K > 0, ∀ v, ‖v‖ ≤ K * ‖A 0 v‖ := by
    refine ⟨‖(B.symm : R3 →L[ℝ] R3)‖ + 1, by positivity, fun v => ?_⟩
    have h1 := (B.symm : R3 →L[ℝ] R3).le_opNorm (B v)
    rw [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h1 := (h0.hasStrictFDerivAt (by simp)).isLittleO.def (c := (2 * K)⁻¹) (by positivity)
  have h2 : ∀ᶠ q in 𝓝 (0 : ℝ × R3), ContDiffAt ℝ ∞ Θ q ∧ 0 < (e : ℝ) * (A q).det ∧ Θ q ∈ O :=
    hΘ.and (((continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp
      hAc)).eventually_const_lt he).and (h0.continuousAt.eventually hO))
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ρ', hρ', h4⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨min ρ ρ' / 32, by positivity, fun δ hδ hδ₀ r hr => ?_⟩
  have hm {p : R3} (hp : p ∈ nodeCube) : dist (r, δ • p) (0 : ℝ × R3) < min ρ ρ' := by
    have h5 : ‖p‖ ≤ 16 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      have h6 (k : Fin 3) : p k ^ 2 < 64 := by
        have := abs_lt.1 (hp k)
        nlinarith
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith [h6 0, h6 1, h6 2]
    have h6 : 0 < min ρ ρ' := by positivity
    rw [dist_zero_right]
    refine max_lt (hr.trans_lt (by linarith)) ?_
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith [norm_nonneg p]
  have hq {p : R3} (hp : p ∈ nodeCube) := h4 ((hm hp).trans_le (min_le_right _ _))
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp p' hp' h => ?_, fun p hp => (hq hp).2.2⟩
  · exact ((hq hp).1.comp p (contDiffAt_const.prodMk
      (contDiffAt_id.const_smul δ))).contDiffWithinAt
  · have h5 : (δ • A (r, δ • p)).det = δ ^ 3 * (A (r, δ • p)).det :=
      (LinearMap.det_smul δ (A (r, δ • p) : R3 →ₗ[ℝ] R3)).trans (by rw [finrank_euclideanSpace_fin])
    rw [(hA (hq hp).1).fderiv, h5, mul_left_comm]
    exact mul_pos (by positivity) (hq hp).2.1
  · have h5 := h3 (y := ((r, δ • p), (r, δ • p')))
      (max_lt ((hm hp).trans_le (min_le_left _ _)) ((hm hp').trans_le (min_le_left _ _)))
    have h6 : ((r, δ • p) - (r, δ • p') : ℝ × R3) =
        ContinuousLinearMap.inr ℝ ℝ R3 (δ • (p - p')) := by simp [smul_sub]
    have h7 : Θ (r, δ • p) = Θ (r, δ • p') := h
    simp only [h7, sub_self, zero_sub, norm_neg, h6] at h5
    set v := δ • (p - p')
    have h8 : ‖A 0 v‖ ≤ (2 * K)⁻¹ * ‖v‖ := h5.trans_eq (by simp)
    have h9 : ‖v‖ ≤ K * ((2 * K)⁻¹ * ‖v‖) := (hKA v).trans (by gcongr)
    have h10 : K * ((2 * K)⁻¹ * ‖v‖) = ‖v‖ / 2 := by field_simp
    have h11 : v = 0 := norm_le_zero_iff.1 (by linarith)
    exact sub_eq_zero.1 ((smul_eq_zero.1 h11).resolve_left hδ.ne')

end BareCurves
