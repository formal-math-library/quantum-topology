/-
Semilinear equations with hills whose radii tend to zero.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Hills with small radii

The terms of semilinear equations with hills tend to the term without a hill as the radii of the
hills tend to zero.  They are Lipschitz near a point, uniformly in the radius.

## Main results

* `SemilinearFlow.exists_norm_hillTerm_sub_le`: the terms are uniformly Lipschitz.
* `SemilinearFlow.tendsto_hillTerm`: the limit.
-/

open Filter Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SemilinearFlow

/-- Hills are bounded by a multiple of their radius, and Lipschitz uniformly in it. -/
theorem exists_abs_hill_le {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hk1 : ∀ s, 1 ≤ s → k s = 0) :
    ∃ K ≥ 0, ∀ δ > 0, ∀ r s : ℝ, |k (r ^ 2 / δ ^ 2) * r| ≤ K * δ ∧
      |k (r ^ 2 / δ ^ 2) * r - k (s ^ 2 / δ ^ 2) * s| ≤ K * |r - s| := by
  have h0 {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) : k (x ^ 2) * x = 0 := by
    rw [hk1 _ ?_, zero_mul]
    rw [one_le_sq_iff_one_le_abs]
    exact (not_le.1 fun h => hx (abs_le.1 h)).le
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun x hx => h0 hx)
    ((hk.comp (contDiff_id.pow 2)).mul contDiff_id) one_ne_zero
  have h1 (δ : ℝ) (hδ : 0 < δ) (r : ℝ) :
      k (r ^ 2 / δ ^ 2) * r = δ * (k ((r / δ) ^ 2) * (r / δ)) := by
    rw [div_pow]
    field_simp
  refine ⟨K, K.2, fun δ hδ r s => ⟨?_, ?_⟩⟩
  · rw [h1 δ hδ, abs_mul, abs_of_pos hδ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hδ.le
    by_cases h2 : r / δ ∈ Icc (-1 : ℝ) 1
    · have h3 := hK.dist_le_mul (r / δ) 0
      simp only [Real.dist_eq, mul_zero, sub_zero] at h3
      exact h3.trans (mul_le_of_le_one_right K.2 (abs_le.2 h2))
    · rw [h0 h2, abs_zero]
      exact K.2
  · have h2 := mul_le_mul_of_nonneg_left (hK.dist_le_mul (r / δ) (s / δ)) hδ.le
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hδ, mul_left_comm,
      mul_div_cancel₀ _ hδ.ne'] at h2
    rwa [h1 δ hδ, h1 δ hδ, ← mul_sub, abs_mul, abs_of_pos hδ]

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup P]
  [NormedSpace ℝ P] {N : P → H → H} {ρ : H → ℝ} {E : H → H} {x : H}
  (hN : ContDiffAt ℝ 1 (fun p : P × H => N p.1 p.2) (0, x)) (hρ : ContDiffAt ℝ 1 ρ x)
  (hE : ContDiffAt ℝ 1 E x) {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k) (hk1 : ∀ s, 1 ≤ s → k s = 0)
  {ε : ℕ → P} {δ : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hδ : ∀ n, 0 < δ n)
  (hδ0 : Tendsto δ atTop (𝓝 0))
include hN hE hk hk1 hε hδ hδ0

/-- **Hills with small radii are small**: the terms with hills tend to the term without a hill. -/
theorem tendsto_hillTerm : Tendsto (fun p : ℕ × H => hillTerm N ρ E k (ε p.1, δ p.1) p.2)
    (atTop ×ˢ 𝓝 x) (𝓝 (N 0 x)) := by
  obtain ⟨K, -, hK⟩ := exists_abs_hill_le hk hk1
  have h1 : Tendsto (fun p : ℕ × H => N (ε p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (N 0 x)) :=
    hN.continuousAt.tendsto.comp ((hε.comp tendsto_fst).prodMk_nhds tendsto_snd)
  have h2 : Tendsto (fun p : ℕ × H => k (ρ p.2 ^ 2 / δ p.1 ^ 2) * ρ p.2) (atTop ×ˢ 𝓝 x) (𝓝 0) :=
    squeeze_zero_norm (fun p => (hK (δ p.1) (hδ p.1) (ρ p.2) 0).1)
      (by simpa using (hδ0.comp tendsto_fst).const_mul K)
  simpa [hillTerm] using h1.add (h2.smul (hE.continuousAt.tendsto.comp tendsto_snd))

include hρ in
/-- **The terms with hills are Lipschitz** near a point, uniformly in the radius. -/
theorem exists_norm_hillTerm_sub_le : ∃ L, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, ∀ z ∈ ball x r,
    ‖hillTerm N ρ E k (ε n, δ n) y - hillTerm N ρ E k (ε n, δ n) z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_hill_le hk hk1
  obtain ⟨K₁, s₁, hs₁, h₁⟩ := hN.exists_lipschitzOnWith
  obtain ⟨K₂, s₂, hs₂, h₂⟩ := hρ.exists_lipschitzOnWith
  obtain ⟨K₃, s₃, hs₃, h₃⟩ := hE.exists_lipschitzOnWith
  rw [nhds_prod_eq] at hs₁
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hs₁
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hV hs₂) (inter_mem hs₃
    (hE.continuousAt.norm.eventually_le_const (lt_add_one ‖E x‖))))
  refine ⟨K₁ + K * (K₃ + K₂ * (‖E x‖ + 1)), r, hr, ?_⟩
  filter_upwards [hε hU, hδ0.eventually_le_const one_pos] with n hn hn1 y hy z hz
  obtain ⟨⟨hy1, hy2⟩, hy3, hy4⟩ := hrV hy
  obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hrV hz
  have h4 := h₁.dist_le_mul _ (hUV (mk_mem_prod hn hy1)) _ (hUV (mk_mem_prod hn hz1))
  have h5 := h₂.dist_le_mul _ hy2 _ hz2
  have h6 := h₃.dist_le_mul _ hy3 _ hz3
  rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at h4
  rw [Real.dist_eq, dist_eq_norm] at h5
  rw [dist_eq_norm, dist_eq_norm] at h6
  have h7 := hK (δ n) (hδ n) (ρ y) (ρ z)
  set a := k (ρ y ^ 2 / δ n ^ 2) * ρ y
  set b := k (ρ z ^ 2 / δ n ^ 2) * ρ z
  have h8 : hillTerm N ρ E k (ε n, δ n) y - hillTerm N ρ E k (ε n, δ n) z =
      N (ε n) y - N (ε n) z + (a • (E y - E z) + (a - b) • E z) := by
    simp only [hillTerm]
    module
  have h9 : ‖a • (E y - E z)‖ ≤ K * (K₃ * ‖y - z‖) := by
    rw [norm_smul]
    exact mul_le_mul (h7.1.trans (mul_le_of_le_one_right hK0 hn1)) h6 (norm_nonneg _) hK0
  have h10 : ‖(a - b) • E z‖ ≤ K * (K₂ * ‖y - z‖) * (‖E x‖ + 1) := by
    rw [norm_smul]
    exact mul_le_mul (h7.2.trans (mul_le_mul_of_nonneg_left h5 hK0)) hz4 (norm_nonneg _)
      (by positivity)
  rw [h8]
  exact (norm_add_le _ _).trans ((add_le_add h4 ((norm_add_le _ _).trans
    (add_le_add h9 h10))).trans_eq (by ring))

end SemilinearFlow
