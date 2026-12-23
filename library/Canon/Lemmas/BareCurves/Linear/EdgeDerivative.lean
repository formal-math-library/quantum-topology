/-
The derivative of solutions of Cauchy-Riemann equations along the edge of a half-plane.
-/
import Canon.Lemmas.BareCurves.Linear.EdgeEstimate

/-!
# The derivative along the edge

A map on a piece of the half-plane that is real on the edge has a real derivative along the edge.
At each point the derivative along the edge is bounded by the norms in `L⁴` of the derivative and of
the derivative of `∂ₛ + i ∂ₜ` along the edge.

## Main results

* `BareCurves.im_fderivWithin_eq_zero`: the derivative along the edge is real.
* `BareCurves.exists_norm_fderivWithin_le`: the bound.
-/

open Complex FloerAnalysis MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace BareCurves

variable {n : ℕ}

/-- The derivative along the edge of a map that is real there is real. -/
theorem im_fderivWithin_eq_zero {v : ℝ × ℝ → Fin n → ℂ} {t : ℝ}
    (hv : DifferentiableWithinAt ℝ v halfPlane (0, t)) (h : ∀ᶠ τ in 𝓝 t, ∀ k, (v (0, τ) k).im = 0)
    (k : Fin n) : (fderivWithin ℝ v halfPlane (0, t) (0, 1) k).im = 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) (0, 1) t :=
    (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)
  have h2 : HasDerivAt (fun τ : ℝ => v (0, τ)) (fderivWithin ℝ v halfPlane (0, t) (0, 1)) t :=
    hv.hasFDerivWithinAt.comp_hasDerivAt t h1 (Eventually.of_forall fun τ => le_refl (0 : ℝ))
  have h3 := (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ)
    k)).hasFDerivAt.comp_hasDerivAt t h2
  exact h3.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq (h.mono fun τ hτ => hτ k))

/-- **The derivative along the edge** at a point is bounded by norms in `L⁴`. -/
theorem exists_norm_fderivWithin_le (n : ℕ) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ halfPlane) {r : ℝ}
    (hr : 0 < r) : ∃ C : ℝ≥0, ∀ (v : ℝ × ℝ → Fin n → ℂ) (M : ℝ≥0),
      ContDiffOn ℝ ∞ v (halfPlane ∩ ball q₀ r) →
      (∀ t k, ((0 : ℝ), t) ∈ ball q₀ r → (v (0, t) k).im = 0) →
      eLpNorm (fderivWithin ℝ v halfPlane) 4 (volume.restrict (halfPlane ∩ ball q₀ r)) ≤ M →
      eLpNorm (fun q => fderivWithin ℝ (fun q' => fderivWithin ℝ v halfPlane q' (1, 0) +
        I • fderivWithin ℝ v halfPlane q' (0, 1)) halfPlane q (0, 1)) 4
          (volume.restrict (halfPlane ∩ ball q₀ r)) ≤ M →
      ‖fderivWithin ℝ v halfPlane q₀ (0, 1)‖ ≤ C * M := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_fderiv_lipschitz_le n
  obtain ⟨C₂, hC₂⟩ := exists_norm_sub_le (Fin n → ℂ) hq₀ hr
  let φ : ContDiffBump q₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, ∀ q, ‖fderiv ℝ φ q‖ ≤ B := by
    obtain ⟨B, hB⟩ := (φ.contDiff (n := 1)).continuous_fderiv (by simp)
      |>.bounded_above_of_compact_support (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
    exact ⟨B.toNNReal, fun q => (hB q).trans (Real.le_coe_toNNReal B)⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, (R : ℝ) = √r := ⟨⟨√r, Real.sqrt_nonneg r⟩, rfl⟩
  refine ⟨C₂ * (C₁ * (1 + 2 * B)) * R, fun v M hv hb h1 h2 => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = halfPlane ∩ ball q₀ r := ⟨_, rfl⟩
  rw [← hA] at hv h1 h2
  have hAn : ∀ q ∈ A, A ∈ 𝓝[halfPlane] q := fun q hq => by
    rw [hA] at hq ⊢
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hq.2))
  have hAp : A ⊆ halfPlane := hA ▸ inter_subset_left
  have hv' : ∀ q ∈ A, ContDiffWithinAt ℝ ∞ v halfPlane q := fun q hq =>
    (hv q hq).mono_of_mem_nhdsWithin (hAn q hq)
  have hd : ∀ q ∈ A, ContDiffWithinAt ℝ ∞ (fderivWithin ℝ v halfPlane) halfPlane q := fun q hq =>
    (hv' q hq).fderivWithin_right (m := ∞) uniqueDiffOn_halfPlane (by simp) (hAp hq)
  have hφ0 : ∀ q ∈ halfPlane, q ∉ A → φ =ᶠ[𝓝 q] 0 := fun q hq hqA => by
    refine notMem_tsupport_iff_eventuallyEq.1 fun h => hqA ?_
    rw [φ.tsupport_eq] at h
    exact hA ▸ ⟨hq, closedBall_subset_ball (half_lt_self hr) h⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ → Fin n → ℂ,
    u = fun q => φ q • fderivWithin ℝ v halfPlane q (0, 1) := ⟨_, rfl⟩
  have hu0 : ∀ q ∈ halfPlane, q ∉ A → u =ᶠ[𝓝 q] fun _ => 0 := fun q hq hqA => by
    filter_upwards [hφ0 q hq hqA] with r hr
    rw [hu]
    simp [hr]
  have huc : ContDiffOn ℝ 1 u halfPlane := fun q hq => by
    by_cases hqA : q ∈ A
    · rw [hu]
      exact (φ.contDiff.contDiffWithinAt (n := 1)).smul
        (((hd q hqA).clm_apply contDiffWithinAt_const).of_le (by simp))
    · exact contDiffWithinAt_const.congr_of_eventuallyEq
        ((hu0 q hq hqA).filter_mono nhdsWithin_le_nhds) (hu0 q hq hqA).self_of_nhds
  have hus : HasCompactSupport u := hu ▸ φ.hasCompactSupport.smul_right
  have hub : ∀ t k, (u (0, t) k).im = 0 := fun t k => by
    by_cases ht : ((0 : ℝ), t) ∈ A
    · have h3 := im_fderivWithin_eq_zero ((hv' _ ht).differentiableWithinAt (by simp)) (by
        have h4 : Continuous fun τ : ℝ => ((0 : ℝ), τ) := by fun_prop
        rw [hA] at ht
        filter_upwards [h4.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ht.2)] with τ hτ k
        exact hb τ k hτ) k
      simp [hu, h3]
    · rw [(hu0 (0, t) (le_refl (0 : ℝ)) ht).self_of_nhds]
      rfl
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith huc hus
  have h3 := hC₁ u K hK hus hub
  have hAm : MeasurableSet A := hA ▸ isClosed_halfPlane.measurableSet.inter
    isOpen_ball.measurableSet
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → Fin n → ℂ, G = fun q => fderivWithin ℝ (fun q' =>
    fderivWithin ℝ v halfPlane q' (1, 0) + I • fderivWithin ℝ v halfPlane q' (0, 1))
      halfPlane q (0, 1) := ⟨_, rfl⟩
  rw [← hG] at h2
  obtain ⟨P, hP⟩ : ∃ P : Set (ℝ × ℝ), P = {z | 0 < z.1} := ⟨_, rfl⟩
  have hPn : ∀ q ∈ P, halfPlane ∈ 𝓝 q := fun q hq => by
    rw [hP] at hq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hq] with y hy
    exact le_of_lt hy
  -- the operator on the cut off derivative
  have h4 : ∀ q ∈ P, ‖fderiv ℝ u q (1, 0) + I • fderiv ℝ u q (0, 1)‖ ≤
      A.indicator (fun q => ‖G q‖ + 2 * B * ‖fderivWithin ℝ v halfPlane q‖) q := fun q hq => by
    have hqp : q ∈ halfPlane := mem_of_mem_nhds (hPn q hq)
    by_cases hqA : q ∈ A
    · have e1 := ((hd q hqA).differentiableWithinAt (by simp)).hasFDerivWithinAt
      obtain ⟨D, hD⟩ : ∃ D, D = fderivWithin ℝ (fderivWithin ℝ v halfPlane) halfPlane q := ⟨_, rfl⟩
      rw [← hD] at e1
      have e2 : G q = D (0, 1) (1, 0) + I • D (0, 1) (0, 1) := by
        have h5 := (ContinuousLinearMap.apply ℝ (Fin n → ℂ) ((1 : ℝ), (0 : ℝ)) +
          I • ContinuousLinearMap.apply ℝ (Fin n → ℂ) ((0 : ℝ), (1 : ℝ))).hasFDerivAt
            |>.comp_hasFDerivWithinAt q e1
        rw [hG]
        exact congrArg (fun L : ℝ × ℝ →L[ℝ] Fin n → ℂ => L (0, 1))
          (h5.fderivWithin (uniqueDiffOn_halfPlane q hqp))
      have e3 : D (1, 0) (0, 1) = D (0, 1) (1, 0) := by
        rw [hD]
        exact (hv' q hqA).isSymmSndFDerivWithinAt (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 le_top) uniqueDiffOn_halfPlane
          (subset_closure (mem_interior_iff_mem_nhds.2 (hPn q hq))) hqp _ _
      have e4 : ∀ e, fderiv ℝ u q e = φ q • D e (0, 1) +
          fderiv ℝ φ q e • fderivWithin ℝ v halfPlane q (0, 1) := fun e => by
        have h5 := (ContinuousLinearMap.apply ℝ (Fin n → ℂ) ((0 : ℝ), (1 : ℝ))).hasFDerivAt
            |>.comp_hasFDerivWithinAt q e1
        have h6 := (φ.contDiff (n := 1)).differentiable (by simp) q |>.hasFDerivAt.smul
          (h5.hasFDerivAt (hPn q hq))
        rw [hu]
        exact congrArg (fun L : ℝ × ℝ →L[ℝ] Fin n → ℂ => L e) h6.fderiv
      have e5 : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 → ‖fderiv ℝ φ q e • fderivWithin ℝ v halfPlane q (0, 1)‖ ≤
          B * ‖fderivWithin ℝ v halfPlane q‖ := fun e he => by
        rw [norm_smul]
        exact mul_le_mul (((fderiv ℝ φ q).le_of_opNorm_le_of_le (hB q) he).trans_eq (mul_one _))
          (((fderivWithin ℝ v halfPlane q).le_opNorm_of_le (by simp)).trans_eq (mul_one _))
          (norm_nonneg _) B.2
      have e6 : φ q • D (1, 0) (0, 1) + I • φ q • D (0, 1) (0, 1) = φ q • G q := by
        rw [e2, e3, smul_add, smul_comm I]
      have e7 : ‖φ q • G q‖ ≤ ‖G q‖ := by
        rw [norm_smul, Real.norm_of_nonneg φ.nonneg]
        exact mul_le_of_le_one_left (norm_nonneg _) φ.le_one
      have e8 := e5 (1, 0) (by simp)
      have e9 := e5 (0, 1) (by simp)
      rw [indicator_of_mem hqA, e4, e4, smul_add, add_add_add_comm, e6]
      refine (norm_add_le _ _).trans (add_le_add e7 ((norm_add_le _ _).trans ?_))
      rw [norm_smul I, norm_I, one_mul]
      linarith
    · rw [indicator_of_notMem hqA, (hu0 q hqp hqA).fderiv_eq]
      simp
  have h5 : eLpNorm (fun q => fderiv ℝ u q (1, 0) + I • fderiv ℝ u q (0, 1)) 4
      (volume.restrict P) ≤ (1 + 2 * B : ℝ≥0) * M := by
    have hdc : ContinuousOn (fderivWithin ℝ v halfPlane) A := fun q hq =>
      (hd q hq).continuousWithinAt.mono hAp
    have hGc : ContinuousOn G A := fun q hq => by
      have h6 : ContDiffWithinAt ℝ ∞ (fun q' => fderivWithin ℝ v halfPlane q' (1, 0) +
          I • fderivWithin ℝ v halfPlane q' (0, 1)) halfPlane q :=
        ((hd q hq).clm_apply contDiffWithinAt_const).add
          (((hd q hq).clm_apply contDiffWithinAt_const).const_smul I)
      rw [hG]
      exact ((h6.fderivWithin_right (m := ∞) uniqueDiffOn_halfPlane (by simp)
        (hAp hq)).continuousWithinAt.clm_apply continuousWithinAt_const).mono hAp
    calc _ ≤ eLpNorm (A.indicator fun q => ‖G q‖ + 2 * B * ‖fderivWithin ℝ v halfPlane q‖) 4
          (volume.restrict P) := by
          refine eLpNorm_mono_ae ?_
          filter_upwards [ae_restrict_mem (hP ▸ measurableSet_lt measurable_const measurable_fst)]
            with q hq
          exact (h4 q hq).trans (le_abs_self _)
      _ ≤ eLpNorm (fun q => ‖G q‖ + 2 * B * ‖fderivWithin ℝ v halfPlane q‖) 4
          (volume.restrict A) := by
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict hAm]
          exact eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (fun q => ‖G q‖) 4 (volume.restrict A) +
          eLpNorm (fun q => 2 * B * ‖fderivWithin ℝ v halfPlane q‖) 4 (volume.restrict A) :=
          eLpNorm_add_le (hGc.norm.aestronglyMeasurable hAm)
            ((continuousOn_const.mul hdc.norm).aestronglyMeasurable hAm) (by norm_num)
      _ ≤ M + (2 * B : ℝ≥0) * M := by
          refine add_le_add ((eLpNorm_norm _).trans_le h2) ?_
          have h6 := eLpNorm_const_smul (2 * B : ℝ) (fun q => ‖fderivWithin ℝ v halfPlane q‖) 4
            (volume.restrict A)
          rw [eLpNorm_norm, Real.enorm_of_nonneg (by positivity)] at h6
          refine h6.trans_le (mul_le_mul' (le_of_eq ?_) h1)
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
          simp
      _ = _ := by
          push_cast
          ring
  have h6 : eLpNorm (fderivWithin ℝ u halfPlane) 4 (volume.restrict (halfPlane ∩ ball q₀ r)) ≤
      (C₁ * (1 + 2 * B) * M : ℝ≥0) := by
    rw [← hP] at h3
    calc _ = eLpNorm (fderiv ℝ u) 4 (volume.restrict (P ∩ A)) := by
          rw [← hA, show volume.restrict A = volume.restrict (P ∩ A) from
            Measure.restrict_congr_set (by
              filter_upwards [LP.ae_fst_ne_zero] with z hz
              exact propext ⟨fun h => ⟨hP ▸ lt_of_le_of_ne (hAp h) (Ne.symm hz), h⟩, fun h => h.2⟩)]
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem ((hP ▸ measurableSet_lt measurable_const
            measurable_fst : MeasurableSet P).inter hAm)] with q hq
          exact fderivWithin_of_mem_nhds (hPn q hq.1)
      _ ≤ eLpNorm (fderiv ℝ u) 4 (volume.restrict P) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
      _ ≤ _ := h3.trans ((mul_le_mul' le_rfl h5).trans_eq (by push_cast; ring))
  have h7 : ‖((3 * r / 4, 0) : ℝ × ℝ)‖ = 3 * r / 4 := by
    rw [Prod.norm_mk, norm_zero, Real.norm_of_nonneg (by positivity), max_eq_left (by positivity)]
  have h8 : q₀ + (3 * r / 4, 0) ∈ halfPlane ∩ ball q₀ r := by
    refine ⟨add_nonneg (show 0 ≤ q₀.1 from hq₀) (by positivity), ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, h7]
    linarith
  have h9 := hC₂ u _ (fun q hq => huc q hq.1) h6 _ h8 q₀ ⟨hq₀, mem_ball_self hr⟩
  have h10 : φ (q₀ + (3 * r / 4, 0)) = 0 := φ.zero_of_le_dist (by
    rw [dist_eq_norm, add_sub_cancel_left, h7]
    show r / 2 ≤ _
    linarith)
  have h11 : φ q₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
  rw [hu] at h9
  simp only [h10, h11, one_smul, zero_smul, sub_zero] at h9
  refine h9.trans ?_
  rw [sub_add_cancel_left, norm_neg, h7]
  have h12 : √(3 * r / 4) ≤ √r := Real.sqrt_le_sqrt (by linarith)
  push_cast
  rw [hR]
  calc _ ≤ (C₂ * (C₁ * (1 + 2 * B) * M) : ℝ) * √r := by gcongr
    _ = _ := by ring

end BareCurves

end
