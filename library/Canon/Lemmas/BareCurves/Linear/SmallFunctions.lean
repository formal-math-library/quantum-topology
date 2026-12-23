/-
Small functions on a surface with boundary that have a given derivative at a point.
-/
import Canon.Lemmas.BareCurves.Linear.EdgeSlope
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Small functions with a given derivative

In dimension two functions with a given derivative at a point can be small together with their
derivative in `L⁴`.

## Main results

* `BareCurves.exists_small_realFunction`: such functions, holomorphic near the point, that vanish
  off a given neighbourhood of the point.
-/

open Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- The complex coordinate `t - i s` of the half-plane, which is real on the edge. -/
def edgeCoord : ℝ × ℝ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem edgeCoord_apply (q : ℝ × ℝ) : edgeCoord q = q.2 - Complex.I * q.1 := rfl

/-- Small functions on the plane that are given near a point. -/
private theorem exists_small_function (q₀ : ℝ × ℝ) (c : Fin n → ℂ) {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀)
    (hε : 0 < ε) : ∃ W : ℝ × ℝ → Fin n → ℂ, ContDiff ℝ ∞ W ∧ (∀ q ∉ ball q₀ δ₀, W q = 0) ∧
      (W =ᶠ[𝓝 q₀] fun q => edgeCoord (q - q₀) • c) ∧ (∀ q, ‖W q‖ ≤ ε) ∧
      eLpNorm (fderiv ℝ W) 4 volume ≤ ENNReal.ofReal ε ∧
      (q₀.1 = 0 → ∀ t, ∃ r : ℝ, W (0, t) = r • c) := by
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ → Fin n → ℂ, Ψ = fun q => φ q • edgeCoord q • c := ⟨_, rfl⟩
  have hs : ContDiff ℝ ∞ Ψ := hΨ ▸ φ.contDiff.smul (edgeCoord.contDiff.smul contDiff_const)
  have hsc : HasCompactSupport Ψ := hΨ ▸ φ.hasCompactSupport.smul_right
  have h0 (q : ℝ × ℝ) (hq : 1 ≤ ‖q‖) : Ψ q = 0 := by
    rw [hΨ]
    simp only [φ.zero_of_le_dist (show (1 : ℝ) ≤ dist q 0 by rwa [dist_zero_right]), zero_smul]
  obtain ⟨B, hB⟩ := hs.continuous.bounded_above_of_compact_support hsc
  obtain ⟨B', hB'⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsc.fderiv (𝕜 := ℝ))
  obtain ⟨δ, ⟨⟨h1, h2⟩, h3⟩, hδ⟩ : ∃ δ : ℝ, ((δ ≤ δ₀ ∧ δ * B ≤ ε) ∧ ENNReal.ofReal B' *
      (ENNReal.ofReal (δ ^ 2) * volume (ball (0 : ℝ × ℝ) 1)) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal ε) ∧
        0 < δ := by
    have e1 : Tendsto (fun δ : ℝ => ENNReal.ofReal B' *
        (ENNReal.ofReal (δ ^ 2) * volume (ball (0 : ℝ × ℝ) 1)) ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
      have e2 : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ ^ 2)) (𝓝 0) (𝓝 0) := by
        have e3 := (ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto (0 : ℝ)
        simpa [Function.comp_def] using e3
      have e4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B') (((ENNReal.Tendsto.mul_const e2
        (b := volume (ball (0 : ℝ × ℝ) 1)) (Or.inr measure_ball_lt_top.ne)).ennrpow_const
          (1 / 4 : ℝ))) (Or.inr ENNReal.ofReal_ne_top)
      simpa using e4
    have e2 : ∀ᶠ δ : ℝ in 𝓝 0, δ * B ≤ ε := by
      have e3 : Tendsto (fun δ : ℝ => δ * B) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_mul_const B).tendsto 0
      exact e3.eventually_le_const hε
    exact ((((eventually_le_nhds hδ₀).and e2).and (e1.eventually_le_const
      (ENNReal.ofReal_pos.2 hε))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hfd (q : ℝ × ℝ) : fderiv ℝ (fun q => δ • Ψ (δ⁻¹ • (q - q₀))) q =
      fderiv ℝ Ψ (δ⁻¹ • (q - q₀)) := by
    have e1 := ((hs.differentiable (by simp) _).hasFDerivAt.comp q
      (((hasFDerivAt_id q).sub_const q₀).const_smul δ⁻¹)).const_smul δ
    refine e1.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
    change δ • fderiv ℝ Ψ (δ⁻¹ • (q - q₀)) (δ⁻¹ • v) = _
    rw [map_smul, smul_inv_smul₀ hδ.ne']
  have hn (q : ℝ × ℝ) : ‖δ⁻¹ • (q - q₀)‖ = δ⁻¹ * ‖q - q₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ⟨fun q => δ • Ψ (δ⁻¹ • (q - q₀)), ?_, fun q hq => ?_, ?_, fun q => ?_, ?_, fun hq₀ t => ?_⟩
  · exact (hs.comp ((contDiff_id.sub contDiff_const).const_smul _)).const_smul _
  · change δ • Ψ (δ⁻¹ • (q - q₀)) = 0
    rw [h0, smul_zero]
    rw [mem_ball_iff_norm, not_lt] at hq
    rw [hn, ← div_eq_inv_mul, one_le_div hδ]
    exact h1.trans hq
  · filter_upwards [ball_mem_nhds q₀ (half_pos hδ)] with q hq
    have e1 : φ (δ⁻¹ • (q - q₀)) = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, hn, ← div_eq_inv_mul, div_le_iff₀ hδ]
      have e2 := mem_ball_iff_norm.1 hq
      show _ ≤ 1 / 2 * δ
      linarith)
    simp only [hΨ, e1, one_smul, map_smul]
    rw [smul_assoc, smul_inv_smul₀ hδ.ne']
  · rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left (hB _) hδ.le).trans h2
  · have e1 (q : ℝ × ℝ) : ‖fderiv ℝ (fun q => δ • Ψ (δ⁻¹ • (q - q₀))) q‖ ≤
        ‖(closedBall q₀ δ).indicator (fun _ => B') q‖ := by
      rw [hfd]
      by_cases hq : q ∈ closedBall q₀ δ
      · rw [indicator_of_mem hq]
        exact (hB' _).trans (le_abs_self _)
      · rw [indicator_of_notMem hq, norm_zero, norm_le_zero_iff]
        rw [mem_closedBall_iff_norm, not_le] at hq
        have e2 : Ψ =ᶠ[𝓝 (δ⁻¹ • (q - q₀))] fun _ => 0 := by
          have e3 : 1 < ‖δ⁻¹ • (q - q₀)‖ := by
            rwa [hn, ← div_eq_inv_mul, one_lt_div hδ]
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds e3] with y hy
          exact h0 y (le_of_lt hy)
        rw [e2.fderiv_eq]
        simp
    refine (eLpNorm_mono e1).trans (le_trans (le_of_eq ?_) h3)
    rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet (by norm_num) (by simp),
      Measure.addHaar_closedBall volume q₀ hδ.le, Real.enorm_of_nonneg ((norm_nonneg _).trans
        (hB' 0))]
    simp
  · have e1 : edgeCoord (δ⁻¹ • ((0, t) - q₀)) = ((δ⁻¹ * (t - q₀.2) : ℝ) : ℂ) := by
      simp [edgeCoord_apply, hq₀]
    refine ⟨δ * (φ (δ⁻¹ • ((0, t) - q₀)) * (δ⁻¹ * (t - q₀.2))), ?_⟩
    simp only [hΨ]
    rw [e1, Complex.coe_smul, smul_smul, smul_smul, mul_assoc]

/-- **Small functions with a given derivative** at a point, with support near the point. -/
theorem exists_small_realFunction (p : S) {c : Fin n → ℂ}
    (hc : p ∈ (𝓡∂ 2).boundary S → ∀ k, (c k).im = 0) {V : Set S} (hV : V ∈ 𝓝 p) {ε : ℝ}
    (hε : 0 < ε) : ∃ w : realFunctions S n, (∀ r ∉ V, w.1 r = 0) ∧ w.1 p = 0 ∧
      edgeSlope n p w = c ∧ (∀ᶠ r in 𝓝 p, dbar w.1 r = 0) ∧ (∀ r, ‖w.1 r‖ ≤ ε) ∧
        ∀ ρ, (∀ q ∈ edgeBall p ρ, q ∈ region (edgeChart p).1 ∧
            bump (edgeChart p).1 (param (edgeChart p).1 q) = 1) →
          eLpNorm (fderivWithin ℝ (w.1 ∘ param (edgeChart p).1) halfPlane) 4
            (volume.restrict (edgeBall p ρ)) ≤ ENNReal.ofReal ε := by
  obtain ⟨V', hV', hVV', hVi⟩ : ∃ V' ∈ 𝓝 p, V' ⊆ V ∧
      (p ∉ (𝓡∂ 2).boundary S → V' ⊆ (𝓡∂ 2).interior S) := by
    by_cases hp : p ∈ (𝓡∂ 2).boundary S
    · exact ⟨V, hV, subset_rfl, fun h => (h hp).elim⟩
    · have hp' : p ∈ (𝓡∂ 2).interior S := by
        rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not] at hp
      exact ⟨_, inter_mem hV (((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)).mem_nhds hp'),
        inter_subset_left, fun _ => inter_subset_right⟩
  obtain ⟨ρ₀, hρ₀, h1, h2⟩ := exists_edgeBall_subset p hV'
  obtain ⟨x, hx⟩ : ∃ x, x = edgeChart p := ⟨_, rfl⟩
  have hp := mem_edgeChart p
  have hball (ρ : ℝ) : edgeBall p ρ = halfPlane ∩ ball (coord x.1 p) ρ := by rw [hx, edgeBall]
  have hball' := edgeBall_mem (coord_mem_edgeBall p hρ₀)
  have hslope (w : realFunctions S n) : edgeSlope n p w = gradient x.1 w p (0, 1) := by
    rw [hx]
    rfl
  rw [← hx] at h1 h2 hp hball' ⊢
  obtain ⟨W, hW, hW0, hWc, hWε, hWd, hWr⟩ := exists_small_function (coord x.1 p) c hρ₀ hε
  have hws : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun r => bump x.1 r • W (coord x.1 r) :=
    (bump x.1).contMDiff_smul fun r hr => (contMDiffAt_comp_coord hW.contDiffAt.contDiffWithinAt
      (by rwa [extChartAt_source])).contMDiffWithinAt
  have hV0 : ∀ r ∉ V', bump x.1 r • W (coord x.1 r) = 0 := fun r hr => by
    by_cases hrs : r ∈ (extChartAt (𝓡∂ 2) x.1).source
    · rw [hW0 _ fun h => hr ?_, smul_zero]
      have h3 := (h2 (coord x.1 r) (hball ρ₀ ▸ ⟨coord_mem_halfPlane x.1 r, h⟩)).2
      rwa [param_coord hrs] at h3
    · rw [bump_eq_zero hrs, zero_smul]
  obtain ⟨w, hw⟩ : ∃ w : realFunctions S n, ∀ r, w.1 r = bump x.1 r • W (coord x.1 r) := by
    refine ⟨⟨_, hws, fun r hr k => ?_⟩, fun r => rfl⟩
    by_cases hpb : p ∈ (𝓡∂ 2).boundary S
    · by_cases hrs : r ∈ (extChartAt (𝓡∂ 2) x.1).source
      · have h3 : (coord x.1 r).1 = 0 := (param_mem_boundary_iff (coord_mem hrs)).1
          (by rwa [param_coord hrs])
        have h4 : (coord x.1 p).1 = 0 := (param_mem_boundary_iff (coord_mem hp)).1
          (by rwa [param_coord hp])
        obtain ⟨a, ha⟩ := hWr h4 (coord x.1 r).2
        rw [← h3] at ha
        have h5 : W (coord x.1 r) = a • c := ha
        simp [h5, hc hpb k]
      · simp [bump_eq_zero hrs]
    · have h3 : r ∉ V' := fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hVi hpb h, hr⟩
      exact congrArg (fun z : Fin n → ℂ => (z k).im) (hV0 r h3)
  have h3 : ∀ᶠ q in 𝓝[halfPlane] (coord x.1 p),
      (w.1 ∘ param x.1) q = edgeCoord (q - coord x.1 p) • c := by
    filter_upwards [hball', hWc.filter_mono nhdsWithin_le_nhds] with q hq hq'
    rw [Function.comp_apply, hw, (h2 q hq).1, one_smul, coord_param (piece_subset x.1 (h1 hq)), hq']
  have h4 : ∀ q ∈ halfPlane, (∀ᶠ q in 𝓝[halfPlane] q,
      (w.1 ∘ param x.1) q = edgeCoord (q - coord x.1 p) • c) → ∀ v,
        fderivWithin ℝ (w.1 ∘ param x.1) halfPlane q v = edgeCoord v • c := fun q hq h v => by
    have h5 := ((edgeCoord.hasFDerivAt (x := q - coord x.1 p)).comp q
      ((hasFDerivAt_id q).sub_const (coord x.1 p))).smul_const c
    have h6 := h5.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_halfPlane q hq)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] Fin n → ℂ => L v)
      ((Filter.EventuallyEq.fderivWithin_eq h (h.self_of_nhdsWithin hq)).trans h6)
  refine ⟨w, fun r hr => (hw r).trans (hV0 r fun h => hr (hVV' h)), ?_, ?_, ?_, fun r => ?_,
    fun ρ hρ => ?_⟩
  · have h5 : W (coord x.1 p) = 0 := by simpa using hWc.self_of_nhds
    rw [hw, h5, smul_zero]
  · have h5 := gradient_param (coord_mem hp)
      (h2 _ (hball ρ₀ ▸ ⟨coord_mem_halfPlane x.1 p, mem_ball_self hρ₀⟩)).1 w
    rw [param_coord hp] at h5
    rw [hslope, h5, h4 _ (coord_mem_halfPlane x.1 p) h3]
    simp [edgeCoord_apply]
  · have h5 : Tendsto (coord x.1) (𝓝 p) (𝓝[halfPlane] (coord x.1 p)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuousOn_coord x.1).continuousAt
        (extChartAt_source_mem_nhds' hp), Eventually.of_forall (coord_mem_halfPlane x.1)⟩
    filter_upwards [h5.eventually (eventually_eventually_nhdsWithin.2 h3),
      extChartAt_source_mem_nhds' (I := 𝓡∂ 2) hp] with r hr hrs
    refine eq_of_apply_inward hrs (dbar_turn _ r) (fun v => by simp) ?_
    have h6 := dbar_inward (w := w.1) (coord_mem hrs) (w.2.1.mdifferentiable (by simp) _)
    rw [param_coord hrs, h4 _ (coord_mem_halfPlane _ r) hr, h4 _ (coord_mem_halfPlane _ r) hr] at h6
    rw [h6]
    simp [edgeCoord_apply]
  · rw [hw, norm_smul, Real.norm_of_nonneg (bump x.1).nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bump x.1).le_one).trans (hWε _)
  · have h5 : ∀ q ∈ edgeBall p ρ, (w.1 ∘ param x.1) q = W q := fun q hq => by
      rw [Function.comp_apply, hw, (hρ q hq).2, one_smul, coord_param (hρ q hq).1]
    refine le_trans (le_of_eq ?_) ((eLpNorm_mono_measure _
      (Measure.restrict_le_self (s := edgeBall p ρ))).trans hWd)
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_edgeBall p ρ)] with q hq
    rw [Filter.EventuallyEq.fderivWithin_eq (mem_of_superset (edgeBall_mem hq) h5) (h5 q hq)]
    exact (hW.differentiable (by simp) q).fderivWithin (uniqueDiffOn_halfPlane q hq.1)

end BareCurves

end
