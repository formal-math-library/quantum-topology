/-
Solutions which tend to a flow line uniformly in the time gain orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.IntervalLimits
import Canon.Lemmas.Analysis.SemilinearFlow.LiftLimits
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.Translates
import Canon.Lemmas.Topology.EquicontinuousSubsequence

/-!
# Uniform limits in higher orders

Solutions on the line may tend to a path with limits at both ends, uniformly in the time and up to
rotations whose angles change slowly.  Then they do so in each order which is not higher than the
domain of the operator.

## Main result

* `SemilinearFlow.IsCircleAction.eventually_norm_rotate_sub_le`
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {R : H →L[ℝ] H} {ρ : ι → ℝ} {c : ℝ} {U : Set H} {N : H → H}

/-- **Uniform limits of solutions gain orders.** -/
theorem IsCircleAction.eventually_norm_rotate_sub_le (hJ : IsCircleAction b lam J)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) (hc : 0 < c) (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|))
    (hRJ : ∀ x, R (J x) = J (R x)) (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) {x x' : H}
    {y : ℝ → H} (hy : Continuous y) (hx : Tendsto y atBot (𝓝 x)) (hx' : Tendsto y atTop (𝓝 x'))
    (hyU : ∀ t, R (y t) ∈ U) (hxU : R x ∈ U) (hxU' : R x' ∈ U)
    (hys : IsSolution b lam (fun t => -N (R (y t))) fun t => R (y t)) {w : ℕ → ℝ → H}
    (hw : ∀ᶠ i in atTop, (Continuous fun t => R (w i t)) ∧ (∀ t, R (w i t) ∈ U) ∧
      IsSolution b lam (fun t => -N (R (w i t))) fun t => R (w i t)) {α : ℕ → ℝ → ℝ}
    (hα : ∀ r > 0, ∀ᶠ i in atTop, ∀ s t, |α i s - α i t| ≤ r * |s - t|)
    (h : ∀ r > 0, ∀ᶠ i in atTop, ∀ t, ‖rotate J (α i t) (R (w i t)) - R (y t)‖ ≤ r) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ i in atTop, ∀ t, ‖rotate J (α i t) (w i t) - y t‖ ≤ r := by
  by_contra h0
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 h0).and_eventually hw)
  simp only [not_forall, not_le] at h1
  choose h1 hwc hwU hws using h1
  choose τ hτ using h1
  -- translates of the path converge
  obtain ⟨K, hKU, hK, hyK⟩ := exists_isCompact_subset_of_tendsto (U := R ⁻¹' U) hy hx hx' hyU hxU
    hxU'
  have huc := uniformContinuous_of_tendsto hy hx hx'
  obtain ⟨ψ, hψ, z, hz, hlim⟩ := Equicontinuous.exists_subseq_tendstoLocallyUniformly
    (f := fun k t => y (τ k + t)) (fun t => Metric.equicontinuousAt_iff_right.2 fun ε hε => by
      obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuous_iff.1 huc ε hε
      filter_upwards [ball_mem_nhds t hδ] with s hs k
      exact h2 (by simpa [dist_comm] using hs)) fun t => ⟨K, hK, fun k => hyK _⟩
  have hlim' (t : ℝ) : Tendsto (fun p : ℕ × ℝ => y (τ (ψ p.1) + p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (z t)) :=
    (tendsto_iff_of_dist (tendsto_uniformity_iff_dist_tendsto_zero.1
      (tendstoLocallyUniformly_iff_forall_tendsto.1 hlim t))).1 ((hz.tendsto t).comp tendsto_snd)
  have hzU (t : ℝ) : R (z t) ∈ U := hKU (hK.isClosed.mem_of_tendsto (hlim' t)
    (.of_forall fun p => hyK _))
  have hNz (t : ℝ) : ContinuousAt N (R (z t)) := hN.continuousOn.continuousAt (hU.mem_nhds (hzU t))
  have hRz : Continuous fun t => R (z t) := by fun_prop
  have hNzc : Continuous fun t => N (R (z t)) :=
    continuous_iff_continuousAt.2 fun t => (hNz t).comp (f := fun t => R (z t)) hRz.continuousAt
  have hRlim (t : ℝ) := (R.continuous.tendsto (z t)).comp (hlim' t)
  have hzs : IsSolution b lam (fun t => -N (R (z t))) fun t => R (z t) := fun k t =>
    hasDerivAt_of_tendsto (l := atTop) (f := fun k t => -N (R (y (τ (ψ k) + t))))
      (v := fun k t => R (y (τ (ψ k) + t)))
      (fun k i t => (hys i (τ (ψ k) + t)).comp_const_add (τ (ψ k)) t) isOpen_univ
      hNzc.neg.continuousOn hRz.continuousOn (fun t _ => hRlim t)
      (fun t _ => tendsto_const_nhds.inner (((hNz t).tendsto.comp (hRlim t)).neg)) (mem_univ t)
  -- the rotated translates of the solutions have the same limit
  let β (k : ℕ) : ℝ := α (φ (ψ k)) (τ (ψ k))
  let W (k : ℕ) (t : ℝ) : H := rotate J (β k) (w (φ (ψ k)) (τ (ψ k) + t))
  have hRW (k : ℕ) (t : ℝ) : R (W k t) = rotate J (β k) (R (w (φ (ψ k)) (τ (ψ k) + t))) := by
    simp only [W, rotate_apply, map_add, map_smul, hRJ]
  have hχ : Tendsto (fun k => φ (ψ k)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hrot : Continuous fun p : ℝ × H => rotate J p.1 p.2 := by
    simp only [rotate_apply]
    fun_prop
  have hVlim (t : ℝ) : Tendsto (fun p : ℕ × ℝ => R (W p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (R (z t))) := by
    have h2 : Tendsto (fun p : ℕ × ℝ => α (φ (ψ p.1)) (τ (ψ p.1)) -
        α (φ (ψ p.1)) (τ (ψ p.1) + p.2)) (atTop ×ˢ 𝓝 t) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [(hχ.eventually (hα (ε / (2 * (|t| + 1))) (by positivity))).prod_mk
        (ball_mem_nhds t one_pos)] with p ⟨h2, h3⟩
      rw [dist_zero_right, Real.norm_eq_abs]
      refine (h2 _ _).trans_lt ?_
      have h4 : |τ (ψ p.1) - (τ (ψ p.1) + p.2)| ≤ |t| + 1 := by
        rw [sub_add_cancel_left, abs_neg]
        rw [Real.dist_eq] at h3
        linarith [abs_sub_abs_le_abs_sub p.2 t]
      have h5 : ε / (2 * (|t| + 1)) * (|t| + 1) = ε / 2 := by field_simp
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ε / (2 * (|t| + 1)))
      linarith
    have h3 : Tendsto (fun p : ℕ × ℝ => rotate J (α (φ (ψ p.1)) (τ (ψ p.1) + p.2))
        (R (w (φ (ψ p.1)) (τ (ψ p.1) + p.2)))) (atTop ×ˢ 𝓝 t) (𝓝 (R (z t))) := by
      refine (tendsto_iff_of_dist (Metric.tendsto_nhds.2 fun ε hε => ?_)).1 (hRlim t)
      filter_upwards [(hχ.eventually (h (ε / 2) (half_pos hε))).prod_inl (𝓝 t)] with p hp
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
      exact (hp _).trans_lt (half_lt_self hε)
    have h4 := (hrot.tendsto (0, R (z t))).comp (h2.prodMk_nhds h3)
    simpa [Function.comp_def, hJ.rotate_rotate, hRW, β] using h4
  have hV : TendstoLocallyUniformly (fun k t => R (W k t)) (fun t => R (z t)) atTop :=
    tendstoLocallyUniformly_iff_forall_tendsto.2 fun t => by
      refine tendsto_uniformity_iff_dist_tendsto_zero.2 ?_
      simpa using ((hRz.tendsto t).comp tendsto_snd).dist (hVlim t)
  have hW (k : ℕ) : (Continuous fun t => R (W k t)) ∧ (∀ t, R (W k t) ∈ U) ∧
      IsSolution b lam (fun t => -N (R (W k t))) fun t => R (W k t) := by
    simp only [hRW]
    have h2 (t : ℝ) := hNJ (β k) _ (hwU (ψ k) (τ (ψ k) + t))
    refine ⟨(rotate J (β k)).continuous.comp ((hwc (ψ k)).comp (continuous_const_add _)),
      fun t => (h2 t).1, ?_⟩
    have h3 := hJ.isSolution_rotate hfin (f := fun t => -N (R (w (φ (ψ k)) (τ (ψ k) + t))))
      (v := fun t => R (w (φ (ψ k)) (τ (ψ k) + t)))
      (fun i t => (hws (ψ k) i (τ (ψ k) + t)).comp_const_add (τ (ψ k)) t)
      (θ := fun _ => β k) (θ' := fun _ => 0) fun t => hasDerivAt_const t _
    simpa only [(h2 _).2, map_neg, zero_smul, add_zero] using h3
  have hlift := tendstoLocallyUniformly_lift hR hc hρ (N := fun _ => N) (fun k => (hW k).1)
    (fun k => hN.continuousOn.comp_continuous (hW k).1 (hW k).2.1) (fun k => (hW k).2.2) hRz hNzc
    hzs (fun t => by
      obtain ⟨L, S, hS, hL⟩ := ((hN.contDiffAt (hU.mem_nhds (hzU t))).of_le
        (by simp)).exists_lipschitzOnWith
      obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 hS
      exact ⟨L, r, hr, .of_forall fun _ x hx y hy => hL.norm_sub_le (h2 hx) (h2 hy)⟩)
    (fun t => tendsto_const_nhds) hV (w := W) (w₀ := z) (fun _ _ => rfl) fun _ => rfl
  have h2 := ((tendstoLocallyUniformlyOn_univ.2 hlift).tendsto_at (mem_univ 0)).sub
    ((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ 0))
  rw [sub_self] at h2
  obtain ⟨k, hk⟩ := (h2.norm.eventually_lt_const (by simpa using hr)).exists
  refine (hτ (ψ k)).not_gt ?_
  simpa [W, β] using hk

end SemilinearFlow
