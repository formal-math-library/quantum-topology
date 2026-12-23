/-
Reeb trajectories in coordinates near a closed orbit.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.EmbeddedContact.Flat.ReebVector
import Canon.Lemmas.Manifold3.ReebField

/-!
# Reeb trajectories near a closed orbit

Take coordinates near a closed Reeb orbit in which the contact form is
`(1 - H) dt + (x dy - y dx) / 2`.  Up to a change of time, the Reeb trajectories are there the
graphs of the solutions of `z' = i ∇H(t, z)`.  A trajectory that comes close to the orbit stays in
the coordinates for a long time.

## Main results

* `EmbeddedContact.Flat.exists_solution_norm_le`: solutions for a long time.
* `EmbeddedContact.Flat.exists_timeChange`: changes of time of given speed.
* `EmbeddedContact.Flat.IsContactTube.exists_solution`: the trajectories in the coordinates.
-/

open Complex Filter Topology Set Manifold3
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-- A field in the plane that grows at most linearly near zero has solutions for a long time if they
start close to zero. -/
theorem exists_solution_norm_le {v : ℝ × ℂ → ℂ} (hv : ContDiff ℝ 1 v) {K r b : ℝ}
    (hK : ∀ p, ‖p.2‖ ≤ r → ‖v p‖ ≤ K * ‖p.2‖) (hK0 : 0 ≤ K) (hb : 0 < b) (s : ℝ) {z₀ : ℂ}
    (h0 : ‖z₀‖ * Real.exp (K * b) < r) :
    ∃ z : ℝ → ℂ, Continuous z ∧ z s = z₀ ∧ ∀ t, |t - s| ≤ b →
      ‖z t‖ ≤ ‖z₀‖ * Real.exp (K * b) ∧ HasDerivAt z (v (t, z t)) t := by
  have hr : 0 < r := (by positivity : (0 : ℝ) ≤ ‖z₀‖ * Real.exp (K * b)).trans_lt h0
  let f : ContDiffBump s := ⟨b, b + 1, hb, lt_add_one b⟩
  let g : ContDiffBump (0 : ℂ) :=
    ⟨(‖z₀‖ * Real.exp (K * b) + r) / 2, r, by positivity, by linarith⟩
  let w : ℝ × ℂ → ℂ := fun p => (f p.1 * g p.2) • v p
  have hw : ContDiff ℝ 1 w :=
    ((f.contDiff.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)).smul hv
  have hsupp : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall s (b + 1)).prod (isCompact_closedBall (0 : ℂ) r)) fun p hp => ?_
    have h1 : f p.1 * g p.2 ≠ 0 := fun h => hp (by simp only [w, h, zero_smul])
    have h2 : p.1 ∈ Function.support f := left_ne_zero_of_mul h1
    have h3 : p.2 ∈ Function.support g := right_ne_zero_of_mul h1
    rw [f.support_eq] at h2
    rw [g.support_eq] at h3
    exact ⟨Metric.ball_subset_closedBall h2, Metric.ball_subset_closedBall h3⟩
  obtain ⟨L, hL⟩ := hw.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hw.continuous
  have hwK (p : ℝ × ℂ) : ‖w p‖ ≤ K * ‖p.2‖ := by
    by_cases hp : ‖p.2‖ ≤ r
    · refine (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hK p hp))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg f.nonneg g.nonneg)]
      exact mul_le_one₀ f.le_one g.nonneg g.le_one
    · have : g p.2 = 0 := g.zero_of_le_dist (by simpa using (not_le.1 hp).le)
      simp only [w, this, mul_zero, zero_smul, norm_zero]
      positivity
  have hlip (t : ℝ) : LipschitzWith (L * 1) fun x => w (t, x) :=
    hL.comp (LipschitzWith.prodMk_left t)
  have hcont (x : ℂ) : Continuous fun t => w (t, x) :=
    hw.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨z, hz0, hz⟩ := LipschitzFlow.exists_isSol (C := C.toNNReal) hlip hcont
    (fun t x => (hC (t, x)).trans (Real.le_coe_toNNReal C)) s z₀
  refine ⟨z, hz.continuous, hz0, fun t ht => ?_⟩
  have h1 : ‖z t‖ ≤ ‖z₀‖ * Real.exp (K * b) := by
    have := BoundedLinearEquation.norm_le (f := fun u => z (u + s))
      (fun u => (hz (u + s)).comp_add_const u s) (fun u => hwK _) (t - s)
    simp only [sub_add_cancel, zero_add, hz0] at this
    exact this.trans (by gcongr)
  refine ⟨h1, (hz t).congr_deriv ?_⟩
  have h2 : f t = 1 := f.one_of_mem_closedBall (by simpa [Real.dist_eq] using ht)
  have h3 : g (z t) = 1 := g.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff]
    change _ ≤ (‖z₀‖ * Real.exp (K * b) + r) / 2
    linarith
  simp [w, h2, h3]

/-- A continuous speed that is bounded below by a positive number gives a change of time. -/
theorem exists_timeChange {c : ℝ → ℝ} (hc : Continuous c) {m : ℝ} (hm : 0 < m) (h : ∀ t, m ≤ c t)
    (s u : ℝ) : ∃ σ : ℝ ≃o ℝ, σ s = u ∧ (∀ t, HasDerivAt σ (c t) t) ∧
      ∀ t, HasDerivAt σ.symm (c (σ.symm t))⁻¹ t := by
  let F : ℝ → ℝ := fun t => u + ∫ x in s..t, c x
  have hF (t : ℝ) : HasDerivAt F (c t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add u
  have hmono : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(hF t).deriv]
    exact hm.trans_le (h t)
  have hG : Monotone fun t => F t - m * t := by
    have hd (t : ℝ) : HasDerivAt (fun t => F t - m * t) (c t - m) t :=
      ((hF t).sub ((hasDerivAt_id t).const_mul m)).congr_deriv (by simp)
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    exact sub_nonneg.2 (h t)
  have htop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right _ (F 0) (tendsto_id.const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hG ht
    simp only [mul_zero, id] at this ⊢
    linarith
  have hbot : Tendsto F atBot atBot := by
    refine tendsto_atBot_mono' _ ?_
      (tendsto_atBot_add_const_right _ (F 0) (tendsto_id.const_mul_atBot hm))
    filter_upwards [eventually_le_atBot 0] with t ht
    have := hG ht
    simp only [mul_zero, id] at this ⊢
    linarith
  let σ := hmono.orderIsoOfSurjective F
    ((continuous_iff_continuousAt.2 fun t => (hF t).continuousAt).surjective htop hbot)
  exact ⟨σ, by simp [σ, F], hF, fun t => HasDerivAt.of_local_left_inverse
    σ.symm.continuous.continuousAt (hF _) (hm.trans_le (h _)).ne'
    (Eventually.of_forall σ.apply_symm_apply)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- The gradient in the second variable of a smooth function is smooth. -/
theorem contDiff_gradient (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => gradient (fun w => H (p.1, w)) p.2 := by
  have h1 : (fun p : ℝ × ℂ => gradient (fun w => H (p.1, w)) p.2) =
      fun p => (fderiv ℝ H p (0, 1) : ℂ) + (fderiv ℝ H p (0, I) : ℂ) * I := by
    funext p
    have h (g : ℂ) : g = (⟪g, 1⟫ : ℂ) + (⟪g, I⟫ : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.inner]
    rw [← inner_gradient hH, ← inner_gradient hH]
    exact h _
  have h2 (v : ℝ × ℂ) : ContDiff ℝ ∞ fun p => (fderiv ℝ H p v : ℂ) :=
    ofRealCLM.contDiff.comp ((hH.fderiv_right (by simp)).clm_apply contDiff_const)
  rw [h1]
  exact (h2 _).add ((h2 _).mul contDiff_const)

/-- **Reeb trajectories near a closed orbit.**  A Reeb trajectory that comes close to the axis of a
contact tube stays in the tube for a long time and solves there the equation `z' = i ∇H(t, z)`,
after a change of time. -/
theorem IsContactTube.exists_solution [T2Space M] (hα : IsContactForm o α)
    (h : IsContactTube α T ρ Ψ H) {K r b : ℝ} (hr : r ≤ ρ) (hK0 : 0 ≤ K) (hb : 0 < b)
    (hK : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → ‖gradient (fun w => H (p.1, w)) p.2‖ ≤ K * ‖p.2‖)
    (hc : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r →
      1 / 2 ≤ 1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2)
    {γ : ℝ → M} (hγ : IsReebTrajectory α γ) {t₀ : ℝ} {p : ℝ × ℂ} (h0 : γ t₀ = Ψ p)
    (hp : ‖p.2‖ * Real.exp (K * b) < r) :
    ∃ (z : ℝ → ℂ) (σ : ℝ ≃o ℝ), (∀ s t, s ≤ t → (t - s) / 2 ≤ σ t - σ s) ∧
      ∀ t, |t - p.1| < b → ‖z t‖ ≤ ‖p.2‖ * Real.exp (K * b) ∧
        HasDerivAt z (I * gradient (fun w => H (t, w)) (z t)) t ∧ γ (σ t) = Ψ (t, z t) := by
  obtain ⟨z, hzc, hz0, hz⟩ := exists_solution_norm_le
    (v := fun p => I * gradient (fun w => H (p.1, w)) p.2)
    ((contDiff_const.mul (contDiff_gradient h.contDiff)).of_le (by simp)) (K := K) (r := r)
    (fun p hp => by simpa using hK p hp) hK0 hb p.1 hp
  let c : ℝ → ℝ := fun t => max (1 / 2)
    (1 - H (t, z t) + ⟪z t, gradient (fun w => H (t, w)) (z t)⟫ / 2)
  have hzt : Continuous fun t => (t, z t) := continuous_id.prodMk hzc
  have hcc : Continuous c := continuous_const.max
    ((continuous_const.sub (h.contDiff.continuous.comp hzt)).add
      ((hzc.inner ((contDiff_gradient h.contDiff).continuous.comp hzt)).div_const 2))
  obtain ⟨σ, hσ0, hσ, hσs⟩ := exists_timeChange hcc one_half_pos (fun t => le_max_left _ _) p.1 t₀
  have hzr (t : ℝ) (ht : |t - p.1| < b) : ‖z t‖ < r := (hz t ht.le).1.trans_lt hp
  have hcurve : IsMIntegralCurveOn (fun u => Ψ (σ.symm u, z (σ.symm u))) (Reeb.field hα)
      (Ioo (σ (p.1 - b)) (σ (p.1 + b))) := fun u hu => by
    have ht : |σ.symm u - p.1| < b := by
      have h1 := σ.lt_symm_apply.2 hu.1
      have h2 := σ.symm_apply_lt.2 hu.2
      rw [abs_lt]
      constructor <;> linarith
    set t := σ.symm u
    have hop : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
    have hzρ : ‖(t, z t).2‖ < ρ := (hzr t ht).trans_le hr
    have h1 : HasDerivAt (fun u => (σ.symm u, z (σ.symm u)))
        ((c t)⁻¹ • ((1 : ℝ), I * gradient (fun w => H (t, w)) (z t))) u := by
      refine ((hσs u).prodMk ((hz t ht.le).2.scomp u (hσs u))).congr_deriv ?_
      simp [t]
    have h2 := ((h.contMDiffOn.contMDiffAt (hop.mem_nhds hzρ)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    refine (h2.comp u h1.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    have h4 : c t = 1 - H (t, z t) + ⟪z t, gradient (fun w => H (t, w)) (z t)⟫ / 2 :=
      max_eq_right (hc (t, z t) (hzr t ht).le)
    have h5 := Reeb.eq_field hα (h.isReebVector (p := (t, z t)) hzρ h4
      (one_half_pos.trans_le (le_max_left _ _)).ne')
    refine Eq.trans ?_ (h5.trans (one_smul ℝ _).symm)
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, z t)) (one_smul ℝ _)
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := t₀)
    (by rw [← hσ0]; constructor <;> simp [hb]) ((Reeb.contMDiff_reebField hα).of_le (by simp))
    ((Reeb.isMIntegralCurve_field hα hγ).isMIntegralCurveOn _) hcurve
    (by rw [h0, ← hσ0, σ.symm_apply_apply, hz0])
  refine ⟨z, σ, fun s t hst => ?_, fun t ht => ⟨(hz t ht.le).1, (hz t ht.le).2, ?_⟩⟩
  · have := Convex.mul_sub_le_image_sub_of_le_deriv (f := σ) (D := univ) (C := 1 / 2) convex_univ
      σ.continuous.continuousOn (fun t _ => (hσ t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hσ t).deriv]; exact le_max_left _ _) s (mem_univ _) t (mem_univ _) hst
    linarith
  · rw [abs_lt] at ht
    have := hEq (x := σ t) ⟨σ.lt_iff_lt.2 (by linarith), σ.lt_iff_lt.2 (by linarith)⟩
    simpa using this

end EmbeddedContact.Flat
