/-
The values of weak curves depend continuously on the point.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.DirichletGrowth
import Canon.Lemmas.EmbeddedContact.ManyValued.EnergyDecay
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Weak curves are continuous

The energy of a weak curve decays in small discs, so smooth functions of its values are continuous
by Morrey's criterion, up to a null set. Changed on this set, the values depend continuously on the
point, without order.

## Main results

* `EmbeddedContact.IsWeakCurve.exists_continuousOn`: continuity of weak curves.
-/

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- A countable family of smooth functions that is dense for uniform convergence on the unit
disc. -/
theorem exists_contDiff_seq : ∃ F : ℕ × ℕ → ℂ → ℝ, (∀ k, ContDiff ℝ ∞ (F k)) ∧
    ∀ f : ℂ → ℝ, Continuous f → ∀ ε : ℝ, 0 < ε → ∃ k, ∀ z, ‖z‖ ≤ 1 → |F k z - f z| < ε := by
  have h1 (k : ℕ × ℕ) := (TopologicalSpace.denseSeq C(ℂ, ℝ) k.1).continuous.exists_contDiff_approx
    ⊤ (ε := fun _ => 1 / ((k.2 : ℝ) + 1)) continuous_const fun _ => by positivity
  choose F hF hFd _ using h1
  refine ⟨F, hF, fun f hf ε hε => ?_⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    (TopologicalSpace.denseRange_denseSeq C(ℂ, ℝ) ⟨f, hf⟩)
  have h1 := Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim _
      (isCompact_closedBall (0 : ℂ) 1)) (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨k, hk⟩ := hu n
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine ⟨(k, m), fun z hz => ?_⟩
  have h2 := hn z (mem_closedBall_zero_iff.2 hz)
  have h3 := hFd (k, m) z
  rw [← hk, dist_comm] at h2
  rw [← Real.dist_eq]
  calc dist (F (k, m) z) (f z) ≤ dist (F (k, m) z) (TopologicalSpace.denseSeq C(ℂ, ℝ) k z) +
        dist (TopologicalSpace.denseSeq C(ℂ, ℝ) k z) (f z) := dist_triangle _ _ _
    _ < ε := by
        have h4 : dist (TopologicalSpace.denseSeq C(ℂ, ℝ) k z) (f z) < ε / 2 := h2
        linarith

/-- Functions of the values are weakly differentiable, in the form of an inequality. -/
theorem IsWeakCurve.abs_integral_div_mul_le (h : IsWeakCurve J R y y') {F : ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) {M : ℝ} (hM : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ F z‖ ≤ M) {V : ℂ → ℂ}
    (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V) (h2 : tsupport V ⊆ ball 0 2) :
    |∫ x in ball 0 2, ((fderiv ℝ V x 1).re + (fderiv ℝ V x I).im) * ∑ i, F (y x i)| ≤
      ∫ x in ball 0 2, ‖V x‖ * (M * ∑ i, ‖y' x i‖) := by
  have hF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hbdd {f χ : ℂ → ℝ} (hf : IntegrableOn f (ball 0 2)) (hχ : Continuous χ) :
      IntegrableOn (fun x => χ x * f x) (ball 0 2) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hχ.continuousOn
    refine hf.bdd_mul hχ.aestronglyMeasurable (c := C) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  have hVd (x v : ℂ) (L : ℂ →L[ℝ] ℝ) :
      fderiv ℝ (fun x => (L (V x) : ℂ)) x v = (L (fderiv ℝ V x v) : ℂ) := by
    have h3 : HasFDerivAt (fun x => (L (V x) : ℂ)) (ofRealCLM.comp (L.comp (fderiv ℝ V x))) x :=
      ofRealCLM.hasFDerivAt.comp x (L.hasFDerivAt.comp x
        (hV.differentiable (by simp)).differentiableAt.hasFDerivAt)
    rw [h3.fderiv]
    rfl
  have h3 (L : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ (fun x => (L (V x) : ℂ)) ∧
      HasCompactSupport (fun x => (L (V x) : ℂ)) ∧ tsupport (fun x => (L (V x) : ℂ)) ⊆ ball 0 2 :=
    ⟨ofRealCLM.contDiff.comp (L.contDiff.comp hV), hc.comp_left (g := fun z => (L z : ℂ)) (by simp),
      (tsupport_comp_subset (g := fun z => (L z : ℂ)) (by simp) V).trans h2⟩
  have h4 := h.integral_div_mul_add (h3 reCLM).1 (h3 reCLM).2.1 (h3 reCLM).2.2 (h3 imCLM).1
    (h3 imCLM).2.1 (h3 imCLM).2.2 hF
  simp only [hVd] at h4
  simp only [reCLM_apply, imCLM_apply, ← ofReal_add, ← ofReal_mul] at h4
  rw [integral_complex_ofReal, ofReal_eq_zero] at h4
  have h5 : Continuous fun x => (fderiv ℝ V x 1).re + (fderiv ℝ V x I).im := by
    have h6 := hV.continuous_fderiv (by simp)
    fun_prop
  have h6 := hbdd (h.integrableOn_sum_apply hF' 1) (χ := fun x => (V x).re)
    (continuous_re.comp hV.continuous)
  have h7 := hbdd (h.integrableOn_sum_apply hF' I) (χ := fun x => (V x).im)
    (continuous_im.comp hV.continuous)
  have h8 : IntegrableOn (fun x => (V x).re * ∑ i, fderiv ℝ F (y x i) (y' x i 1) +
      (V x).im * ∑ i, fderiv ℝ F (y x i) (y' x i I)) (ball 0 2) := h6.add h7
  rw [integral_add (hbdd (h.integrableOn_sum_comp hF.continuous) h5) h8] at h4
  rw [eq_neg_of_add_eq_zero_left h4, abs_neg, ← Real.norm_eq_abs]
  have h9 : IntegrableOn (fun x => ∑ i, ‖y' x i‖) (ball 0 2) :=
    h.integrableOn_sum (g := fun _ A => ‖A‖) (C := 1) (by fun_prop) fun z A _ => by
      rw [abs_norm, one_mul]
      nlinarith [sq_nonneg (‖A‖ - 1), norm_nonneg A]
  refine norm_integral_le_of_norm_le (hbdd (h9.const_mul M) hV.continuous.norm)
    (.of_forall fun x => ?_)
  have h10 : (V x).re * ∑ i, fderiv ℝ F (y x i) (y' x i 1) +
      (V x).im * ∑ i, fderiv ℝ F (y x i) (y' x i I) =
        ∑ i, fderiv ℝ F (y x i) (y' x i (V x)) := by
    have e1 : V x = (V x).re • (1 : ℂ) + (V x).im • I := by
      apply Complex.ext <;> simp
    conv_rhs => rw [e1]
    simp only [map_add, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
  rw [h10, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  calc ‖fderiv ℝ F (y x i) (y' x i (V x))‖ ≤ ‖fderiv ℝ F (y x i)‖ * (‖y' x i‖ * ‖V x‖) :=
        ((fderiv ℝ F (y x i)).le_opNorm _).trans (by gcongr; exact (y' x i).le_opNorm _)
    _ ≤ M * (‖y' x i‖ * ‖V x‖) := by
        gcongr
        exact hM _ (h.norm_le_one x i)
    _ = _ := by ring

/-- A smooth function of the values is continuous, up to a null set. -/
theorem IsWeakCurve.exists_continuousOn_sum (h : IsWeakCurve J R y y') (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) {F : ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) : ∃ S : ℂ → ℝ, ContinuousOn S (ball 0 2) ∧
      ∀ᵐ x, x ∈ ball 0 2 → S x = ∑ i, F (y x i) := by
  have hF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF'.continuousOn
  have hM' (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖fderiv ℝ F z‖ ≤ M := hM z (mem_closedBall_zero_iff.2 hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by simp))
  have h1 : IntegrableOn (fun x => ∑ i, ‖y' x i‖) (ball 0 2) :=
    h.integrableOn_sum (g := fun _ A => ‖A‖) (C := 1) (by fun_prop) fun z A _ => by
      rw [abs_norm, one_mul]
      nlinarith [sq_nonneg (‖A‖ - 1), norm_nonneg A]
  refine exists_continuousOn_ae_eq isOpen_ball (h.integrableOn_sum_comp hF.continuous)
    (h1.const_mul M) (fun V hV hc h2 => h.abs_integral_div_mul_le hF hM' hV hc h2) fun x₀ hx₀ => ?_
  rw [mem_ball_zero_iff] at hx₀
  obtain ⟨C, δ, hC0, hδ, hC⟩ := h.exists_integral_le_of_closedBall_subset hR hK hv
    (show 0 < (2 - ‖x₀‖) / 2 by linarith)
  refine ⟨(2 - ‖x₀‖) / 2, M * ((π + N * C) / 2), δ / 2, by linarith, by positivity, fun x hx => ?_,
    fun x hx s hs hsr => ?_⟩
  · rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖x - x₀ + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < 2 := by linarith
  · have h2 : closedBall x ((2 - ‖x₀‖) / 2) ⊆ ball 0 2 := fun w hw => by
      rw [mem_closedBall] at hw
      rw [mem_ball] at hx ⊢
      have h3 := dist_triangle4 w x x₀ 0
      rw [dist_zero_right x₀] at h3
      linarith
    have h3 : ball x s ⊆ ball 0 2 :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hsr.le)).trans h2
    set t : ℝ := s ^ (δ / 2) with ht
    have ht0 : 0 < t := by positivity
    have ht2 : s ^ δ = t * t := by rw [ht, ← Real.rpow_add hs, add_halves]
    have h4 := hC x s h2 hs hsr
    rw [ht2] at h4
    have h5 : volume.real (ball x s) = π * s ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le]
      simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    have h6 : ∀ w, |M * ∑ i, ‖y' w i‖| ≤ M * ((t / s + s / t * (N * ∑ i, ‖y' w i‖ ^ 2)) / 2) := by
      intro w
      have e1 : (∑ i, ‖y' w i‖) ^ 2 ≤ N * ∑ i, ‖y' w i‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖y' w i‖)
      rw [abs_of_nonneg (by positivity)]
      gcongr
      have e3 : ∑ i, ‖y' w i‖ ≤ (t / s + s / t * (∑ i, ‖y' w i‖) ^ 2) / 2 := by
        have e2 : 0 ≤ s / t * (∑ i, ‖y' w i‖ - t / s) ^ 2 / 2 := by positivity
        have e4 : s / t * (∑ i, ‖y' w i‖ - t / s) ^ 2 / 2 =
            (t / s + s / t * (∑ i, ‖y' w i‖) ^ 2) / 2 - ∑ i, ‖y' w i‖ := by
          field_simp
          ring
        linarith
      refine e3.trans ?_
      gcongr
    have e4 : IntegrableOn (fun _ => t / s) (ball x s) := integrableOn_const measure_ball_lt_top.ne
    have e5 : IntegrableOn (fun w => s / t * (N * ∑ i, ‖y' w i‖ ^ 2)) (ball x s) :=
      ((h.integrableOn.mono_set h3).const_mul _).const_mul _
    have h7 : IntegrableOn (fun w => M * ((t / s + s / t * (N * ∑ i, ‖y' w i‖ ^ 2)) / 2))
        (ball x s) := ((e4.add e5).div_const _).const_mul _
    calc ∫ w in ball x s, |M * ∑ i, ‖y' w i‖| ≤
          ∫ w in ball x s, M * ((t / s + s / t * (N * ∑ i, ‖y' w i‖ ^ 2)) / 2) :=
          integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _) h7 (.of_forall h6)
      _ = M * ((t / s * (π * s ^ 2) + s / t * (N * ∫ w in ball x s, ∑ i, ‖y' w i‖ ^ 2)) / 2) := by
          rw [integral_const_mul, integral_div, integral_add e4 e5, integral_const_mul,
            integral_const_mul, setIntegral_const, h5, smul_eq_mul]
          ring
      _ ≤ M * ((t / s * (π * s ^ 2) + s / t * (N * (C * (t * t)))) / 2) := by gcongr
      _ = M * ((π + N * C) / 2) * (s * t) := by
          field_simp

/-- The values may be changed on a null set. -/
theorem IsWeakCurve.congr (h : IsWeakCurve J R y y') {y₁ : ℂ → Fin N → ℂ}
    (hy : ∀ᵐ x, x ∈ ball 0 2 → y₁ x = y x) (h1 : ∀ x i, ‖y₁ x i‖ ≤ 1) : IsWeakCurve J R y₁ y' where
  measurable f hf := (h.measurable f hf).congr (by
    filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem measurableSet_ball] with x hx hx2
    rw [hx hx2])
  norm_le_one := h1
  integrableOn := h.integrableOn
  integral_eq_zero f hf hc h2 v := by
    refine (setIntegral_congr_ae measurableSet_ball ?_).trans (h.integral_eq_zero f hf hc h2 v)
    filter_upwards [hy] with x hx hx2
    rw [hx hx2]
  apply_eq := by
    filter_upwards [hy, h.apply_eq] with x hx h3 hx2
    rw [hx hx2]
    exact h3 hx2
  integral_le Θ hΘ ζ hζ hc h2 h0 hp := by
    refine le_of_eq_of_le ?_ ((h.integral_le Θ hΘ ζ hζ hc h2 h0 hp).trans_eq ?_)
    · refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hy] with x hx hx2
      rw [hx hx2]
    · refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hy] with x hx hx2
      rw [hx hx2]

/-- **Continuity** of weak curves. -/
theorem IsWeakCurve.exists_continuousOn (h : IsWeakCurve J R y y') (hR : 1 < R)
    (hK : IsNearlyStandard J K (ball 0 2 ×ˢ ball 0 R))
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ z, J p (0, z) = (0, I * z)) :
    ∃ (y₁ : ℂ → Fin N → ℂ) (y₁' : ℂ → Fin N → ℂ →L[ℝ] ℂ), IsWeakCurve J R y₁ y₁' ∧
      (∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y₁ x i)) (ball 0 2)) ∧
      ∀ᵐ x, x ∈ ball 0 2 → ∃ σ : Equiv.Perm (Fin N), ∀ i, y₁ x i = y x (σ i) ∧
        y₁' x i = y' x (σ i) := by
  obtain ⟨F, hF, hFd⟩ := exists_contDiff_seq
  choose S hS hSF using fun k => h.exists_continuousOn_sum hR hK hv (hF k)
  have h1 : ∀ᵐ x, ∀ k, x ∈ ball 0 2 → S k x = ∑ i, F k (y x i) := ae_all_iff.2 hSF
  set G : Set ℂ := {x | ∀ k, x ∈ ball 0 2 → S k x = ∑ i, F k (y x i)} with hG
  have h2 : Dense G := Measure.dense_of_ae h1
  have h3 (x : ℂ) : ∃ c : Fin N → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧ (x ∈ G → c = y x) ∧
      (x ∈ ball 0 2 → ∀ k, ∑ i, F k (c i) = S k x) := by
    by_cases hxG : x ∈ G
    · exact ⟨y x, h.norm_le_one x, fun _ => rfl, fun hx k => (hxG k hx).symm⟩
    by_cases hx : x ∈ ball 0 2
    · obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1
        (h2.open_subset_closure_inter isOpen_ball hx)
      obtain ⟨c, hc, φ, hφ, hφc⟩ := (isCompact_univ_pi fun _ : Fin N =>
        isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n => y (u n)) fun n i _ => by
          rw [mem_closedBall_zero_iff]
          exact h.norm_le_one _ i
      refine ⟨c, fun i => mem_closedBall_zero_iff.1 (hc i trivial), fun h => absurd h hxG,
        fun _ k => ?_⟩
      have h4 : Tendsto (fun n => ∑ i, F k (y (u (φ n)) i)) atTop (𝓝 (∑ i, F k (c i))) :=
        tendsto_finsetSum _ fun i _ => ((hF k).continuous.tendsto _).comp (tendsto_pi_nhds.1 hφc i)
      have h5 : Tendsto (fun n => S k (u (φ n))) atTop (𝓝 (S k x)) :=
        ((hS k).continuousAt (isOpen_ball.mem_nhds hx)).tendsto.comp (hux.comp hφ.tendsto_atTop)
      exact tendsto_nhds_unique h4 (h5.congr fun n => (hu (φ n)).2 k (hu (φ n)).1)
    · exact ⟨y x, h.norm_le_one x, fun _ => rfl, fun h => absurd h hx⟩
  choose y₁ hy1 hyG hyS using h3
  have h4 (f : ℂ → ℝ) (hf : Continuous f) : ContinuousOn (fun x => ∑ i, f (y₁ x i)) (ball 0 2) := by
    refine continuousOn_of_uniform_approx_of_continuousOn fun U hU => ?_
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨k, hk⟩ := hFd f hf (ε / (N + 1)) (by positivity)
    refine ⟨S k, hS k, fun x hx => hεU ?_⟩
    rw [← hyS x hx k, dist_comm, Real.dist_eq, ← Finset.sum_sub_distrib]
    calc |∑ i, (F k (y₁ x i) - f (y₁ x i))| ≤ ∑ i, |F k (y₁ x i) - f (y₁ x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ε / (N + 1) := Finset.sum_le_sum fun i _ => (hk _ (hy1 x i)).le
      _ < ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  refine ⟨y₁, y', h.congr (by filter_upwards [h1] with x hx _ using hyG x hx) hy1, fun f hf => ?_,
    ?_⟩
  · have h5 (x : ℂ) : ∑ i, f (y₁ x i) =
        ((∑ i, (f (y₁ x i)).re : ℝ) : ℂ) + (∑ i, (f (y₁ x i)).im : ℝ) * I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      simp only [re_add_im]
    simp only [h5]
    exact (continuous_ofReal.comp_continuousOn (h4 _ (continuous_re.comp hf))).add
      ((continuous_ofReal.comp_continuousOn (h4 _ (continuous_im.comp hf))).mul continuousOn_const)
  · filter_upwards [h1] with x hx _
    exact ⟨1, fun i => ⟨by rw [hyG x hx]; rfl, rfl⟩⟩

end EmbeddedContact
