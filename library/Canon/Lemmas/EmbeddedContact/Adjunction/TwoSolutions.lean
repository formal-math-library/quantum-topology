/-
Values of solutions of Cauchy–Riemann inequalities that are taken twice.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalIndices
import Canon.Lemmas.EmbeddedContact.Adjunction.ExceptionalPoint
import Canon.Lemmas.FloerAnalysis.SS.MorseSard

/-!
# Values that are taken twice

Let `D` be a function of the plane such that `‖∂̄ D‖ ≤ C |im D|` off one point, where `D` and its
derivative vanish.  Its order at this point is at least two.  By the Morse–Sard theorem almost all
real numbers are regular values, which are taken with order one, so small ones are taken twice.

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder.two_le_of_norm_dbar_le`: the order.
* `BorderedFloer.Strips.Adjunction.frequently_exists_ne_of_norm_dbar_le`: two solutions.
-/

open Complex Filter Set Topology

noncomputable section

namespace BorderedFloer.Strips.Adjunction

open CauchyTransform (dbar)

variable {G : ℂ → ℂ} {a : ℂ} {m : ℤ}

/-- A solution of a Cauchy–Riemann inequality has order at least two at a zero of its
derivative. -/
theorem HasOrder.two_le_of_norm_dbar_le (h : HasOrder G a m) {C : ℝ} (h0 : G a = 0)
    (h1 : HasFDerivAt G (0 : ℂ →L[ℝ] ℂ) a)
    (hG : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℝ G z ∧ ‖dbar G z‖ ≤ C * ‖G z‖) : 2 ≤ m := by
  let F (z : ℂ) : ℂ := G z * (z - a)⁻¹
  have hF : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℝ F z ∧ ‖dbar F z‖ ≤ C * ‖F z‖ := by
    filter_upwards [hG, self_mem_nhdsWithin] with z hz hne
    have h2 := ((hasDerivAt_inv (sub_ne_zero.2 hne)).comp z
      ((hasDerivAt_id z).sub_const a)).hasFDerivAt.restrictScalars ℝ
    have h3 := hz.1.hasFDerivAt.mul h2
    have h4 : dbar F z = dbar G z * (z - a)⁻¹ := by
      rw [dbar, show fderiv ℝ F z = _ from h3.fderiv, dbar]
      simp
      ring_nf
      simp
    refine ⟨h3.differentiableAt, ?_⟩
    rw [h4, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)
  obtain ⟨n, hn⟩ := exists_hasOrder (G := F) (a := a) (by
    filter_upwards [hF, h.eventually_ne_zero, self_mem_nhdsWithin] with z hz hz' hne
    exact ⟨hz.1.continuousAt, mul_ne_zero hz' (inv_ne_zero (sub_ne_zero.2 hne))⟩)
  have h2 : m = n + 1 := h.unique (by
    simpa using (hn.mul (hasOrder_sub_pow a 1)).congr (by
      filter_upwards [self_mem_nhdsWithin] with z hne
      simp [F, sub_ne_zero.2 hne]))
  have h3 : Tendsto F (𝓝[≠] a) (𝓝 0) := by
    simpa [h0, F, div_eq_mul_inv] using
      (h1.isLittleO.mono (nhdsWithin_le_nhds (s := {a}ᶜ))).tendsto_div_nhds_zero
  have := hn.pos_of_norm_dbar_le h3 hF
  omega

/-- The derivative vanishes where a value is taken with order at least two. -/
theorem hasFDerivAt_zero_of_eq_pow_mul {D q : ℂ → ℂ} {k : ℕ} (hk : 2 ≤ k) (hq : ContinuousAt q a)
    (h : ∀ᶠ ζ in 𝓝 a, D ζ - D a = (ζ - a) ^ k * q ζ) : HasFDerivAt D (0 : ℂ →L[ℝ] ℂ) a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hk)
  have h1 : Tendsto (fun ζ => (ζ - a) ^ k * q ζ) (𝓝 a) (𝓝 0) := by
    have h2 : ContinuousAt (fun ζ => (ζ - a) ^ k * q ζ) a := by fun_prop
    simpa [show k ≠ 0 by omega] using h2.tendsto
  refine .of_isLittleO (Asymptotics.isLittleO_iff_exists_eq_mul.2 ⟨_, h1, ?_⟩)
  filter_upwards [h] with ζ hζ
  simp [hζ, pow_succ]
  ring

/-- **Two solutions.**  Let `D` be a solution of a Cauchy–Riemann inequality with one exceptional
point, where the value and the derivative vanish.  Arbitrarily small real numbers are taken twice
near this point. -/
theorem frequently_exists_ne_of_norm_dbar_le {D : ℂ → ℂ} {C : ℝ}
    (hc : ∀ᶠ ζ in 𝓝 a, ContinuousAt D ζ)
    (hD : ∀ᶠ ζ in 𝓝[≠] a, ContDiffAt ℝ 2 D ζ ∧ ‖dbar D ζ‖ ≤ C * |(D ζ).im|)
    (h0 : D a = 0) (h1 : HasFDerivAt D (0 : ℂ →L[ℝ] ℂ) a) (hne : ∃ᶠ ζ in 𝓝 a, D ζ ≠ 0)
    {N : Set ℂ} (hN : N ∈ 𝓝 a) :
    ∃ᶠ c : ℝ in 𝓝[≠] 0, ∃ ζ ∈ N, ∃ ζ' ∈ N, ζ ≠ ζ' ∧ D ζ = c ∧ D ζ' = c := by
  have hle {z : ℂ} (c : ℝ) (hz : ‖dbar D z‖ ≤ C * |(D z).im|) : ‖dbar D z‖ ≤ |C| * ‖D z - c‖ := by
    have h2 := abs_im_le_norm (D z - c)
    rw [sub_im, ofReal_im, sub_zero] at h2
    exact hz.trans (mul_le_mul (le_abs_self C) h2 (abs_nonneg _) (abs_nonneg _))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 hD).and (eventually_mem_set.2 hN))
  have hU : IsOpen (Metric.ball a r \ {a}) := Metric.isOpen_ball.sdiff isClosed_singleton
  by_cases hi : ∀ᶠ ζ in 𝓝[≠] a, D ζ ≠ 0
  · obtain ⟨m, hm⟩ := exists_hasOrder ((eventually_nhdsWithin_of_eventually_nhds hc).and hi)
    have hm2 : 2 ≤ m := hm.two_le_of_norm_dbar_le (C := |C|) h0 h1 (hD.mono fun z hz =>
      ⟨hz.1.differentiableAt (by simp), by simpa using hle 0 hz.2⟩)
    obtain ⟨ε, hε0, hε, hg, hεr⟩ := hm.exists_hasWinding hc (Metric.ball_mem_nhds a hr)
    -- the regular values of the real part
    have hd := FloerAnalysis.MorseSard.dense_compl_image_not_surjective_fderiv (r := 2)
      (f := fun ζ => (D ζ).re) (by norm_num) (by simp) hU fun ζ hζ =>
        (reCLM.contDiff.contDiffAt.comp ζ ((hb ζ hζ.1).1 hζ.2).1).contDiffWithinAt
    refine frequently_nhdsWithin_iff.2 (((mem_closure_iff_frequently.1
      ((hd.sdiff_singleton 0) 0)).and_eventually
        ((continuous_ofReal.tendsto' 0 0 ofReal_zero).eventually
          (eventually_hasWinding_sub hε (hg.mono Metric.sphere_subset_closedBall)))).mono ?_)
    rintro c ⟨⟨hcd, hc0⟩, hw⟩
    refine ⟨?_, hc0⟩
    by_contra! hcon
    -- the solution
    obtain ⟨z, hz, hzc⟩ : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, D (a + ε * z) = c := by
      by_contra! h
      have := hw.unique (HeegaardFloer.ModelDisk.hasWinding_zero_of_forall_ne_zero
        (hg.sub continuousOn_const) fun z hz => sub_ne_zero.2 (h z hz))
      omega
    have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).lt_of_ne fun h =>
      hw.ne_zero h (sub_eq_zero.2 hzc)
    have hzU : a + ε * z ∈ Metric.ball a r \ {a} := ⟨hεr z hz, fun h => hc0 (by
      rw [h, h0] at hzc
      exact_mod_cast hzc.symm)⟩
    set ζ₁ := a + ε * z with hζ₁
    obtain h2 | ⟨k, q, hq, hqc, hqk⟩ := CauchyTransform.eventually_eq_zero_or_exists_pow
      (w := fun ζ => D ζ - c) (z₀ := ζ₁) (C := |C|)
      ((hU.eventually_mem hzU).mono fun ζ hζ => ((hb ζ hζ.1).1 hζ.2).1.sub contDiffAt_const)
      ((hU.eventually_mem hzU).mono fun ζ hζ => by
        rw [dbar, fderiv_sub_const]
        exact hle c ((hb ζ hζ.1).1 hζ.2).2)
    · obtain ⟨ζ, ⟨h3, h4⟩, h5⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (h2.and (hU.eventually_mem hzU))).and (self_mem_nhdsWithin : {ζ₁}ᶜ ∈ 𝓝[≠] ζ₁)).exists
      exact hcon ζ (hb ζ h4.1).2 ζ₁ (hb ζ₁ hzU.1).2 h5 (sub_eq_zero.1 h3) hzc
    · have h2 : HasOrder (fun ζ => D ζ - c) ζ₁ k := by
        simpa using ((hasOrder_sub_pow ζ₁ k).mul (hasOrder_zero_of_ne hqc hq)).congr
          (eventually_nhdsWithin_of_eventually_nhds hqk)
      have h3 : HasOrder (fun w : ℂ => a + ε * w - ζ₁) z 1 :=
        ((hasOrder_sub_pow z 1).const_mul (ofReal_ne_zero.2 hε0.ne')).congr
          (Eventually.of_forall fun w => by rw [hζ₁]; ring)
      have h4 := h2.comp h3
        ((by fun_prop : Continuous fun w : ℂ => a + ε * w).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
      have h5 := hasWinding_sum_order {z} (by simpa using hz1) (fun _ => k * 1)
        (g := fun w => D (a + ε * w) - c) (fun w hw' hwz =>
          ⟨(hg w hw').sub continuousWithinAt_const, sub_ne_zero.2 fun h => hcon _ (hb _ (hεr w hw')).2 ζ₁ (hb ζ₁ hzU.1).2 (fun h => hwz (by
            simpa [hζ₁, hε0.ne'] using h)) h hzc⟩) (by simpa using h4)
      have h6 : 2 ≤ k := by
        have := hw.unique h5
        simp at this
        omega
      have h7 := hasFDerivAt_zero_of_eq_pow_mul (D := D) h6 hqc.self_of_nhds (by rwa [hzc])
      refine hcd ⟨ζ₁, ⟨hzU, fun h => ?_⟩, by simp [hzc]⟩
      rw [show fderiv ℝ (fun ζ => (D ζ).re) ζ₁ = _ from (reCLM.hasFDerivAt.comp ζ₁ h7).fderiv,
        ContinuousLinearMap.comp_zero] at h
      obtain ⟨_, h8⟩ := h 1
      simp at h8
  · have hi' := (not_eventually.1 hi).and_eventually (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds a hr)))
    obtain ⟨z, hz0, hz⟩ := hi'.exists
    obtain ⟨z', ⟨hz0', hz'⟩, hne'⟩ := (hi'.and_eventually (eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds (Ne.symm hz.1)))).exists
    obtain ⟨ζ, hζ, hζ'⟩ := (hne.and_eventually (Metric.ball_mem_nhds a hr)).exists
    obtain ⟨u, v, hu, hv, hzu, hzv, huv⟩ := t2_separation hne'
    have key {x : ℂ} (hx : x ∈ Metric.ball a r \ {a}) (hx0 : D x = 0) {n : Set ℂ} (hn : n ∈ 𝓝 x) :
        ∀ᶠ c : ℝ in 𝓝 0, ∃ ζ ∈ n, D ζ = c :=
      (continuous_ofReal.tendsto' 0 0 ofReal_zero).eventually
        (eventually_exists_eq_of_norm_dbar_le (C := |C|) hU
          (CauchyTransform.isPreconnected_ball_diff_center a hr)
          (fun ζ hζ => ⟨((hb ζ hζ.1).1 hζ.2).1, by simpa using hle 0 ((hb ζ hζ.1).1 hζ.2).2⟩)
          ⟨ζ, ⟨hζ', fun h => hζ (h ▸ h0)⟩, hζ⟩ hx hx0 hn)
    refine (eventually_nhdsWithin_of_eventually_nhds ((key ⟨hz'.2, hz'.1⟩ (not_not.1 hz0')
      (inter_mem (hu.mem_nhds hzu) (Metric.isOpen_ball.mem_nhds hz'.2))).and
      (key ⟨hz.2, hz.1⟩ (not_not.1 hz0)
      (inter_mem (hv.mem_nhds hzv) (Metric.isOpen_ball.mem_nhds hz.2))))).frequently.mono ?_
    rintro c ⟨⟨x, hx, hxc⟩, y, hy, hyc⟩
    exact ⟨x, (hb x hx.2).2, y, (hb y hy.2).2, huv.ne_of_mem hx.1 hy.1, hxc, hyc⟩

end BorderedFloer.Strips.Adjunction
