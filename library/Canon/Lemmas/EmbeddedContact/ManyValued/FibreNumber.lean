/-
The number of points in which thick curves meet vertical planes.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Slope
import Canon.Lemmas.EmbeddedContact.ManyValued.ThickSequence

/-!
# Thick curves and vertical planes

The integrals of a thick curve over the planes `{x} × ℂ` are one and the same integer. If the planes
are complex lines, it is not negative for a small width, and it is bounded by the mass.

## Main results

* `EmbeddedContact.exists_frequently_integral_fibre_eq`: so it is the same for infinitely many
  curves of a sequence.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The number of points** of thick curves in the fibres is the same for infinitely many. -/
theorem exists_frequently_integral_fibre_eq {J' : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hR : 1 < R)
    (hv : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, J p (0, 1) = (0, I)) (h0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (hJ : TendstoUniformlyOn J' J atTop (ball 0 2 ×ˢ ball 0 R))
    (hZ : ∀ n, IsThickCurve (J' n) K (ε n) (ball 0 2 ×ˢ ball 0 R) (Z n) (τ n))
    (hτ : ∀ n, ∫ p in ball 0 2 ×ˢ ball 0 R, ‖τ n p‖ ≤ K)
    (h1 : ∀ n, ∀ p ∈ Z n, ‖p.1‖ < 2 → ‖p.2‖ < R → ‖p.2‖ ≤ 1) :
    ∃ N : ℕ, ∃ᶠ n in atTop, ∫ z in ball 0 R, τ n (0, z) ![(0, 1), (0, I)] = N := by
  set U := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R
  have hU : IsOpen U := isOpen_bidisc
  have hz (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ U) (h : 1 < ‖p.2‖) : τ n p = 0 :=
    (hZ n).eq_zero p hp fun hpZ =>
      h.not_ge (h1 n p hpZ (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2))
  have hi (n : ℕ) : IntegrableOn (τ n) U :=
    .of_bound ((isBounded_ball.prod isBounded_ball).measure_lt_top)
      ((hZ n).contDiffOn.continuousOn.aestronglyMeasurable hU.measurableSet) _
        (ae_restrict_of_forall_mem hU.measurableSet (hZ n).norm_le)
  have hK : 0 ≤ K := (integral_nonneg fun _ => norm_nonneg _).trans (hτ 0)
  -- the numbers are integers
  have hm (n : ℕ) : ∃ m : ℤ, ∫ z in ball 0 R, τ n (0, z) ![(0, 1), (0, I)] = m := by
    have h2 : ball (0 : ℂ) ((1 + R) / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
    have h3 (z : ℂ) (hz : ‖z‖ < R) : ((0 : ℂ), z) ∈ U :=
      ⟨mem_ball_self two_pos, mem_ball_zero_iff.2 hz⟩
    obtain ⟨m, hm⟩ := (hZ n).exists_integral_ball_eq (x := 0) (p := 0) (r := (1 + R) / 2)
      (by linarith) (fun z hz => h3 z (by rw [mem_closedBall_zero_iff] at hz; linarith))
      fun z hz hzZ => by
        rw [dist_zero_right] at hz
        have := h1 n _ hzZ (by simp) (by simp only; linarith)
        simp only at this
        linarith
    refine ⟨m, hm ▸ setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball h2 ?_⟩
    intro z hz'
    have h4 : (1 + R) / 2 ≤ ‖z‖ := by simpa using hz'.2
    rw [hz n _ (h3 z (mem_ball_zero_iff.1 hz'.1)) (by simp only; linarith)]
    rfl
  choose m hm using hm
  -- their integral over the disc
  set v := volume.real (ball (0 : ℂ) 1)
  have hv0 : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set V := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R
  have hVU : V ⊆ U := prod_mono_left (ball_subset_ball one_le_two)
  have hVm : MeasurableSet V := measurableSet_ball.prod measurableSet_ball
  have hi' (n : ℕ) : IntegrableOn (fun p => τ n p ![(0, 1), (0, I)]) V :=
    ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).integrable_comp
      ((hi n).mono_set hVU))
  have hvm (n : ℕ) : ∫ p in V, τ n p ![(0, 1), (0, I)] = v * m n := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (hi' n), setIntegral_congr_fun
      measurableSet_ball fun x hx => (integral_fibre_eq (hZ n).contDiffOn hR (hZ n).extDeriv_eq_zero
        (hz n) (ball_subset_ball one_le_two hx) (mem_ball_self two_pos)).trans (hm n)]
    simp [v]
  have hn (t : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : |t ![(0, 1), (0, I)]| ≤ ‖t‖ := by
    refine (abs_apply_le t _ _).trans_eq ?_
    simp
  have hτV (n : ℕ) : ∫ p in V, ‖τ n p‖ ≤ K := (setIntegral_mono_set (hi n).norm
    (.of_forall fun _ => norm_nonneg _) hVU.eventuallyLE).trans (hτ n)
  have hmK (n : ℕ) : v * |(m n : ℝ)| ≤ K := by
    rw [← abs_of_pos hv0, ← abs_mul, ← hvm]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ (hτV n))
    exact integral_mono (hi' n).abs ((hi n).mono_set hVU).norm fun p => hn _
  -- for large `n` they are not negative
  have hm0 : ∀ᶠ n in atTop, 0 ≤ m n := by
    obtain ⟨C, hC, hW⟩ := exists_neighbourhood K
    choose W hWm hWv hWZ using fun n => hW (J' n) (ε n) _ (Z n) (τ n) (h0 n) hU (hZ n) (hi n) (hτ n)
    have h2 : 0 < v / (4 * (K + 1)) := by positivity
    have h3 : Tendsto (fun n => K * ε n) atTop (𝓝 0) := by simpa using hε.const_mul K
    have h4 : Tendsto (fun n => K * C * ε n) atTop (𝓝 0) := by simpa using hε.const_mul (K * C)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hJ _ h2,
      h3.eventually_lt_const (show 0 < min 1 (R - 1) from lt_min one_pos (by linarith)),
      h4.eventually_lt_const (show 0 < v / 4 by positivity)] with n h5 h6 h7
    have hεn := h0 n
    have h8 (p : ℂ × ℂ) (hp : p ∈ V) : -((W n).indicator (fun _ => K / ε n) p +
        v / (4 * (K + 1)) * ‖τ n p‖) ≤ τ n p ![(0, 1), (0, I)] := by
      by_cases hpZ : p ∈ Z n
      · have h9 : closedBall p (K * ε n) ⊆ U := fun q hq => by
          have h10 := mem_ball_zero_iff.1 hp.1
          have h11 := h1 n p hpZ (by linarith) (mem_ball_zero_iff.1 hp.2)
          rw [mem_closedBall, dist_eq_norm] at hq
          have h12 := (norm_fst_le (q - p)).trans hq
          have h13 := (norm_snd_le (q - p)).trans hq
          have h14 := norm_add_le (q.1 - p.1) p.1
          have h15 := norm_add_le (q.2 - p.2) p.2
          rw [sub_add_cancel] at h14 h15
          have h16 := h6.trans_le (min_le_left _ _)
          have h17 := h6.trans_le (min_le_right _ _)
          simp only [Prod.fst_sub, Prod.snd_sub] at h12 h13
          exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
        rw [indicator_of_mem (hWZ n p hpZ h9 (mem_ball_self hεn))]
        have h10 := (hZ n).neg_le p (hVU hp) (0, 1)
        have h11 := h5 p (hVU hp)
        rw [dist_eq_norm] at h11
        have h12 := (J p - J' n p).le_of_opNorm_le h11.le (0, 1)
        have e : τ n p ![(0, 1), (0, I)] = τ n p ![(0, 1), J p (0, 1) - J' n p (0, 1)] +
            τ n p ![(0, 1), J' n p (0, 1)] := by
          rw [← hv p (hVU hp)]
          simp only [← twoForm_apply, map_sub]
          ring
        have h13 := (abs_apply_le (τ n p) (0, 1) (J p (0, 1) - J' n p (0, 1)))
        have h14 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp
        rw [h14] at h10 h12 h13
        have h15 := mul_le_mul_of_nonneg_left h12 (norm_nonneg (τ n p))
        rw [_root_.sub_apply] at h15
        rw [e]
        linarith [neg_abs_le (τ n p ![(0, 1), J p (0, 1) - J' n p (0, 1)])]
      · rw [(hZ n).eq_zero p (hVU hp) hpZ]
        have : 0 ≤ (W n).indicator (fun _ => K / ε n) p :=
          indicator_nonneg (fun _ _ => by positivity) p
        simpa using this
    have h9 : ∫ p in V, (W n).indicator (fun _ => K / ε n) p ≤ K * C * ε n := by
      have h10 : volume.real (V ∩ W n) ≤ C * ε n ^ 2 := ENNReal.toReal_le_of_le_ofReal
        (by positivity) ((measure_mono inter_subset_right).trans (hWv n))
      rw [setIntegral_indicator (hWm n), setIntegral_const, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right h10 (by positivity)).trans_eq ?_
      field_simp
    have h10 : IntegrableOn ((W n).indicator fun _ => K / ε n) V := (integrableOn_const
      ((isBounded_ball.prod isBounded_ball).measure_lt_top.ne)).indicator (hWm n)
    have h11 := setIntegral_mono_on ((h10.add (((hi n).mono_set hVU).norm.const_mul _)).neg) (hi' n)
      hVm h8
    simp only [Pi.neg_apply, Pi.add_apply] at h11
    rw [integral_neg, integral_add h10 (((hi n).mono_set hVU).norm.const_mul _), integral_const_mul,
      hvm] at h11
    have h12 : v / (4 * (K + 1)) * ∫ p in V, ‖τ n p‖ ≤ v / 4 := by
      refine (mul_le_mul_of_nonneg_left (hτV n) h2.le).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    by_contra h13
    have h14 : (m n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 h13)
    nlinarith
  by_contra h
  simp only [not_exists, not_frequently] at h
  obtain ⟨B, hB⟩ := exists_nat_gt (K / v)
  obtain ⟨n, hn1, hn2⟩ :=
    (((Finset.range B).eventually_all.2 fun k _ => h k).and hm0).exists
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn2
  have h2 := hmK n
  rw [hk] at h2
  refine hn1 k (Finset.mem_range.2 ?_) ((hm n).trans (by rw [hk]; rfl))
  rw [div_lt_iff₀ hv0] at hB
  have h3 : v * (k : ℝ) < v * B := by simpa [mul_comm] using h2.trans_lt hB
  exact_mod_cast lt_of_mul_lt_mul_left h3 hv0.le

end EmbeddedContact
