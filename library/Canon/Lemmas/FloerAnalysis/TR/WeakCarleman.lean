/-
The Carleman inequality for continuous weak solutions, and the spreading of their zeros.
-/
import Canon.Lemmas.FloerAnalysis.TR.DbarEstimates
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation
import Mathlib.Algebra.Order.Chebyshev

/-!
# Unique continuation for continuous weak solutions

The Carleman inequality passes to continuous compactly supported functions with a continuous weak
`∂_s + i ∂_t` by mollification. So a family of such functions, with `|(∂_s + i ∂_t) v_i|` bounded by
a multiple of `∑ |v_j|` on a disc, that vanishes near the centre vanishes on the disc.

## Main results

* `FloerAnalysis.carleman_weak`, `FloerAnalysis.eqOn_zero_of_weak_dbar_le`.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open FloerAnalysis.UniqueContinuation
open scoped Topology Convolution RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

/-- The Carleman inequality for a continuous function of compact support with a continuous weak
`∂_s + i ∂_t`. -/
theorem carleman_weak {v g : ℂ → ℂ} (hv : Continuous v) (hg : Continuous g) {R : ℝ}
    (hsv : v.support ⊆ closedBall 0 R) (hsg : g.support ⊆ closedBall 0 R)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • g x = -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (lam : ℝ) :
    2 * lam * ∫ z : ℂ, (fderiv ℝ (fun w => fderiv ℝ φ w 1) z 1 +
        fderiv ℝ (fun w => fderiv ℝ φ w Complex.I) z Complex.I) *
        (Real.exp (2 * lam * φ z) * ‖v z‖ ^ 2) ≤
      ∫ z : ℂ, Real.exp (2 * lam * φ z) * ‖g z‖ ^ 2 := by
  set k := fun n => (planeMollifier n).normed (volume : Measure ℂ) with hk
  set L : ℂ → ℝ := fun z => fderiv ℝ (fun w => fderiv ℝ φ w 1) z 1 +
    fderiv ℝ (fun w => fderiv ℝ φ w Complex.I) z Complex.I with hL
  have hLc : Continuous L := by
    have h : ∀ e : ℂ, ContDiff ℝ 1 fun w => fderiv ℝ φ w e := fun e =>
      (hφ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    exact (((h 1).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (((h _).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hW : Continuous fun z => Real.exp (2 * lam * φ z) :=
    Real.continuous_exp.comp (continuous_const.mul hφ.continuous)
  -- limits of weighted integrals of squared mollifications
  have hlim : ∀ (f : ℂ → ℂ) (c : ℂ → ℝ), Continuous f → Continuous c →
      f.support ⊆ closedBall 0 R →
      Tendsto (fun n => ∫ z, c z * ‖(k n ⋆[lsmul ℝ ℝ, volume] f) z‖ ^ 2) atTop
        (𝓝 (∫ z, c z * ‖f z‖ ^ 2)) := by
    intro f c hf hc hsf
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨M', hM'⟩ :=
      (isCompact_closedBall (0 : ℂ) (R + 1)).exists_bound_of_continuousOn hc.continuousOn
    have hfb : ∀ x, ‖f x‖ ≤ max M 0 := fun x => by
      by_cases hx : f x = 0
      · simp [hx]
      · exact (hM x (hsf hx)).trans (le_max_left _ _)
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (0 : ℂ) (R + 1)).indicator fun _ => max M' 0 * (max M 0) ^ 2) (fun n => ?_) ?_
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · exact (hc.mul (((planeMollifier n).hasCompactSupport_normed.continuous_convolution_left
        (lsmul ℝ ℝ) (planeMollifier n).continuous_normed
        hf.locallyIntegrable).norm.pow 2)).aestronglyMeasurable
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    · by_cases hz : z ∈ closedBall (0 : ℂ) (R + 1)
      · rw [indicator_of_mem hz, norm_mul, norm_pow, norm_norm]
        refine mul_le_mul ((hM' z hz).trans (le_max_left _ _))
          (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity) (le_max_right _ _)
        rw [convolution_def]
        refine (norm_integral_le_of_norm_le
          (((planeMollifier n).integrable_normed).mul_const (max M 0))
          (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
        · simp only [lsmul_apply, norm_smul, hk, Real.norm_eq_abs,
            abs_of_nonneg ((planeMollifier n).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hfb _) ((planeMollifier n).nonneg_normed t)
        · rw [integral_mul_const, (planeMollifier n).integral_normed, one_mul]
      · rw [indicator_of_notMem hz]
        have : (k n ⋆[lsmul ℝ ℝ, volume] f) z = 0 :=
          by_contra fun h => hz (support_planeMollifier_convolution_subset hsf n h)
        simp [this]
    · exact (((ContDiffBump.convolution_tendsto_right_of_continuous
        tendsto_planeMollifier_rOut hf z).norm.pow 2).const_mul (c z))
  have key : ∀ n, 2 * lam * ∫ z, L z * Real.exp (2 * lam * φ z) *
      ‖(k n ⋆[lsmul ℝ ℝ, volume] v) z‖ ^ 2 ≤
      ∫ z, Real.exp (2 * lam * φ z) * ‖(k n ⋆[lsmul ℝ ℝ, volume] g) z‖ ^ 2 := by
    intro n
    set vn := k n ⋆[lsmul ℝ ℝ, volume] v with hvn
    have hsm : ContDiff ℝ 2 vn :=
      (planeMollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (planeMollifier n).contDiff_normed hv.locallyIntegrable
    have hcs : HasCompactSupport vn := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall _ _) (support_planeMollifier_convolution_subset hsv n)
    set Bf : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ with hBf
    have hB : ∀ a b, Bf a b = ⟪a, b⟫ := fun a b => rfl
    have h := carleman_estimate Bf (fun a b => by rw [hB, hB, real_inner_comm])
      (fun a => by rw [hB]; exact real_inner_self_nonneg)
      ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
      (fun a b => by simp [hB])
      (fun a => by simp [← mul_assoc]) hφ hsm hcs lam
    simp only [hB, real_inner_self_eq_norm_sq, coe_restrictScalars',
      FunLike.coe_smul, coe_id', Pi.smul_apply, id_eq, smul_eq_mul] at h
    calc 2 * lam * ∫ z, L z * Real.exp (2 * lam * φ z) * ‖vn z‖ ^ 2
        = 2 * lam * ∫ z, L z * (Real.exp (2 * lam * φ z) * ‖vn z‖ ^ 2) := by simp only [mul_assoc]
      _ ≤ _ := h.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => by
          change Real.exp (2 * lam * φ z) * _ = _
          rw [dbar_convolution_eq_of_weak hv.locallyIntegrable hweak
              (planeMollifier n).contDiff_normed
            (planeMollifier n).hasCompactSupport_normed z])))
  have h := le_of_tendsto_of_tendsto'
    ((hlim v (fun z => L z * Real.exp (2 * lam * φ z)) hv (hLc.mul hW) hsv).const_mul (2 * lam))
    (hlim g _ hg hW hsg) key
  simpa only [mul_assoc] using h

/-- A family of continuous compactly supported functions with continuous weak `∂_s + i ∂_t`, that
bound these by a multiple of `∑ |v_j|` on a disc and vanish near its centre, vanishes on the
disc. -/
theorem eqOn_zero_of_weak_dbar_le {ι : Type*} [Fintype ι] {v g : ι → ℂ → ℂ}
    (hv : ∀ i, Continuous (v i)) (hg : ∀ i, Continuous (g i)) {R : ℝ}
    (hsv : ∀ i, (v i).support ⊆ closedBall 0 R) (hsg : ∀ i, (g i).support ⊆ closedBall 0 R)
    (hweak : ∀ i, ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • g i x =
        -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v i x)
    {a : ℂ} {r₀ b M : ℝ} (hr₀ : 0 < r₀) (hM : ∀ z ∈ ball a b, ∀ i, ‖g i z‖ ≤ M * ∑ j, ‖v j z‖)
    (h0 : ∀ i, EqOn (v i) 0 (ball a r₀)) : ∀ i, EqOn (v i) 0 (ball a b) := by
  rcases le_or_gt b 0 with hb | hb
  · intro i z hz
    simp [ball_eq_empty.2 hb] at hz
  intro i₀ z₁ hz₁
  set S : ℂ → ℝ := fun z => ∑ i, ‖v i z‖ ^ 2 with hS
  have hS0 : ∀ z, 0 ≤ S z := fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSc : Continuous S := continuous_finsetSum _ fun i _ => (hv i).norm.pow 2
  have hSsupp : S.support ⊆ closedBall 0 R := fun z hz => by
    by_contra h
    exact hz (Finset.sum_eq_zero fun i _ => by
      simp [show v i z = 0 from by_contra fun h' => h (hsv i h')])
  set G : ℂ → ℝ := fun z => ∑ i, ‖g i z‖ ^ 2 with hG
  have hGc : Continuous G := continuous_finsetSum _ fun i _ => (hg i).norm.pow 2
  set k : ℝ := 2 / r₀ ^ 2 with hk
  have hkpos : 0 < k := by positivity
  set K := closedBall (0 : ℂ) R
  obtain ⟨Rc, hRc0, hRc⟩ : ∃ Rc : ℝ, 0 ≤ Rc ∧ K ⊆ closedBall a Rc :=
    ⟨max (R + ‖a‖) 0, le_max_right _ _, fun z hz => by
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hz
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le z a).trans ((add_le_add_left hz _).trans (le_max_left _ _))⟩
  set c₀ := 4 * k * Real.exp (-k * Rc ^ 2) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set eb := Real.exp (-k * b ^ 2) with heb
  set D := ∑ i, ∫ z, ‖g i z‖ ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => integral_nonneg fun z => sq_nonneg _
  set N : ℝ := (Fintype.card ι : ℝ) * (M ^ 2 * (Fintype.card ι : ℝ)) with hN
  have hN0 : 0 ≤ N := by positivity
  have main : ∀ τ : ℝ, 0 ≤ τ → N < 2 * τ * c₀ → (2 * τ * c₀ - N) * ∫ z in ball a b, S z ≤ D := by
    intro τ hτ hτN
    set W : ℂ → ℝ := fun z => Real.exp (2 * τ * weight k a z) with hWdef
    have hWc : Continuous W :=
      Real.continuous_exp.comp (continuous_const.mul (contDiff_weight k a).continuous)
    have iW : ∀ f : ℂ → ℝ, Continuous f → f.support ⊆ K → Integrable (fun z => W z * f z) :=
      fun f hf hs => (hWc.mul hf).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
          simp [show f z = 0 from by_contra fun h => hz (hs h)])
    have hlap : ∀ i, 2 * τ * c₀ * ∫ z, W z * ‖v i z‖ ^ 2 ≤ ∫ z, W z * ‖g i z‖ ^ 2 := by
      intro i
      have h := carleman_weak (hv i) (hg i) (hsv i) (hsg i) (hweak i) (contDiff_weight k a) τ
      refine le_trans ?_ h
      rw [mul_assoc (2 * τ), ← integral_const_mul c₀]
      refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
        (Eventually.of_forall fun z => by positivity) ?_ (Eventually.of_forall fun z => ?_))
        (by positivity)
      · simp_rw [laplacian_weight, ← mul_assoc]
        refine ((((contDiff_weight k a).continuous.mul (by fun_prop)).mul hWc).mul
          ((hv i).norm.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
            simp [show v i z = 0 from by_contra fun h => hz (hsv i h)])
      · rcases eq_or_ne (v i z) 0 with h0' | h0'
        · simp [h0']
        have h₁ : r₀ ≤ ‖z - a‖ := by
          by_contra h
          exact h0' (h0 i (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h))
        have h₂ : ‖z - a‖ ≤ Rc := by
          simpa [mem_closedBall, dist_eq_norm] using hRc (hsv i h0')
        have h₃ : 2 ≤ k * ‖z - a‖ ^ 2 := by
          calc (2 : ℝ) = k * r₀ ^ 2 := by rw [hk, div_mul_cancel₀]; positivity
            _ ≤ _ := by gcongr
        change c₀ * (W z * ‖v i z‖ ^ 2) ≤ _ * (W z * ‖v i z‖ ^ 2)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [laplacian_weight, hc₀, mul_comm (weight k a z)]
        refine mul_le_mul (by nlinarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by nlinarith)
        exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by linarith)
    have hbound : ∀ z, W z * G z ≤ N * (W z * S z) + Real.exp (2 * τ * eb) * G z := by
      intro z
      have hG0 : 0 ≤ G z := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hS' : 0 ≤ N * (W z * S z) := mul_nonneg hN0 (mul_nonneg (Real.exp_pos _).le (hS0 z))
      have hE : 0 ≤ Real.exp (2 * τ * eb) * G z := mul_nonneg (Real.exp_pos _).le hG0
      by_cases hz : z ∈ ball a b
      · have hs : (∑ j, ‖v j z‖) ^ 2 ≤ (Fintype.card ι : ℝ) * S z := by
          simpa [hS] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖v j z‖)
        have : G z ≤ N * S z :=
          calc G z ≤ ∑ _i : ι, M ^ 2 * (∑ j, ‖v j z‖) ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← mul_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (hM z hz i) 2
            _ = (Fintype.card ι : ℝ) * (M ^ 2 * (∑ j, ‖v j z‖) ^ 2) := by simp
            _ ≤ (Fintype.card ι : ℝ) * (M ^ 2 * ((Fintype.card ι : ℝ) * S z)) := by gcongr
            _ = N * S z := by rw [hN]; ring
        have := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 * τ * weight k a z)).le
        linarith
      · rw [mem_ball, dist_eq_norm, not_lt] at hz
        have : W z ≤ Real.exp (2 * τ * eb) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hb.le hz 2) (by linarith)))
                (by positivity))
        have := mul_le_mul_of_nonneg_right this hG0
        linarith
    have hGs : G.support ⊆ K := fun z hz => by
      by_contra h
      exact hz (Finset.sum_eq_zero fun i _ => by
        simp [show g i z = 0 from by_contra fun h' => h (hsg i h')])
    have iSW : Integrable fun z => W z * S z := iW S hSc hSsupp
    have iG : Integrable G := hGc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hGs)
    have ivi : ∀ i, Integrable fun z => W z * ‖v i z‖ ^ 2 := fun i =>
      iW _ ((hv i).norm.pow 2) fun z hz => hsv i fun h => hz (by simp [h])
    have igi : ∀ i, Integrable fun z => W z * ‖g i z‖ ^ 2 := fun i =>
      iW _ ((hg i).norm.pow 2) fun z hz => hsg i fun h => hz (by simp [h])
    have hsum : 2 * τ * c₀ * ∫ z, W z * S z ≤ ∫ z, W z * G z := by
      simp only [hS, hG, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => ivi i, integral_finsetSum _ fun i _ => igi i,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hlap i
    have hint : ∫ z, W z * G z ≤ N * (∫ z, W z * S z) + Real.exp (2 * τ * eb) * D := by
      have hDG : D = ∫ z, G z := by
        rw [hD, ← integral_finsetSum]
        exact fun i _ => ((hg i).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => by
            simp [show g i z = 0 from by_contra fun h => hz (hsg i h)])
      rw [hDG, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (iSW.const_mul N) (iG.const_mul _)]
      exact integral_mono (iW G hGc hGs) ((iSW.const_mul N).add (iG.const_mul _)) hbound
    have hlow : Real.exp (2 * τ * eb) * ∫ z in ball a b, S z ≤ ∫ z, W z * S z := by
      rw [← integral_const_mul]
      refine le_trans ?_ (setIntegral_le_integral (s := ball a b) iSW
        (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (hS0 z)))
      refine setIntegral_mono_on ((hSc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
          hSsupp)).integrableOn.const_mul _) iSW.integrableOn measurableSet_ball fun z hz => ?_
      rw [mem_ball, dist_eq_norm] at hz
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) (by positivity))) (hS0 z)
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hz.le 2) (by linarith)
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (2 * τ * eb))
    have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 * τ * c₀ - N by linarith)
    linarith
  have hI : ∫ z in ball a b, S z = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg measurableSet_ball fun z _ => hS0 z)
    by_contra! hpos
    set q := (D + 1) / ∫ z in ball a b, S z
    have hq : 0 ≤ q := by positivity
    have h := main ((N + q + 1) / (2 * c₀)) (by positivity)
      (by field_simp; linarith)
    have hqq : q * ∫ z in ball a b, S z = D + 1 := div_mul_cancel₀ _ hpos.ne'
    have e : 2 * ((N + q + 1) / (2 * c₀)) * c₀ - N = q + 1 := by field_simp; ring
    rw [e] at h
    linarith
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (μ := volume) (s := ball a b)
    (Eventually.of_forall hS0) (hSc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        hSsupp)).integrableOn).1 hI
  have hSz : S z₁ = 0 :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball hSc.continuousOn continuousOn_const hz₁
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j z₁‖).1 hSz i₀
    (Finset.mem_univ i₀)

end FloerAnalysis
