/-
Squeezing the round pair of pants into a neighbourhood of two circles joined by a segment.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerAnalysis.BP.EyeglassField
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The round pants squeezed onto an eyeglass

For every open set around the circles of radius `1 / 4` about `0` and `1` and the segment between
them a diffeomorphism of the plane fixes both discs and carries the round pair of pants into the
set.  The image of the outer circle misses the segment and crosses each other short radius at
either hole once, transversally.

## Main results

* `FloerAnalysis.BP.exists_eyeSqueeze`: the diffeomorphism.
-/

open Set Complex Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FloerAnalysis.BP

/-- A function that does not decrease while it is less than `b` stays above both its initial
value and `b`, whichever is smaller. -/
theorem min_le_of_deriv_nonneg {N N' : ℝ → ℝ} {b : ℝ} (hd : ∀ t, HasDerivAt N (N' t) t)
    (h : ∀ t, 0 ≤ t → N t < b → 0 ≤ N' t) {t : ℝ} (ht : 0 ≤ t) : min (N 0) b ≤ N t := by
  by_contra hlt
  have hc : Continuous N := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hS : IsCompact (Icc 0 t ∩ {s | min (N 0) b ≤ N s}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  obtain ⟨s, hs⟩ := hS.exists_isGreatest
    ⟨0, left_mem_Icc.2 ht, show min (N 0) b ≤ N 0 from min_le_left _ _⟩
  have hmono : MonotoneOn N (Icc s t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t) hc.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    refine h x (hs.1.1.1.trans hx.1.le) (lt_of_not_ge fun hb => ?_)
    exact absurd (hs.2 ⟨⟨hs.1.1.1.trans hx.1.le, hx.2.le⟩, (min_le_right _ _).trans hb⟩)
      hx.1.not_ge
  exact hlt (hs.1.2.trans (hmono (left_mem_Icc.2 hs.1.1.2) (right_mem_Icc.2 hs.1.1.2) hs.1.1.2))

/-- A function with derivative at least `c` at all positive times grows linearly. -/
theorem add_mul_le_of_le_deriv {N N' : ℝ → ℝ} {c : ℝ} (hd : ∀ t, HasDerivAt N (N' t) t)
    (h : ∀ t, 0 ≤ t → c ≤ N' t) {t : ℝ} (ht : 0 ≤ t) : N 0 + c * t ≤ N t := by
  have hd' : ∀ s, HasDerivAt (fun s => N s - c * s) (N' s - c) s := fun s =>
    ((hd s).sub ((hasDerivAt_id' s).const_mul c)).congr_deriv (by rw [mul_one])
  have := min_le_of_deriv_nonneg hd' (b := N 0 - c * 0) (fun s hs _ => sub_nonneg.2 (h s hs)) ht
  simp only [min_self] at this
  linarith

theorem hasDerivAt_normSq {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => normSq (g s)) (2 * ((g t).re * g'.re + (g t).im * g'.im)) t := by
  have hre : HasDerivAt (fun s => (g s).re) g'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : HasDerivAt (fun s => (g s).im) g'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hg
  simp only [normSq_apply]
  exact ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)

theorem eyeSpeed_le_one (z : ℂ) : eyeSpeed z ≤ 1 := by
  have h : ∀ x, expNegInvGlue x ≤ 1 := fun x => by
    rcases le_or_gt x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx]; exact zero_le_one
    · rw [expNegInvGlue, if_neg hx.not_ge, Real.exp_le_one_iff]
      exact neg_nonpos.2 (inv_nonneg.2 hx.le)
  exact mul_le_one₀ (Real.smoothTransition.le_one _)
    (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    (mul_le_one₀ (h _) (expNegInvGlue.nonneg _) (h _))

/-- Backwards along the field the only points of the disc of radius `3` which do not escape from
it lie in the two holes or on the segment. -/
theorem mem_eyeglass_of_bounded {g : ℝ → ℂ}
    (hg : ∀ t, HasDerivAt g (-eyeField (g t)) t) (hb : ∀ t, 0 ≤ t → normSq (g t) ≤ 9) :
    normSq (g 0) ≤ 1 / 16 ∨ normSq (g 0 - 1) ≤ 1 / 16 ∨
      (g 0).im = 0 ∧ (g 0).re ∈ Icc (0 : ℝ) 1 := by
  by_contra hcon
  obtain ⟨h0, h1, h2⟩ : 1 / 16 < normSq (g 0) ∧ 1 / 16 < normSq (g 0 - 1) ∧
      ¬((g 0).im = 0 ∧ (g 0).re ∈ Icc (0 : ℝ) 1) := by
    simpa only [not_or, not_le] using hcon
  have hre : ∀ t, HasDerivAt (fun s => (g s).re) (-(eyeSpeed (g t) * eyeSlope (g t))) t :=
    fun t => (reCLM.hasFDerivAt.comp_hasDerivAt t (hg t)).congr_deriv (by simp [eyeField_re])
  have him : ∀ t, HasDerivAt (fun s => (g s).im) (eyeSpeed (g t) * (g t).im) t :=
    fun t => (imCLM.hasFDerivAt.comp_hasDerivAt t (hg t)).congr_deriv (by simp [eyeField_im])
  set a₀ := min (normSq (g 0)) (1 / 4)
  set a₁ := min (normSq (g 0 - 1)) (1 / 4)
  have ha₀ : ∀ t, 0 ≤ t → a₀ ≤ normSq (g t) := fun t ht => by
    refine min_le_of_deriv_nonneg (fun s => hasDerivAt_normSq (hg s)) (fun s _ hs => ?_) ht
    have := re_mul_eyeSlope_nonpos (z := g s) (by nlinarith [normSq_ge_re_sq (g s)])
    simp only [neg_re, neg_im, eyeField_re, eyeField_im]
    nlinarith [mul_nonneg (eyeSpeed_nonneg (g s)) (sub_nonneg.2 this),
      mul_nonneg (eyeSpeed_nonneg (g s)) (mul_self_nonneg (g s).im)]
  have ha₁ : ∀ t, 0 ≤ t → a₁ ≤ normSq (g t - 1) := fun t ht => by
    refine min_le_of_deriv_nonneg (fun s => hasDerivAt_normSq ((hg s).sub_const 1))
      (fun s _ hs => ?_) ht
    have hr := normSq_ge_re_sq (g s - 1)
    simp only [sub_re, one_re] at hr
    have := re_sub_one_mul_eyeSlope_nonpos (z := g s) (by nlinarith)
    simp only [neg_re, neg_im, sub_re, one_re, sub_im, one_im, sub_zero, eyeField_re, eyeField_im]
    nlinarith [mul_nonneg (eyeSpeed_nonneg (g s)) (sub_nonneg.2 this),
      mul_nonneg (eyeSpeed_nonneg (g s)) (mul_self_nonneg (g s).im)]
  set R : Set ℂ := {z | normSq z ≤ 9 ∧ a₀ ≤ normSq z ∧ a₁ ≤ normSq (z - 1)}
  have hR : IsCompact R := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ fun z hz => ?_
    · exact (isClosed_le continuous_normSq continuous_const).inter
        ((isClosed_le continuous_const continuous_normSq).inter (isClosed_le continuous_const
          (continuous_normSq.comp (continuous_id.sub continuous_const))))
    · have := hz.1
      rw [normSq_eq_norm_sq] at this
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg z]
  obtain ⟨z₀, hz₀, hmin⟩ := hR.exists_isMinOn
    ⟨g 0, hb 0 le_rfl, min_le_left _ _, min_le_left _ _⟩ contDiff_eyeSpeed.continuous.continuousOn
  set m := eyeSpeed z₀
  have hm : 0 < m := eyeSpeed_pos (hz₀.1.trans (by norm_num))
    ((lt_min h0 (by norm_num)).trans_le hz₀.2.1) ((lt_min h1 (by norm_num)).trans_le hz₀.2.2)
  have hmle : ∀ t, 0 ≤ t → m ≤ eyeSpeed (g t) :=
    fun t ht => hmin ⟨hb t ht, ha₀ t ht, ha₁ t ht⟩
  -- the height cannot be positive, nor the real part outside the segment
  have hgrow : ∀ (N N' : ℝ → ℝ) (c : ℝ), (∀ t, HasDerivAt N (N' t) t) → 0 < c →
      (∀ t, 0 ≤ t → c ≤ N' t) → (∀ t, 0 ≤ t → N t ≤ 9) → False := fun N N' c hd hc hle hN => by
    have h9 : N 0 ≤ 9 := hN 0 le_rfl
    have ht : 0 ≤ (10 - N 0) / c := div_nonneg (by linarith) hc.le
    have := add_mul_le_of_le_deriv hd hle ht
    rw [mul_div_cancel₀ _ hc.ne'] at this
    linarith [hN _ ht]
  have hbr : ∀ t, 0 ≤ t → (g t).re ≤ 3 ∧ -3 ≤ (g t).re := fun t ht => by
    have := (normSq_ge_re_sq (g t)).trans (hb t ht)
    constructor <;> nlinarith
  have hy : (g 0).im = 0 := by
    by_contra hy
    have hd : ∀ t, HasDerivAt (fun s => (g s).im * (g s).im)
        (2 * eyeSpeed (g t) * ((g t).im * (g t).im)) t :=
      fun t => ((him t).mul (him t)).congr_deriv (by ring)
    have hmono : ∀ t, 0 ≤ t → (g 0).im * (g 0).im ≤ (g t).im * (g t).im := fun t ht => by
      simpa using min_le_of_deriv_nonneg hd (b := (g 0).im * (g 0).im)
        (fun s _ _ => mul_nonneg (mul_nonneg zero_le_two (eyeSpeed_nonneg _))
          (mul_self_nonneg _)) ht
    refine hgrow _ _ (2 * m * ((g 0).im * (g 0).im)) hd
      (mul_pos (mul_pos two_pos hm) (mul_self_pos.2 hy)) (fun t ht => ?_)
      fun t ht => ?_
    · exact mul_le_mul (by linarith [hmle t ht]) (hmono t ht) (mul_self_nonneg _)
        (by linarith [eyeSpeed_nonneg (g t)])
    · have := hb t ht
      rw [normSq_apply] at this
      nlinarith [mul_self_nonneg (g t).re]
  have hxc : Continuous fun t => (g t).re :=
    continuous_iff_continuousAt.2 fun t => (hre t).continuousAt
  rcases lt_or_ge (g 0).re 0 with hx | hx
  · -- the real part never reaches zero
    have hneg : ∀ t, 0 ≤ t → (g t).re < 0 := fun t ht => by
      by_contra hge
      obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc 0 t, (g s).re = 0 :=
        intermediate_value_Icc ht hxc.continuousOn ⟨hx.le, not_lt.1 hge⟩
      have hb0 := min_le_of_deriv_nonneg (b := 1 / 4) (fun r => (hre r).mul (hre r))
        (fun r _ hr => by
          simp only [Pi.mul_apply] at hr
          have := mul_nonneg (eyeSpeed_nonneg (g r))
            (neg_nonneg.2 (re_mul_eyeSlope_nonpos (z := g r) (by nlinarith)))
          linarith) hs.1
      simp only [Pi.mul_apply, hs0, mul_zero] at hb0
      exact hb0.not_gt (lt_min (mul_pos_of_neg_of_neg hx hx) (by norm_num))
    have hle : ∀ t, 0 ≤ t → -(g 0).re ≤ -(g t).re := fun t ht => by
      have := min_le_of_deriv_nonneg (b := -(g 0).re) (fun r => (hre r).neg)
        (fun r hr _ => by
          rw [neg_neg]
          exact mul_nonneg (eyeSpeed_nonneg _)
            (by linarith [eyeSlope_of_neg (hneg r hr), hneg r hr]))
        ht
      simpa using this
    refine hgrow (fun s => -(g s).re) _ (m * (-(g 0).re / 2))
      (fun s => (hre s).neg.congr_deriv (neg_neg _)) (mul_pos hm (by linarith)) (fun t ht => ?_)
      fun t ht => by linarith [(hbr t ht).2]
    exact mul_le_mul (hmle t ht) (by linarith [hle t ht, eyeSlope_of_neg (hneg t ht)])
      (by linarith) (eyeSpeed_nonneg _)
  · have hx1 : 1 < (g 0).re := lt_of_not_ge fun h => h2 ⟨hy, hx, h⟩
    have hgt : ∀ t, 0 ≤ t → 1 < (g t).re := fun t ht => by
      by_contra hge
      obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc 0 t, (g s).re = 1 :=
        intermediate_value_Icc' ht hxc.continuousOn ⟨not_lt.1 hge, hx1.le⟩
      have hb0 := min_le_of_deriv_nonneg (b := 1 / 4)
        (fun r => ((hre r).sub_const 1).mul ((hre r).sub_const 1))
        (fun r _ hr => by
          simp only [Pi.mul_apply] at hr
          have := mul_nonneg (eyeSpeed_nonneg (g r))
            (neg_nonneg.2 (re_sub_one_mul_eyeSlope_nonpos (z := g r) (by nlinarith)))
          linarith) hs.1
      simp only [Pi.mul_apply, hs0, sub_self, mul_zero] at hb0
      exact hb0.not_gt (lt_min (mul_pos (by linarith) (by linarith)) (by norm_num))
    have hle : ∀ t, 0 ≤ t → (g 0).re ≤ (g t).re := fun t ht => by
      have := min_le_of_deriv_nonneg (b := (g 0).re) hre
        (fun r hr _ => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (eyeSpeed_nonneg _)
          (by linarith [eyeSlope_of_one_lt (hgt r hr), hgt r hr]))) ht
      simpa using this
    refine hgrow (fun s => (g s).re) _ (m * (((g 0).re - 1) / 2)) hre (mul_pos hm (by linarith))
      (fun t ht => ?_) fun t ht => by linarith [(hbr t ht).1]
    rw [neg_mul_eq_mul_neg]
    exact mul_le_mul (hmle t ht) (by linarith [hle t ht, eyeSlope_of_one_lt (hgt t ht)])
      (by linarith) (eyeSpeed_nonneg _)

/-- The round pair of pants, in terms of squared norms. -/
theorem mem_discWithHoles_two_normSq {z : ℂ} :
    z ∈ Manifold3.discWithHoles 2 ↔
      normSq z ≤ 9 ∧ 1 / 16 ≤ normSq z ∧ 1 / 16 ≤ normSq (z - 1) := by
  have hle : ∀ {x : ℂ} {a : ℝ}, 0 ≤ a → (‖x‖ ≤ a ↔ normSq x ≤ a ^ 2) := fun ha => by
    rw [normSq_eq_norm_sq]; exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha two_ne_zero).symm
  have hge : ∀ {x : ℂ} {a : ℝ}, 0 ≤ a → (a ≤ ‖x‖ ↔ a ^ 2 ≤ normSq x) := fun ha => by
    rw [normSq_eq_norm_sq]; exact (pow_le_pow_iff_left₀ ha (norm_nonneg _) two_ne_zero).symm
  constructor
  · rintro ⟨h3, h⟩
    refine ⟨?_, ?_, ?_⟩
    · have := (hle (a := 3) (by norm_num)).1 (by norm_num at h3 ⊢; linarith)
      norm_num at this ⊢; linarith
    · have := (hge (by norm_num)).1 (h 0 (by norm_num))
      norm_num at this ⊢; linarith
    · have := (hge (by norm_num)).1 (h 1 (by norm_num))
      norm_num at this ⊢; linarith
  · rintro ⟨a, b, c⟩
    refine ⟨?_, fun k hk => ?_⟩
    · have := (hle (x := z) (a := 3) (by norm_num)).2 (by norm_num; linarith)
      norm_num; linarith
    · rcases k with _ | _ | k
      · exact (hge (by norm_num)).2 (by norm_num at b ⊢; linarith)
      · exact (hge (by norm_num)).2 (by norm_num at c ⊢; linarith)
      · omega

/-- Along the field the side of the real axis is kept. -/
theorem sign_im_flow {g : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (eyeField (g t)) t) {z : ℂ} {T : ℝ}
    (h0 : g 0 = z) : SignType.sign z.im = SignType.sign (g T).im := by
  subst h0
  have hy : ∀ t, HasDerivAt (fun s => (g s).im) (-(eyeSpeed (g t) * (g t).im)) t :=
    fun t => (imCLM.hasFDerivAt.comp_hasDerivAt t (hg t)).congr_deriv (by simp [eyeField_im])
  have hc : Continuous fun s => (g s).im :=
    continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  -- the height vanishes at all times or at none, as its square changes at a bounded rate
  have hzero : ∀ a, (g a).im = 0 → ∀ t, (g t).im = 0 := fun a ha t => by
    have hlo : Antitone fun s => (g s).im * (g s).im :=
      antitone_of_hasDerivAt_nonpos (fun s => (hy s).mul (hy s)) fun s => by
        have := mul_nonneg (eyeSpeed_nonneg (g s)) (mul_self_nonneg (g s).im)
        simp only [Pi.zero_apply]
        linarith
    have hhi : Monotone fun s => (g s).im * (g s).im * Real.exp (2 * s) :=
      monotone_of_hasDerivAt_nonneg
        (fun s => ((hy s).mul (hy s)).mul (((hasDerivAt_id' s).const_mul 2).exp)) fun s => by
          have := mul_nonneg (mul_nonneg (sub_nonneg.2 (eyeSpeed_le_one (g s)))
            (mul_self_nonneg (g s).im)) (Real.exp_pos (2 * s)).le
          simp only [Pi.mul_apply, Pi.zero_apply]
          linarith
    refine mul_self_eq_zero.1 (le_antisymm ?_ (mul_self_nonneg _))
    rcases le_total a t with h | h
    · have := hlo h
      simp only [ha, mul_zero] at this
      exact this
    · have := hhi h
      simp only [ha, mul_zero, zero_mul] at this
      nlinarith [Real.exp_pos (2 * t)]
  rcases lt_trichotomy (g 0).im 0 with h | h | h
  · rw [sign_neg h, sign_neg]
    by_contra hT
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hc.continuousOn (s := uIcc 0 T))
      (mem_uIcc.2 (Or.inl ⟨h.le, not_lt.1 hT⟩))
    exact h.ne (hzero s hs 0)
  · rw [h, hzero 0 h T]
  · rw [sign_pos h, sign_pos]
    by_contra hT
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hc.continuousOn (s := uIcc 0 T))
      (mem_uIcc.2 (Or.inr ⟨not_lt.1 hT, h.le⟩))
    exact h.ne' (hzero s hs 0)

/-- The image under the time `T` map of the outer circle misses the segment. -/
theorem im_re_eq_zero_of_flow {g : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (eyeField (g t)) t)
    (hfix : ∀ t, eyeField (g t) = 0 → g 0 = g t) {T : ℝ} (hT : 0 ≤ T)
    (h3 : normSq (g 0) = 9) (him : (g T).im = 0) : (g T).re ∉ Icc (0 : ℝ) 1 := by
  intro hre
  have hy : ∀ t, HasDerivAt (fun s => (g s).im) (-(eyeSpeed (g t) * (g t).im)) t :=
    fun t => (imCLM.hasFDerivAt.comp_hasDerivAt t (hg t)).congr_deriv (by simp [eyeField_im])
  -- the height stays zero backwards, as its square decreases at a bounded rate
  have hy0 : ∀ t ∈ Icc 0 T, (g t).im = 0 := by
    have hd : ∀ t, HasDerivAt (fun s => (g s).im * (g s).im * Real.exp (2 * s))
        (2 * ((1 - eyeSpeed (g t)) * ((g t).im * (g t).im)) * Real.exp (2 * t)) t := fun t =>
      (((hy t).mul (hy t)).mul (((hasDerivAt_id' t).const_mul 2).exp)).congr_deriv
        (by simp only [Pi.mul_apply, mul_one]; ring)
    have hm : Monotone fun s => (g s).im * (g s).im * Real.exp (2 * s) :=
      monotone_of_hasDerivAt_nonneg hd fun t => mul_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (sub_nonneg.2 (eyeSpeed_le_one _)) (mul_self_nonneg _))) (Real.exp_pos _).le
    intro t ht
    have := hm ht.2
    simp only [him, mul_zero, zero_mul] at this
    by_contra hne
    exact this.not_gt (mul_pos (mul_self_pos.2 hne) (Real.exp_pos _))
  have hxc : Continuous fun t => (g t).re :=
    continuous_re.comp (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt)
  -- an end of the segment is a fixed point
  have hstop : ∀ c : ℝ, c = 0 ∨ c = 1 → ∀ t ∈ Icc 0 T, (g t).re = c → False :=
      fun c hc t ht e => by
    have hgt : g t = c := Complex.ext (by simp [e]) (by simp [hy0 t ht])
    have hz : eyeField (g t) = 0 := by
      rw [eyeField, eyeSpeed_eq_zero, zero_smul]
      rcases hc with rfl | rfl <;> [left; right] <;> simp [hgt]
    rw [hfix t hz, hgt] at h3
    rcases hc with rfl | rfl <;> norm_num at h3
  have h00 : (g 0).im = 0 := hy0 0 (left_mem_Icc.2 hT)
  rw [normSq_apply, h00, mul_zero, add_zero, show (9 : ℝ) = 3 * 3 by norm_num,
    mul_self_eq_mul_self_iff] at h3
  rcases h3 with h | h
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hT hxc.continuousOn
      (show (1 : ℝ) ∈ Icc (g T).re (g 0).re from ⟨hre.2, by rw [h]; norm_num⟩)
    exact hstop 1 (Or.inr rfl) t ht e
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hT hxc.continuousOn
      (show (0 : ℝ) ∈ Icc (g 0).re (g T).re from ⟨by rw [h]; norm_num, hre.1⟩)
    exact hstop 0 (Or.inl rfl) t ht e

/-- **The squeeze.**  For an open set `W` around the circles of radius `1 / 4` about `0` and `1`
and the segment between them a diffeomorphism of the plane fixes both closed discs and carries
the round pants into `W`.  The image of the outer circle misses the segment, and the two sides
of the real axis are kept; on a short radius leaving a hole the squared norm of the preimage
increases wherever it is at least `9`, and it is `9` exactly once if the end of the radius is off
`W`. -/
theorem exists_eyeSqueeze {W : Set ℂ} (hW : IsOpen W)
    (h0 : ∀ z : ℂ, normSq z = 1 / 16 → z ∈ W) (h1 : ∀ z : ℂ, normSq (z - 1) = 1 / 16 → z ∈ W)
    (hseg : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), (x : ℂ) ∈ W) :
    ∃ χ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ z, normSq z ≤ 1 / 16 ∨ normSq (z - 1) ≤ 1 / 16 → χ z = z) ∧
      χ '' Manifold3.discWithHoles 2 ⊆ W ∧
      (∀ x ∈ Icc (0 : ℝ) 1, normSq (χ.symm x) ≠ 9) ∧
      (∀ z, SignType.sign (χ.symm z).im = SignType.sign z.im) ∧
      ∀ w ∈ ({0, 1} : Set ℂ), ∀ u : ℂ, normSq u = 1 →
        (∀ r ∈ Ioc (1 / 4 : ℝ) (3 / 10), normSq (χ.symm (w + r * u)) = 9 →
          0 < deriv (fun s : ℝ => normSq (χ.symm (w + s * u))) r) ∧
        (w + (3 / 10 : ℝ) * u ∉ W → ∃! r, r ∈ Ioo (1 / 4 : ℝ) (3 / 10) ∧
          normSq (χ.symm (w + r * u)) = 9) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd, hΘfix⟩ :=
    SmoothFlow.exists_contDiff_flow contDiff_eyeField hasCompactSupport_eyeField
  have hinv : ∀ t z, Θ (-t) (Θ t z) = z := fun t z => by rw [← hΘadd, neg_add_cancel, hΘ0]
  have hinv' : ∀ t z, Θ t (Θ (-t) z) = z := fun t z => by rw [← hΘadd, add_neg_cancel, hΘ0]
  have hΘc : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t => hΘ.comp (contDiff_const.prodMk contDiff_id)
  have hfix : ∀ t z, normSq z ≤ 1 / 16 ∨ normSq (z - 1) ≤ 1 / 16 → Θ t z = z := fun t z h =>
    hΘfix t z (by rw [eyeField, eyeSpeed_eq_zero h, zero_smul])
  have hback : ∀ z t, HasDerivAt (fun s => Θ (-s) z) (-eyeField (Θ (-t) z)) t := fun z t =>
    ((hΘd (-t) z).scomp t (hasDerivAt_neg t)).congr_deriv (neg_one_smul _ _)
  -- the disc of radius three is kept, and so is the outside of the holes
  set K := Manifold3.discWithHoles 2
  have hinward : ∀ z, 9 ≤ normSq z → z.re * (eyeField z).re + z.im * (eyeField z).im ≤ 0 :=
    fun z hz => by
      rw [eyeField_re, eyeField_im]
      nlinarith [mul_nonneg (eyeSpeed_nonneg z) (sub_nonneg.2 (re_mul_eyeSlope_lt hz).le)]
  have hdisc : ∀ z t, 0 ≤ t → normSq z ≤ 9 → normSq (Θ t z) ≤ 9 := fun z t ht hz => by
    have := min_le_of_deriv_nonneg (b := -9) (fun s => (hasDerivAt_normSq (hΘd s z)).neg)
      (fun s _ hs => by
        simp only [Pi.neg_apply] at hs
        linarith [hinward (Θ s z) (by linarith)]) ht
    simp only [Pi.neg_apply, hΘ0] at this
    rw [min_eq_right (by linarith)] at this
    linarith
  have hout : ∀ z t, 1 / 16 ≤ normSq z → 1 / 16 ≤ normSq (z - 1) →
      1 / 16 ≤ normSq (Θ t z) ∧ 1 / 16 ≤ normSq (Θ t z - 1) := fun z t a b => by
    by_contra h
    have h' : normSq (Θ t z) < 1 / 16 ∨ normSq (Θ t z - 1) < 1 / 16 := by
      rcases not_and_or.1 h with h | h
      · exact Or.inl (not_le.1 h)
      · exact Or.inr (not_le.1 h)
    have e := hfix (-t) (Θ t z) (h'.imp le_of_lt le_of_lt)
    rw [hinv] at e
    rw [← e] at h'
    rcases h' with h' | h' <;> linarith
  have hKinv : ∀ t, 0 ≤ t → Θ t '' K ⊆ K := fun t ht => by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, b, c⟩ := mem_discWithHoles_two_normSq.1 hz
    exact mem_discWithHoles_two_normSq.2 ⟨hdisc z t ht a, hout z t b c⟩
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ fun z hz => ?_
    · have : K = {z | normSq z ≤ 9} ∩ ({z | 1 / 16 ≤ normSq z} ∩
          {z | 1 / 16 ≤ normSq (z - 1)}) := Set.ext fun z => mem_discWithHoles_two_normSq
      rw [this]
      exact (isClosed_le continuous_normSq continuous_const).inter
        ((isClosed_le continuous_const continuous_normSq).inter (isClosed_le continuous_const
          (continuous_normSq.comp (continuous_id.sub continuous_const))))
    · have := (mem_discWithHoles_two_normSq.1 hz).1
      rw [normSq_eq_norm_sq] at this
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg z]
  -- the time of the squeeze
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Θ n '' K ⊆ W := by
    have hcomp : ∀ n : ℕ, IsCompact (Θ n '' K) := fun n => hK.image (hΘc n).continuous
    have hanti : Antitone fun n : ℕ => Θ n '' K := antitone_nat_of_succ_le fun n => by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Θ 1 z, hKinv 1 zero_le_one ⟨z, hz, rfl⟩, by rw [← hΘadd, Nat.cast_succ]⟩
    refine exists_subset_nhds_of_isCompact hanti.directed_ge hcomp fun z hz => ?_
    have hz' : ∀ n : ℕ, z ∈ Θ n '' K := fun n => mem_iInter.1 hz n
    have hzK : z ∈ K := hKinv 0 le_rfl (by simpa using hz' 0)
    obtain ⟨-, b, c⟩ := mem_discWithHoles_two_normSq.1 hzK
    refine hW.mem_nhds ?_
    rcases mem_eyeglass_of_bounded (g := fun t => Θ (-t) z) (hback z) (fun t ht => by
        obtain ⟨n, hn⟩ := exists_nat_ge t
        obtain ⟨y, hy, rfl⟩ := hz' n
        rw [← hΘadd]
        exact hdisc y _ (by linarith) (mem_discWithHoles_two_normSq.1 hy).1) with h | h | ⟨hi, hr⟩
    · rw [neg_zero, hΘ0] at h; exact h0 z (le_antisymm h b)
    · rw [neg_zero, hΘ0] at h; exact h1 z (le_antisymm h c)
    · rw [neg_zero, hΘ0] at hi hr
      have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hi])
      rw [normSq_apply, hi] at b
      rw [normSq_apply, sub_re, sub_im, hi] at c
      simp only [one_re, one_im, sub_zero, mul_zero, add_zero] at b c
      rw [ez]
      exact hseg _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  set χ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := ⟨Θ n, Θ (-n), hinv n, hinv' n⟩
      contMDiff_toFun := (hΘc n).contMDiff
      contMDiff_invFun := (hΘc (-n)).contMDiff } with hχ
  have hχs : ∀ z, χ.symm z = Θ (-n) z := fun z => rfl
  refine ⟨χ, fun z hz => hfix n z hz, hn, fun x hx hx9 => ?_, fun z => ?_, fun w hw u hu => ?_⟩
  · rw [hχs] at hx9
    have e : Θ (n : ℝ) (Θ (-n) x) = x := hinv' n x
    refine im_re_eq_zero_of_flow (g := fun t => Θ t (Θ (-n) x)) (T := n) (fun t => hΘd t _)
      (fun t ht => ?_) n.cast_nonneg (by rwa [hΘ0]) (by rw [e, ofReal_im]) (by rwa [e, ofReal_re])
    show Θ 0 (Θ (-n) x) = Θ t (Θ (-n) x)
    have := hΘfix (-t) _ ht
    rw [hinv] at this
    rw [hΘ0]; exact this
  · rw [hχs]
    conv_rhs => rw [← hinv' n z]
    exact sign_im_flow (fun t => hΘd t _) (hΘ0 _)
  simp only [hχs]
  have hur : ∀ {r : ℝ}, normSq (r * u) = r ^ 2 := fun {r} => by
    rw [map_mul, normSq_ofReal, hu, mul_one, sq]
  -- on a radius the field is radial
  have hfield : ∀ r : ℝ, r ∈ Ioc (1 / 4 : ℝ) (3 / 10) →
      0 < eyeSpeed (w + r * u) ∧ eyeField (w + r * u) = -(eyeSpeed (w + r * u) * r) • u := by
    intro r hr
    have hrr : normSq ((r : ℂ) * u) ≤ 9 / 100 := by rw [hur]; nlinarith [hr.1, hr.2]
    have hrl : 1 / 16 < normSq ((r : ℂ) * u) := by rw [hur]; nlinarith [hr.1, hr.2]
    have hre : ((r : ℂ) * u).re ^ 2 ≤ 9 / 100 := (normSq_ge_re_sq _).trans hrr
    have hb : -(3 / 10) ≤ ((r : ℂ) * u).re ∧ ((r : ℂ) * u).re ≤ 3 / 10 := by
      constructor <;> nlinarith
    have key : ∀ p, eyeDirection p = -((r : ℂ) * u) →
        eyeField p = -(eyeSpeed p * r) • u := fun p hp => by
      rw [eyeField, hp, real_smul, real_smul]; push_cast; ring
    rcases hw with rfl | rfl
    · rw [zero_add]
      refine ⟨eyeSpeed_pos (by linarith) hrl ?_, key _ (eyeDirection_near_zero hrr)⟩
      have := normSq_ge_re_sq ((r : ℂ) * u - 1)
      simp only [sub_re, one_re] at this
      nlinarith
    · refine ⟨eyeSpeed_pos ?_ ?_ (by rwa [add_sub_cancel_left]), key _ ?_⟩
      · have h2 : normSq (1 + (r : ℂ) * u) = 1 + 2 * ((r : ℂ) * u).re + normSq ((r : ℂ) * u) := by
          simp only [normSq_apply, add_re, add_im, one_re, one_im]; ring
        rw [h2]; linarith
      · have := normSq_ge_re_sq (1 + (r : ℂ) * u)
        simp only [add_re, one_re] at this
        nlinarith
      · rw [eyeDirection_near_one (by rwa [add_sub_cancel_left]), add_sub_cancel_left]
  set N : ℝ → ℝ := fun s => normSq (Θ (-n) (w + s * u))
  -- a derivative along the radius
  have hN : ∀ r ∈ Ioc (1 / 4 : ℝ) (3 / 10), HasDerivAt N (-(2 *
      ((Θ (-n) (w + r * u)).re * (eyeField (Θ (-n) (w + r * u))).re +
        (Θ (-n) (w + r * u)).im * (eyeField (Θ (-n) (w + r * u))).im)) /
      (eyeSpeed (w + r * u) * r)) r := by
    intro r hr
    obtain ⟨hs, hf⟩ := hfield r hr
    set p := w + (r : ℂ) * u with hp
    have hL : HasFDerivAt (Θ (-n)) (fderiv ℝ (Θ (-n)) p) p :=
      ((hΘc (-n)).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) p).hasFDerivAt
    have hflow : fderiv ℝ (Θ (-n)) p (eyeField p) = eyeField (Θ (-n) p) := by
      have a := (hΘd 0 p).congr_deriv (congrArg eyeField (hΘ0 p))
      have b : HasDerivAt (fun t => Θ (-(n : ℝ)) (Θ t p)) (fderiv ℝ (Θ (-n)) p (eyeField p)) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := Θ (-n)) 0 (by rwa [hΘ0]) a
      have c : HasDerivAt (fun t => Θ (-(n : ℝ)) (Θ t p)) (eyeField (Θ (-n) p)) 0 := by
        have e : (fun t => Θ (-(n : ℝ)) (Θ t p)) = fun t => Θ t (Θ (-n) p) :=
          funext fun t => by rw [← hΘadd, ← hΘadd, add_comm]
        rw [e]
        exact (hΘd 0 _).congr_deriv (congrArg eyeField (hΘ0 _))
      exact b.unique c
    have hline : HasDerivAt (fun s : ℝ => w + (s : ℂ) * u) u r :=
      (((ofRealCLM.hasDerivAt (x := r)).mul_const u).const_add w).congr_deriv (by simp)
    refine (hasDerivAt_normSq (hL.comp_hasDerivAt r hline)).congr_deriv ?_
    simp only [Function.comp_apply, ← hp]
    rw [← hflow, hf, map_smul, smul_re, smul_im, smul_eq_mul, smul_eq_mul]
    have := hs.ne'
    have : r ≠ 0 := by linarith [hr.1]
    field_simp
    ring
  have hpos : ∀ r ∈ Ioc (1 / 4 : ℝ) (3 / 10), N r = 9 → 0 < deriv N r := fun r hr h => by
    rw [(hN r hr).deriv]
    refine div_pos ?_ (mul_pos (hfield r hr).1 (by linarith [hr.1]))
    set y := Θ (-n) (w + r * u)
    change normSq y = 9 at h
    have hy : 0 < eyeSpeed y := by
      refine eyeSpeed_pos (by linarith) (by linarith) ?_
      rw [normSq_apply] at h
      have hx : y.re ≤ 3 := by nlinarith
      rw [normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]
      nlinarith
    have := mul_pos hy (sub_pos.2 (re_mul_eyeSlope_lt h.ge))
    rw [eyeField_re, eyeField_im]
    nlinarith
  refine ⟨hpos, fun hend => ?_⟩
  have hNc : Continuous N := continuous_normSq.comp ((hΘc (-n)).continuous.comp
    (continuous_const.add (continuous_ofReal.mul continuous_const)))
  have ha : N (1 / 4) < 9 := by
    have hq : normSq (((1 / 4 : ℝ) : ℂ) * u) = 1 / 16 := by rw [hur]; norm_num
    have hq' : (((1 / 4 : ℝ) : ℂ) * u).re ≤ 1 := by
      nlinarith [normSq_ge_re_sq (((1 / 4 : ℝ) : ℂ) * u)]
    show normSq (Θ (-n) _) < 9
    rcases hw with rfl | rfl
    · rw [zero_add, hfix (-n) _ (Or.inl hq.le), hq]; norm_num
    · rw [hfix (-n) _ (Or.inr (by rw [add_sub_cancel_left]; exact hq.le)), normSq_apply, add_re,
        add_im, one_re, one_im]
      rw [normSq_apply] at hq
      nlinarith
  have hb : 9 < N (3 / 10) := by
    refine lt_of_not_ge fun hle =>
      hend (hn ⟨_, mem_discWithHoles_two_normSq.2 ⟨hle, ?_⟩, hinv' n _⟩)
    have hq : normSq (((3 / 10 : ℝ) : ℂ) * u) = 9 / 100 := by rw [hur]; norm_num
    have hq' := normSq_ge_re_sq (((3 / 10 : ℝ) : ℂ) * u)
    refine hout _ _ ?_ ?_ <;> rcases hw with rfl | rfl <;>
      simp only [zero_add, add_sub_cancel_left, normSq_apply, sub_re, sub_im, add_re, add_im,
        one_re, one_im] at hq hq' ⊢ <;> nlinarith
  obtain ⟨r₀, hr₀, e₀⟩ := intermediate_value_Ioo (by norm_num) hNc.continuousOn ⟨ha, hb⟩
  refine ⟨r₀, ⟨hr₀, e₀⟩, ?_⟩
  -- two crossings in the same direction
  have huniq : ∀ a b, a ∈ Ioo (1 / 4 : ℝ) (3 / 10) → b ∈ Ioo (1 / 4 : ℝ) (3 / 10) → N a = 9 →
      N b = 9 → ¬a < b := fun a b hra hrb hNa hNb hab => by
    have hsub : ∀ x ∈ Icc a b, x ∈ Ioc (1 / 4 : ℝ) (3 / 10) := fun x hx =>
      ⟨hra.1.trans_le hx.1, hx.2.trans hrb.2.le⟩
    have hge : Icc a b ⊆ {x | 9 ≤ N x} := by
      refine ((isClosed_le continuous_const hNc).inter isClosed_Icc).Icc_subset_of_forall_exists_gt
        (show a ∈ {x | 9 ≤ N x} from hNa.ge) fun x hx y hy => ?_
      have hxI := hsub x (Ico_subset_Icc_self hx.2)
      rcases (show 9 ≤ N x from hx.1).eq_or_lt with e | e
      · have hd := hN x hxI
        have hp : 0 < deriv N x := hpos x hxI e.symm
        rw [hd.deriv] at hp
        have hev : ∀ᶠ q in 𝓝[>] x, 0 < slope N x q :=
          ((hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt hp).filter_mono
            (nhdsWithin_mono x fun y (hy : x < y) => hy.ne')
        obtain ⟨q, hq, hqy⟩ := ((hev.and (Ioo_mem_nhdsGT hy)).exists)
        refine ⟨q, ?_, hqy.1, hqy.2.le⟩
        rw [slope_def_field, lt_div_iff₀ (by linarith [hqy.1]), zero_mul, sub_pos, ← e] at hq
        exact hq.le
      · obtain ⟨q, hq, hqy⟩ := ((hNc.continuousAt.eventually_const_lt e).filter_mono
          nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hy)).exists
        exact ⟨q, hq.le, hqy.1, hqy.2.le⟩
    have hmono : MonotoneOn N (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hNc.continuousOn
        (fun x hx => (hN x (hsub x (interior_subset hx))).hasDerivWithinAt) fun x hx => ?_
      have hxI := hsub x (interior_subset hx)
      exact div_nonneg (by linarith [hinward _ (hge (interior_subset hx))])
        (mul_nonneg (hfield x hxI).1.le (by linarith [hxI.1]))
    have hev : N =ᶠ[𝓝[Ici a] a] fun _ => (9 : ℝ) := by
      filter_upwards [Icc_mem_nhdsGE hab] with x hx
      exact le_antisymm (hNb ▸ hmono hx (right_mem_Icc.2 hab.le) hx.2) (hge hx)
    have h0 : HasDerivWithinAt N 0 (Ici a) a :=
      (hasDerivWithinAt_const a (Ici a) (9 : ℝ)).congr_of_eventuallyEq hev hNa
    have hp : 0 < deriv N a := hpos a (Ioo_subset_Ioc_self hra) hNa
    have hd := (hN a (Ioo_subset_Ioc_self hra))
    rw [hd.deriv, (uniqueDiffWithinAt_Ici a).eq_deriv _ hd.hasDerivWithinAt h0] at hp
    exact lt_irrefl 0 hp
  rintro r ⟨hr, e⟩
  exact le_antisymm (not_lt.1 (huniq r₀ r hr₀ hr e₀ e)) (not_lt.1 (huniq r r₀ hr hr₀ e e₀))

end FloerAnalysis.BP

end
