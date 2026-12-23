/-
Holomorphic maps of a strip that are nearly real at one end.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Canon.Lemmas.FloerAnalysis.NearbyStrips.VerticalLines

/-!
# Strips with a real end

A holomorphic map of a strip to a complex vector space is controlled, in the mean square, by its
values over one end and its imaginary parts over the other end.

## Main results

* `FloerAnalysis.NearbyStrips.exists_cutoff`: cut-off functions near every time.
* `FloerAnalysis.NearbyStrips.integral_le_of_real_end`: the bound.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- Products with a function of compact support are integrable. -/
theorem integrable_sq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : ℝ → ℝ}
    {F : ℝ → E} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hF : ∀ t ∈ tsupport χ, ContinuousAt F t) : Integrable fun t => χ t ^ 2 • F t := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun t => ?_)
    (hχc.mono fun t ht h => ht (by simp [h]))
  by_cases ht : t ∈ tsupport χ
  · exact (hχ.continuousAt.pow 2).smul (hF t ht)
  · have h1 : (fun t => χ t ^ 2 • F t) =ᶠ[𝓝 t] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 ht).mono fun x hx => by simp [hx]
    exact h1.continuousAt

/-- An integral of a function that is zero off the support of `χ`. -/
private theorem integral_le_of_tsupport {χ f G : ℝ → ℝ} {T T' : ℝ} (hT : T ≤ T')
    (hχ : tsupport χ ⊆ Ioc T T') (hG : IntervalIntegrable G volume T T')
    (hG0 : ∀ t ∈ Ioc T T', 0 ≤ G t) (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t ∈ tsupport χ, f t ≤ G t)
    (h2 : ∀ t ∉ tsupport χ, f t = 0) : ∫ t, f t ≤ ∫ t in T..T', G t := by
  rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
  refine integral_mono_of_nonneg (.of_forall h0)
    ((integrable_indicator_iff measurableSet_Ioc).2 hG.1) (.of_forall fun t => ?_)
  by_cases ht : t ∈ tsupport χ
  · simp only [indicator_of_mem (hχ ht), h1 t ht]
  · simp only [h2 t ht]
    exact indicator_nonneg hG0 t

/-- The vertical lines are continuous. -/
theorem continuous_line (s : ℝ) : Continuous fun t : ℝ => (⟨s, t⟩ : ℂ) :=
  equivRealProdCLM.symm.continuous.comp (Continuous.prodMk_right s)

/-- The ends of an interval. -/
private theorem mem_ends {a b e e' : ℝ} (hab : a ≤ b) (he : e = a ∧ e' = b ∨ e = b ∧ e' = a) :
    e ∈ Icc a b ∧ e' ∈ Icc a b := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨left_mem_Icc.2 hab, right_mem_Icc.2 hab⟩, ⟨right_mem_Icc.2 hab, left_mem_Icc.2 hab⟩]

/-- The mean square of a holomorphic function over the two ends of a strip. -/
private theorem integral_edge_le {h : ℂ → ℂ} {χ : ℝ → ℝ} {a b e e' : ℝ} (hab : a ≤ b)
    (he : e = a ∧ e' = b ∨ e = b ∧ e' = a) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → AnalyticAt ℂ h z) :
    ∫ t, χ t ^ 2 * ‖h ⟨e, t⟩‖ ^ 2 ≤ (∫ t, χ t ^ 2 * ‖h ⟨e', t⟩‖ ^ 2) +
      2 * (∫ t, χ t ^ 2 * (h ⟨e, t⟩).im ^ 2) +
        2 * ∫ s in a..b, ∫ t, |χ t * deriv χ t| * ‖h ⟨s, t⟩‖ ^ 2 := by
  have hc (t : ℝ) (ht : t ∈ tsupport χ) : ContinuousAt (fun t : ℝ => h ⟨e, t⟩) t :=
    (hh ⟨e, t⟩ (mem_ends hab he).1 ht).continuousAt.comp (f := fun t : ℝ => (⟨e, t⟩ : ℂ))
      (continuous_line e).continuousAt
  have h1 : Integrable fun t => (χ t : ℂ) ^ 2 * h ⟨e, t⟩ ^ 2 :=
    (integrable_sq_smul hχ.continuous hχc fun t ht => (hc t ht).pow 2).congr
      (.of_forall fun t => by simp [real_smul])
  have h2 : Integrable fun t => χ t ^ 2 * (h ⟨e, t⟩).im ^ 2 :=
    integrable_sq_smul hχ.continuous hχc fun t ht =>
      (continuous_im.continuousAt.comp (hc t ht)).pow 2
  have h3 : ∫ t, χ t ^ 2 * ‖h ⟨e, t⟩‖ ^ 2 =
      (∫ t, (χ t : ℂ) ^ 2 * h ⟨e, t⟩ ^ 2).re + 2 * ∫ t, χ t ^ 2 * (h ⟨e, t⟩).im ^ 2 := by
    rw [← integral_const_mul, ← reCLM_apply, ← reCLM.integral_comp_comm h1,
      ← integral_add (reCLM.integrable_comp h1) (h2.const_mul 2)]
    congr 1 with t
    rw [← normSq_eq_norm_sq, normSq_apply, reCLM_apply, ← ofReal_pow, re_ofReal_mul, sq (h _),
      mul_re]
    ring
  have h4 : ‖∫ t, (χ t : ℂ) ^ 2 * h ⟨e', t⟩ ^ 2‖ ≤ ∫ t, χ t ^ 2 * ‖h ⟨e', t⟩‖ ^ 2 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with t
    rw [norm_mul, norm_pow, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have h5 : ‖(∫ t, (χ t : ℂ) ^ 2 * h ⟨e, t⟩ ^ 2) - ∫ t, (χ t : ℂ) ^ 2 * h ⟨e', t⟩ ^ 2‖ ≤
      2 * ∫ s in a..b, ∫ t, |χ t * deriv χ t| * ‖h ⟨s, t⟩‖ ^ 2 := by
    have h6 := norm_integral_sq_sub_le hab hχ hχc hh
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [norm_sub_rev]
    · exact h6
  rw [h3]
  linarith [re_le_norm (∫ t, (χ t : ℂ) ^ 2 * h ⟨e, t⟩ ^ 2), norm_sub_norm_le
    (∫ t, (χ t : ℂ) ^ 2 * h ⟨e, t⟩ ^ 2) (∫ t, (χ t : ℂ) ^ 2 * h ⟨e', t⟩ ^ 2)]

variable {g : ℕ} {h : ℂ → Fin g → ℂ} {N : ℂ → ℝ} {χ w : ℝ → ℝ} {a b T T' K M : ℝ}

/-- The integral of a component with a weight over a line. -/
private theorem integral_weight_le (hT : T ≤ T') (hχT : tsupport χ ⊆ Ioc T T')
    (hw : ∀ t, |w t| ≤ M) (hw0 : ∀ t ∉ tsupport χ, w t = 0) {s : ℝ}
    (hN : Continuous fun t => N ⟨s, t⟩) (hN0 : ∀ z, 0 ≤ N z) (hK : 0 ≤ K)
    (hh : ∀ t ∈ tsupport χ, ‖h ⟨s, t⟩‖ ^ 2 ≤ K * N ⟨s, t⟩) (k : Fin g) :
    ∫ t, |w t| * ‖h ⟨s, t⟩ k‖ ^ 2 ≤ M * K * ∫ t in T..T', N ⟨s, t⟩ := by
  have hM : 0 ≤ M := (abs_nonneg (w 0)).trans (hw 0)
  rw [← intervalIntegral.integral_const_mul]
  refine integral_le_of_tsupport hT hχT ?_ (fun t _ => by have := hN0 ⟨s, t⟩; positivity)
    (fun t => by positivity) (fun t ht => ?_) (fun t ht => by simp [hw0 t ht])
  · exact (hN.const_mul _).intervalIntegrable _ _
  · rw [mul_assoc]
    exact mul_le_mul (hw t) ((pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ k) 2).trans
      (hh t ht)) (by positivity) hM

/-- The integral of a component with a weight over a strip. -/
private theorem integral_integral_weight_le (hab : a ≤ b) (hT : T ≤ T')
    (hχT : tsupport χ ⊆ Ioc T T') (hw : ∀ t, |w t| ≤ M) (hw0 : ∀ t ∉ tsupport χ, w t = 0)
    (hN : ContinuousOn N {z | z.re ∈ Icc a b}) (hN0 : ∀ z, 0 ≤ N z) (hK : 0 ≤ K)
    (hh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → ‖h z‖ ^ 2 ≤ K * N z) (k : Fin g) :
    ∫ s in a..b, ∫ t, |w t| * ‖h ⟨s, t⟩ k‖ ^ 2 ≤
      M * K * ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩ := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  refine integral_mono_of_nonneg (.of_forall fun s => integral_nonneg fun t => by positivity)
    (.const_mul ?_ _) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      integral_weight_le hT hχT hw hw0 (hN.comp_continuous (continuous_line s) fun _ =>
        Ioc_subset_Icc_self hs) hN0 hK (fun t => hh ⟨s, t⟩ (Ioc_subset_Icc_self hs)) k)
  have h1 : IntegrableOn (fun p : ℝ × ℝ => N ⟨p.1, p.2⟩) (Icc a b ×ˢ Icc T T') :=
    (hN.comp equivRealProdCLM.symm.continuous.continuousOn fun p hp => hp.1).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have h2 := h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  simpa only [intervalIntegral.integral_of_le hT] using h2.integral_prod_left

/-- The sum of the mean squares of the components over a line. -/
private def lineSum (χ : ℝ → ℝ) (h : ℂ → Fin g → ℂ) (s : ℝ) : ℝ :=
  ∑ k, ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩ k‖ ^ 2

/-- The mean square over a line and the sum over the components. -/
private theorem integral_le_lineSum (hχ : Continuous χ) (hχc : HasCompactSupport χ) {s : ℝ}
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (hK : 0 ≤ K)
    (hh : ∀ t ∈ tsupport χ, ∀ k, ContinuousAt (fun t : ℝ => h ⟨s, t⟩ k) t)
    (hN : ∀ t ∈ tsupport χ, f t ≤ K * ‖h ⟨s, t⟩‖ ^ 2) :
    ∫ t, χ t ^ 2 * f t ≤ K * lineSum χ h s := by
  have h1 (k : Fin g) : Integrable fun t => χ t ^ 2 * ‖h ⟨s, t⟩ k‖ ^ 2 :=
    integrable_sq_smul hχ hχc fun t ht => ((hh t ht k).norm.pow 2)
  rw [lineSum, ← integral_finsetSum _ fun k _ => h1 k, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (sq_nonneg _) (hf t))
    ((integrable_finsetSum _ fun k _ => h1 k).const_mul K) (.of_forall fun t => ?_)
  by_cases ht : t ∈ tsupport χ
  · beta_reduce
    rw [← Finset.mul_sum, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((hN t ht).trans (mul_le_mul_of_nonneg_left ?_ hK))
      (sq_nonneg _)
    have h0 : 0 ≤ ∑ k, ‖h ⟨s, t⟩ k‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖h ⟨s, t⟩ i‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))) 2
  · simp [image_eq_zero_of_notMem_tsupport ht]

section Line

variable {e e' η : ℝ} {I : ℝ → ℝ} (hab : a ≤ b) (hT : T ≤ T')
  (he : e = a ∧ e' = b ∨ e = b ∧ e' = a) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχT : tsupport χ ⊆ Ioc T T') (hχ1 : ∀ t, |χ t ^ 2| ≤ 1) (hM : ∀ t, |χ t * deriv χ t| ≤ M)
  (hh : ∀ k, ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → AnalyticAt ℂ (fun z => h z k) z)
  (hN : ContinuousOn N {z | z.re ∈ Icc a b}) (hN0 : ∀ z, 0 ≤ N z) (hK : 0 ≤ K)
  (hhN : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → ‖h z‖ ^ 2 ≤ K * N z)
  (hNh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → N z ≤ K * ‖h z‖ ^ 2)
  (hI : Continuous I) (hI0 : ∀ t, 0 ≤ I t) (hη : 0 ≤ η) (hηK : 4 * g * η * K ≤ 1)
  (him : ∀ t ∈ tsupport χ, ∀ k, (h ⟨e, t⟩ k).im ^ 2 ≤ K * I t + η * N ⟨e, t⟩)

include hab hT he hχ hχc hχT hχ1 hh hN hN0 hK hNh hI hI0 hη him in
/-- The imaginary part of a component at an end. -/
private theorem integral_im_le (k : Fin g) : ∫ t, χ t ^ 2 * (h ⟨e, t⟩ k).im ^ 2 ≤
    K * (∫ t in T..T', I t) + η * (K * lineSum χ h e) := by
  have h1 := (mem_ends hab he).1
  have h2 : Integrable fun t => χ t ^ 2 * I t :=
    integrable_sq_smul hχ.continuous hχc fun t _ => hI.continuousAt
  have h3 : Integrable fun t => χ t ^ 2 * N ⟨e, t⟩ :=
    integrable_sq_smul hχ.continuous hχc fun t _ =>
      (hN.comp_continuous (continuous_line e) fun _ => h1).continuousAt
  have h4 : ∫ t, χ t ^ 2 * (h ⟨e, t⟩ k).im ^ 2 ≤
      K * (∫ t, χ t ^ 2 * I t) + η * ∫ t, χ t ^ 2 * N ⟨e, t⟩ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h2.const_mul _)
      (h3.const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun t => by positivity)
      ((h2.const_mul _).add (h3.const_mul _)) (.of_forall fun t => ?_)
    by_cases ht : t ∈ tsupport χ
    · have := mul_le_mul_of_nonneg_left (him t ht k) (sq_nonneg (χ t))
      beta_reduce
      linarith
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have h5 : ∫ t, χ t ^ 2 * I t ≤ ∫ t in T..T', I t :=
    integral_le_of_tsupport hT hχT (hI.intervalIntegrable _ _) (fun t _ => hI0 t)
      (fun t => mul_nonneg (sq_nonneg _) (hI0 t))
      (fun t _ => mul_le_of_le_one_left (hI0 t) ((le_abs_self _).trans (hχ1 t)))
      fun t ht => by simp [image_eq_zero_of_notMem_tsupport ht]
  have h6 : ∫ t, χ t ^ 2 * N ⟨e, t⟩ ≤ K * lineSum χ h e :=
    integral_le_lineSum hχ.continuous hχc (fun t => hN0 _) hK (fun t ht k =>
      (hh k ⟨e, t⟩ h1 ht).continuousAt.comp (f := fun t : ℝ => (⟨e, t⟩ : ℂ))
        (continuous_line e).continuousAt) fun t ht => hNh _ h1 ht
  linarith [mul_le_mul_of_nonneg_left h5 hK, mul_le_mul_of_nonneg_left h6 hη]

include hab hT he hχ hχc hχT hχ1 hM hh hN hN0 hK hhN hNh hI hI0 hη hηK him in
/-- The sum over an end at which the imaginary parts are small. -/
private theorem lineSum_le : lineSum χ h e ≤ 2 * g * K * ((∫ t in T..T', N ⟨e', t⟩) +
    2 * (∫ t in T..T', I t) + 2 * M * ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩) := by
  have h1 (k : Fin g) : ∫ t, χ t ^ 2 * ‖h ⟨e, t⟩ k‖ ^ 2 ≤ K * (∫ t in T..T', N ⟨e', t⟩) +
      2 * (K * (∫ t in T..T', I t) + η * (K * lineSum χ h e)) +
        2 * (M * K * ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩) := by
    have h2 := integral_edge_le hab he hχ hχc (hh k)
    have h3 := integral_weight_le hT hχT hχ1 (fun t ht => by
      simp [image_eq_zero_of_notMem_tsupport ht]) (hN.comp_continuous (continuous_line e') fun _ =>
      (mem_ends hab he).2) hN0 hK (fun t => hhN ⟨e', t⟩ (mem_ends hab he).2) k
    have h4 := integral_integral_weight_le hab hT hχT hM (fun t ht => by
      simp [image_eq_zero_of_notMem_tsupport ht]) hN hN0 hK hhN k
    have h5 := integral_im_le hab hT he hχ hχc hχT hχ1 hh hN hN0 hK hNh hI hI0 hη him k
    simp only [abs_sq, one_mul] at h3
    linarith
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← lineSum] at h2
  have h3 : 0 ≤ lineSum χ h e := Finset.sum_nonneg fun k _ => integral_nonneg fun t => by positivity
  linarith [mul_le_mul_of_nonneg_right hηK h3]

include hab hT he hχ hχc hχT hχ1 hM hh hN hN0 hK hhN hNh hI hI0 hη hηK him in
/-- The mean square over the lines of a strip, near an end at which the imaginary parts are
small. -/
theorem integral_le_of_real_end (hb : b - a ≤ 1)
    (hM' : ∀ t, |deriv (deriv fun t => χ t ^ 2) t| ≤ M) {s : ℝ} (hs : s ∈ Icc a b) :
    ∫ t, χ t ^ 2 * N ⟨s, t⟩ ≤ 5 * g * K ^ 2 * (M + 1) * ((∫ t in T..T', N ⟨e', t⟩ + I t) +
      ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩) := by
  have hX : 0 ≤ ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩ :=
    intervalIntegral.integral_nonneg hab fun s _ => intervalIntegral.integral_nonneg hT fun t _ =>
      hN0 _
  have hY : 0 ≤ ∫ t in T..T', N ⟨e', t⟩ := intervalIntegral.integral_nonneg hT fun t _ => hN0 _
  have hJ : 0 ≤ ∫ t in T..T', I t := intervalIntegral.integral_nonneg hT fun t _ => hI0 t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h0 (k : Fin g) : ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩ k‖ ^ 2 ≤ (∫ t, χ t ^ 2 * ‖h ⟨e, t⟩ k‖ ^ 2) +
      (K * (∫ t in T..T', N ⟨e', t⟩) + M * K * ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩) := by
    have h2 := integral_norm_sq_le hχ hχc (hh k) hs
    have h3 := integral_weight_le hT hχT hχ1 (fun t ht => by
      simp [image_eq_zero_of_notMem_tsupport ht]) (hN.comp_continuous (continuous_line e') fun _ =>
      (mem_ends hab he).2) hN0 hK (fun t => hhN ⟨e', t⟩ (mem_ends hab he).2) k
    have h4 := integral_integral_weight_le hab hT hχT hM' (fun t ht => ?_) hN hN0 hK hhN k
    · simp only [abs_sq, one_mul] at h3
      have h5 (s : ℝ) : 0 ≤ ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩ k‖ ^ 2 :=
        integral_nonneg fun t => by positivity
      have h6 : max (∫ t, χ t ^ 2 * ‖h ⟨a, t⟩ k‖ ^ 2) (∫ t, χ t ^ 2 * ‖h ⟨b, t⟩ k‖ ^ 2) ≤
          (∫ t, χ t ^ 2 * ‖h ⟨e, t⟩ k‖ ^ 2) + ∫ t, χ t ^ 2 * ‖h ⟨e', t⟩ k‖ ^ 2 := by
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [max_le (by linarith [h5 e']) (by linarith [h5 e]),
          max_le (by linarith [h5 e]) (by linarith [h5 e'])]
      have h7 : 0 ≤ ∫ s in a..b, ∫ t, |deriv (deriv fun t => χ t ^ 2) t| * ‖h ⟨s, t⟩ k‖ ^ 2 :=
        intervalIntegral.integral_nonneg hab fun s _ => integral_nonneg fun t => by positivity
      linarith [mul_le_mul_of_nonneg_right hb h7]
    · have h5 : (fun t => χ t ^ 2) =ᶠ[𝓝 t] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 ht).mono fun x hx => by simp [hx]
      rw [h5.deriv.deriv_eq]
      simp
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h0 k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← lineSum, ← lineSum] at h1
  have h2 := lineSum_le hab hT he hχ hχc hχT hχ1 hM hh hN hN0 hK hhN hNh hI hI0 hη hηK him
  have h3 : ∫ t, χ t ^ 2 * N ⟨s, t⟩ ≤ K * lineSum χ h s :=
    integral_le_lineSum hχ.continuous hχc (fun t => hN0 _) hK (fun t ht k =>
      (hh k ⟨s, t⟩ hs ht).continuousAt.comp (f := fun t : ℝ => (⟨s, t⟩ : ℂ))
        (continuous_line s).continuousAt) fun t ht => hNh _ hs ht
  have h4 : Continuous fun t => N ⟨e', t⟩ :=
    hN.comp_continuous (continuous_line e') fun _ => (mem_ends hab he).2
  rw [intervalIntegral.integral_add (h4.intervalIntegrable _ _) (hI.intervalIntegrable _ _)]
  generalize ∫ s in a..b, ∫ t in T..T', N ⟨s, t⟩ = X at *
  generalize ∫ t in T..T', N ⟨e', t⟩ = Y at *
  generalize ∫ t in T..T', I t = J at *
  refine h3.trans ((mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) hK).trans ?_)
  have h5 : 0 ≤ g * K ^ 2 * (M * (5 * Y + 5 * J) + J + 2 * Y + 5 * X) := by positivity
  linarith

end Line

/-- Cut-off functions near every time, with bounds that do not depend on the time. -/
theorem exists_cutoff {κ : ℝ} (hκ : 0 < κ) : ∃ M, ∀ c, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ Icc (c - 2 * κ) (c + 2 * κ) ∧
    (∀ t ∈ Icc (c - κ) (c + κ), χ t = 1) ∧ (∀ t, |χ t ^ 2| ≤ 1) ∧
    (∀ t, |χ t * deriv χ t| ≤ M) ∧ ∀ t, |deriv (deriv fun t => χ t ^ 2) t| ≤ M := by
  let f : ContDiffBump (0 : ℝ) := ⟨κ, 2 * κ, hκ, by linarith⟩
  have h1 : ContDiff ℝ ∞ f := f.contDiff
  have h2 : HasCompactSupport fun t => f t ^ 2 :=
    f.hasCompactSupport.comp_left (g := fun x => x ^ 2) (zero_pow two_ne_zero)
  obtain ⟨M₁, hM₁⟩ := (h1.continuous.mul (h1.continuous_deriv (by simp))
    ).bounded_above_of_compact_support f.hasCompactSupport.mul_right
  obtain ⟨M₂, hM₂⟩ := ((h1.pow 2).iterate_deriv 2).continuous.bounded_above_of_compact_support
    h2.deriv.deriv
  refine ⟨max M₁ M₂, fun c => ⟨fun t => f (t - c), h1.comp (contDiff_id.sub contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c), ?_, fun t ht => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_⟩⟩
  · have h3 := tsupport_comp_eq_preimage f (Homeomorph.subRight c)
    rw [f.tsupport_eq, Real.closedBall_eq_Icc] at h3
    refine h3.trans_subset fun t (ht : t - c ∈ Icc (0 - 2 * κ) (0 + 2 * κ)) => ?_
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine f.one_of_mem_closedBall ?_
    rw [Real.closedBall_eq_Icc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [abs_sq]
    exact pow_le_one₀ f.nonneg f.le_one
  · rw [deriv_comp_sub_const]
    exact (hM₁ _).trans (le_max_left _ _)
  · have h3 : (deriv fun t => f (t - c) ^ 2) = fun t => deriv (fun t => f t ^ 2) (t - c) :=
      funext fun t => deriv_comp_sub_const (fun t => f t ^ 2) c t
    rw [h3, deriv_comp_sub_const (deriv fun t => f t ^ 2)]
    exact (hM₂ _).trans (le_max_right _ _)

end FloerAnalysis.NearbyStrips
