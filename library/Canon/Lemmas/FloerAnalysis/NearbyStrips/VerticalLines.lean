/-
Holomorphic functions on the vertical lines of a strip.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Holomorphic functions on vertical lines

We compare the integrals of a holomorphic function over the vertical lines of a strip, with a
cut-off in the vertical direction.

## Main results

* `FloerAnalysis.NearbyStrips.integral_sub_integral`: the divergence theorem for these integrals.
* `FloerAnalysis.NearbyStrips.norm_integral_sq_sub_le`: the integral of the square hardly depends on
  the line.
* `FloerAnalysis.NearbyStrips.integral_norm_sq_le`: the mean square is nearly convex.
-/

open Complex MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- The divergence theorem for functions on a strip with a compact support in the vertical
direction. -/
theorem integral_sub_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ × ℝ → E} {K : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hK : IsCompact K)
    (hF : ∀ x ∈ Icc a b, ∀ t, ContDiffAt ℝ 1 F (x, t))
    (hG : ∀ x ∈ Icc a b, ∀ t, ContDiffAt ℝ 1 G (x, t)) (hF0 : ∀ x, ∀ t ∉ K, F (x, t) = 0)
    (hG0 : ∀ x, ∀ t ∉ K, G (x, t) = 0) :
    (∫ t, F (b, t)) - ∫ t, F (a, t) =
      ∫ x in a..b, ∫ t, fderiv ℝ F (x, t) (1, 0) + fderiv ℝ G (x, t) (0, 1) := by
  obtain ⟨r, hr0, hr⟩ := hK.isBounded.subset_ball_lt 0 0
  have hr' {f : ℝ → E} (hf : ∀ t ∉ K, f t = 0) : ∫ t, f t = ∫ t in (-r)..r, f t := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
    by_contra h
    refine ht (hf t fun h1 => h ?_)
    have h2 := hr h1
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h2
    exact Ioo_subset_Ioc_self h2
  have h0 {F : ℝ × ℝ → E} (hF0 : ∀ x, ∀ t ∉ K, F (x, t) = 0) (x : ℝ) (t : ℝ) (ht : t ∉ K) :
      fderiv ℝ F (x, t) = 0 := by
    have h1 : F =ᶠ[𝓝 (x, t)] fun _ => 0 := by
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds ht] with p hp
        using hF0 p.1 p.2 hp
    rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have hd {F : ℝ × ℝ → E} (hF : ∀ x ∈ Icc a b, ∀ t, ContDiffAt ℝ 1 F (x, t)) (v : ℝ × ℝ) :
      ContinuousOn (fun p => fderiv ℝ F p v) (Icc a b ×ˢ univ) := fun p hp =>
    (((hF p.1 hp.1 p.2).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hG1 {t : ℝ} (ht : |t| = r) (x : ℝ) : G (x, t) = 0 := hG0 x t fun h => by
    simpa [ht] using hr h
  have h1 := integral2_divergence_prod_of_hasFDerivAt F G (fderiv ℝ F) (fderiv ℝ G) a (-r) b r
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) ?_
  · simp only [hG1 (abs_of_pos hr0), hG1 ((abs_neg r).trans (abs_of_pos hr0)),
      intervalIntegral.integral_zero, sub_zero, zero_add] at h1
    rw [hr' (hF0 a), hr' (hF0 b), ← h1]
    refine intervalIntegral.integral_congr fun x _ => (hr' fun t ht => ?_).symm
    rw [h0 hF0 x t ht, h0 hG0 x t ht]
    exact add_zero _
  · rw [uIcc_of_le hab] at hp
    exact (hF p.1 hp.1 p.2).continuousAt.continuousWithinAt
  · rw [uIcc_of_le hab] at hp
    exact (hG p.1 hp.1 p.2).continuousAt.continuousWithinAt
  · rw [min_eq_left hab, max_eq_right hab] at hp
    exact ((hF p.1 (Ioo_subset_Icc_self hp.1) p.2).differentiableAt (by simp)).hasFDerivAt
  · rw [min_eq_left hab, max_eq_right hab] at hp
    exact ((hG p.1 (Ioo_subset_Icc_self hp.1) p.2).differentiableAt (by simp)).hasFDerivAt
  · rw [uIcc_of_le hab]
    exact (((hd hF (1, 0)).add (hd hG (0, 1))).mono (prod_mono subset_rfl (subset_univ _))
      ).integrableOn_compact (isCompact_Icc.prod isCompact_uIcc)

/-- A holomorphic function in real coordinates. -/
private theorem contDiffAt_and_fderiv {h : ℂ → ℂ} {p : ℝ × ℝ} (hh : AnalyticAt ℂ h ⟨p.1, p.2⟩) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => h ⟨p.1, p.2⟩) p ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ => h ⟨p.1, p.2⟩) p v = deriv h ⟨p.1, p.2⟩ * ⟨v.1, v.2⟩ := by
  refine ⟨(hh.contDiffAt.restrict_scalars ℝ).comp p equivRealProdCLM.symm.contDiff.contDiffAt,
    fun v => ?_⟩
  have h1 := (hh.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
    equivRealProdCLM.symm.hasFDerivAt
  refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) h1.fderiv).trans ?_
  exact mul_comm _ _

/-- A function on the strip, cut off in the vertical direction. -/
private theorem contDiffAt_smul_and_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {Φ : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hΦ : p.2 ∈ tsupport w → ContDiffAt ℝ ∞ Φ p) :
    ContDiffAt ℝ ∞ (fun p => w p.2 • Φ p) p ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (fun p => w p.2 • Φ p) p v = (deriv w p.2 * v.2) • Φ p + w p.2 • fderiv ℝ Φ p v := by
  by_cases hp : p.2 ∈ tsupport w
  · refine ⟨(hw.comp contDiff_snd).contDiffAt.smul (hΦ hp), fun v => ?_⟩
    have h1 := ((hw.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_snd).smul ((hΦ hp).differentiableAt (by simp)).hasFDerivAt
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L v) h1.fderiv).trans ?_
    simp [add_comm]
  · have h1 := notMem_tsupport_iff_eventuallyEq.1 hp
    have h2 : (fun p => w p.2 • Φ p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [continuousAt_snd.eventually h1] with q hq
      rw [hq, Pi.zero_apply, zero_smul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h2, fun v => ?_⟩
    rw [h2.fderiv_eq, h1.eq_of_nhds, h1.deriv_eq]
    simp

/-- A function on a strip, cut off in the vertical direction, is continuous. -/
theorem continuousAt_smul_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℝ → ℝ}
    (hw : Continuous w) {f : ℂ → E} {z : ℂ} (hf : z.im ∈ tsupport w → ContinuousAt f z) :
    ContinuousAt (fun z => w z.im • f z) z := by
  by_cases hz : z.im ∈ tsupport w
  · exact (hw.comp continuous_im).continuousAt.smul (hf hz)
  · refine continuousAt_const.congr (f := fun _ => 0) ?_
    filter_upwards [continuous_im.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hz)]
      with q hq
    rw [hq, Pi.zero_apply, zero_smul]

/-- Integrals over vertical lines exist, and depend continuously on the line. -/
theorem continuousOn_integral_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {s K : Set ℝ} (hK : IsCompact K) (hf : ∀ x ∈ s, ∀ t, ContinuousAt f ⟨x, t⟩)
    (hf0 : ∀ z, z.im ∉ K → f z = 0) :
    ContinuousOn (fun x => ∫ t, f ⟨x, t⟩) s ∧ ∀ x ∈ s, Integrable fun t => f ⟨x, t⟩ := by
  have h1 : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := equivRealProdCLM.symm.continuous
  refine ⟨continuousOn_integral_of_compact_support hK (fun p hp => ?_) fun x t _ => hf0 ⟨x, t⟩,
    fun x hx => Continuous.integrable_of_hasCompactSupport ?_ (.intro hK fun t => hf0 ⟨x, t⟩)⟩
  · exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) (hf p.1 hp.1 p.2)
      h1.continuousAt).continuousWithinAt
  · exact continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℝ => (⟨x, t⟩ : ℂ))
      (hf x hx t) (h1.comp (Continuous.prodMk_right x)).continuousAt

/-- Iterated integrals over vertical lines are monotone. -/
theorem integral_integral_line_mono {f g : ℂ → ℝ} {a b : ℝ} {K : Set ℝ} (hab : a ≤ b)
    (hK : IsCompact K) (hf : ∀ x ∈ Icc a b, ∀ t, ContinuousAt f ⟨x, t⟩)
    (hg : ∀ x ∈ Icc a b, ∀ t, ContinuousAt g ⟨x, t⟩) (hf0 : ∀ z, z.im ∉ K → f z = 0)
    (hg0 : ∀ z, z.im ∉ K → g z = 0) (hfg : ∀ x ∈ Icc a b, ∀ t, f ⟨x, t⟩ ≤ g ⟨x, t⟩) :
    ∫ x in a..b, ∫ t, f ⟨x, t⟩ ≤ ∫ x in a..b, ∫ t, g ⟨x, t⟩ := by
  obtain ⟨h1, h2⟩ := continuousOn_integral_line hK hf hf0
  obtain ⟨h3, h4⟩ := continuousOn_integral_line hK hg hg0
  rw [← uIcc_of_le hab] at h1 h3
  exact intervalIntegral.integral_mono_on hab h1.intervalIntegrable h3.intervalIntegrable
    fun x hx => integral_mono (h2 x hx) (h4 x hx) (hfg x hx)

/-- The integral of the square of a holomorphic function over a vertical line hardly depends on the
line. -/
theorem norm_integral_sq_sub_le {h : ℂ → ℂ} {χ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → AnalyticAt ℂ h z) :
    ‖(∫ t, (χ t : ℂ) ^ 2 * h ⟨b, t⟩ ^ 2) - ∫ t, (χ t : ℂ) ^ 2 * h ⟨a, t⟩ ^ 2‖ ≤
      2 * ∫ s in a..b, ∫ t, |χ t * deriv χ t| * ‖h ⟨s, t⟩‖ ^ 2 := by
  set w : ℝ → ℝ := fun t => χ t ^ 2 with hw
  have hws : ContDiff ℝ ∞ w := hχ.pow 2
  have hwχ : tsupport w ⊆ tsupport χ := closure_mono fun t ht h => ht (by simp [hw, h])
  have hw' (t : ℝ) : deriv w t = 2 * (χ t * deriv χ t) := by
    refine ((hχ.differentiable (by simp) t).hasDerivAt.pow 2).deriv.trans ?_
    simp
    ring
  set Φ : ℝ × ℝ → ℂ := fun p => h ⟨p.1, p.2⟩ ^ 2 with hΦ
  have hΦs (p : ℝ × ℝ) (hp : p.1 ∈ Icc a b) (hp' : p.2 ∈ tsupport χ) : ContDiffAt ℝ ∞ Φ p ∧
      ∀ v : ℝ × ℝ, fderiv ℝ Φ p v = 2 * h ⟨p.1, p.2⟩ * deriv h ⟨p.1, p.2⟩ * ⟨v.1, v.2⟩ := by
    obtain ⟨h1, h2⟩ := contDiffAt_and_fderiv (hh ⟨p.1, p.2⟩ hp hp')
    refine ⟨h1.pow 2, fun v => ?_⟩
    have h3 := (h1.differentiableAt (by simp)).hasFDerivAt.pow 2
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) h3.fderiv).trans ?_
    simp [h2]
    ring
  have hF (x) (hx : x ∈ Icc a b) (t : ℝ) := contDiffAt_smul_and_fderiv hws (Φ := Φ) (p := (x, t))
    fun h => (hΦs _ hx (hwχ h)).1
  have hG (x) (hx : x ∈ Icc a b) (t : ℝ) := contDiffAt_smul_and_fderiv hws (Φ := fun p => I * Φ p)
    (p := (x, t)) fun h => contDiffAt_const.mul (hΦs _ hx (hwχ h)).1
  have h0 (Φ : ℝ × ℝ → ℂ) (x : ℝ) (t : ℝ) (ht : t ∉ tsupport χ) : w t • Φ (x, t) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h => ht (hwχ h), zero_smul]
  have key := integral_sub_integral hab hχc.isCompact (fun x hx t => (hF x hx t).1.of_le (by simp))
    (fun x hx t => (hG x hx t).1.of_le (by simp)) (h0 Φ) (h0 fun p => I * Φ p)
  have h1 (x) (hx : x ∈ Icc a b) (t : ℝ) : fderiv ℝ (fun p => w p.2 • Φ p) (x, t) (1, 0) +
      fderiv ℝ (fun p => w p.2 • (I * Φ p)) (x, t) (0, 1) =
        (χ t * deriv χ t) • (2 * I * Φ (x, t)) := by
    rw [(hF x hx t).2, (hG x hx t).2, hw']
    by_cases ht : t ∈ tsupport χ
    · obtain ⟨h2, h3⟩ := hΦs (x, t) hx ht
      have h4 := ((h2.differentiableAt (by simp)).hasFDerivAt.const_mul I).fderiv
      have h5 : (⟨0, 1⟩ : ℂ) = I := rfl
      have h6 : (⟨1, 0⟩ : ℂ) = 1 := rfl
      rw [h4]
      simp only [h3, h5, h6, _root_.smul_apply, smul_eq_mul, real_smul]
      push_cast
      linear_combination (w t : ℂ) * 2 * h ⟨x, t⟩ * deriv h ⟨x, t⟩ * I_mul_I
    · simp [hw, image_eq_zero_of_notMem_tsupport ht]
  have h2 (x : ℝ) : ∫ t, (χ t : ℂ) ^ 2 * h ⟨x, t⟩ ^ 2 = ∫ t, w t • Φ (x, t) := by
    simp [hw, hΦ]
  rw [h2, h2, key, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun x hx => ?_) ?_
  · rw [integral_congr_ae (.of_forall (h1 x (Ioc_subset_Icc_self hx))), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t => ?_))
    simp [hΦ]
    ring
  · have h3 : tsupport (fun t => |χ t * deriv χ t|) ⊆ tsupport χ :=
      closure_mono fun t ht h => ht (by simp [h])
    refine (continuousOn_const.mul (continuousOn_integral_line hχc.isCompact
      (f := fun z => |χ z.im * deriv χ z.im| * ‖h z‖ ^ 2) (fun x hx t => continuousAt_smul_im
        (hχ.continuous.mul (hχ.continuous_deriv (by simp))).abs fun ht =>
          (hh ⟨x, t⟩ ?_ (h3 ht)).continuousAt.norm.pow 2) fun z hz => ?_).1).intervalIntegrable
    · rwa [uIcc_of_le hab] at hx
    · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The square of the norm of a holomorphic function is subharmonic. -/
private theorem exists_sub_eq {h : ℂ → ℂ} {w : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hh : ∀ z : ℂ, z.re ∈ Icc x y → z.im ∈ tsupport w → AnalyticAt ℂ h z) :
    let P (s : ℝ) : ℝ := ∫ t, w t • (2 * (conj (h ⟨s, t⟩) * deriv h ⟨s, t⟩).re)
    (∫ t, w t • ‖h ⟨y, t⟩‖ ^ 2) - ∫ t, w t • ‖h ⟨x, t⟩‖ ^ 2 = ∫ s in x..y, P s ∧
      P y - P x = ∫ s in x..y, ∫ t, w t • (4 * ‖deriv h ⟨s, t⟩‖ ^ 2) +
        deriv (deriv w) t • -‖h ⟨s, t⟩‖ ^ 2 := by
  intro P
  set φ : ℝ × ℝ → ℝ := fun p => ‖h ⟨p.1, p.2⟩‖ ^ 2 with hφ
  set q : ℝ × ℝ → ℂ := fun p => conj (h ⟨p.1, p.2⟩) * deriv h ⟨p.1, p.2⟩ with hq
  have hφs (p : ℝ × ℝ) (hp : p.1 ∈ Icc x y) (hp' : p.2 ∈ tsupport w) : ContDiffAt ℝ ∞ φ p ∧
      ∀ v : ℝ × ℝ, fderiv ℝ φ p v = 2 * (q p * ⟨v.1, v.2⟩).re := by
    obtain ⟨h1, h2⟩ := contDiffAt_and_fderiv (hh ⟨p.1, p.2⟩ hp hp')
    refine ⟨h1.norm_sq ℝ, fun v => ?_⟩
    have h3 := (h1.differentiableAt (by simp)).hasFDerivAt.norm_sq
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h3.fderiv).trans ?_
    simp [h2, hq, Complex.inner]
    ring
  have hqs (p : ℝ × ℝ) (hp : p.1 ∈ Icc x y) (hp' : p.2 ∈ tsupport w) : ContDiffAt ℝ ∞ q p ∧
      ∀ v : ℝ × ℝ, fderiv ℝ q p v = conj (deriv h ⟨p.1, p.2⟩ * ⟨v.1, v.2⟩) * deriv h ⟨p.1, p.2⟩ +
        conj (h ⟨p.1, p.2⟩) * deriv (deriv h) ⟨p.1, p.2⟩ * ⟨v.1, v.2⟩ := by
    obtain ⟨h1, h2⟩ := contDiffAt_and_fderiv (hh ⟨p.1, p.2⟩ hp hp')
    obtain ⟨h3, h4⟩ := contDiffAt_and_fderiv (hh ⟨p.1, p.2⟩ hp hp').deriv
    refine ⟨(conjCLE.contDiff.contDiffAt.comp p h1).mul h3, fun v => ?_⟩
    have h5 := (conjCLE.hasFDerivAt.comp p (h1.differentiableAt (by simp)).hasFDerivAt).mul
      (h3.differentiableAt (by simp)).hasFDerivAt
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) h5.fderiv).trans ?_
    simp [h2, h4]
    ring
  have hw0 {t : ℝ} (ht : t ∉ tsupport w) : w t = 0 ∧ deriv w t = 0 ∧ deriv (deriv w) t = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport ht,
      image_eq_zero_of_notMem_tsupport fun h => ht (tsupport_deriv_subset h),
      image_eq_zero_of_notMem_tsupport fun h => ht (tsupport_deriv_subset
        (tsupport_deriv_subset h))⟩
  have hA (s) (hs : s ∈ Icc x y) (t : ℝ) := contDiffAt_smul_and_fderiv hw (Φ := φ) (p := (s, t))
    fun h => (hφs _ hs h).1
  have hB (s) (hs : s ∈ Icc x y) (t : ℝ) := contDiffAt_smul_and_fderiv hw
    (Φ := fun p => 2 * (q p).re) (p := (s, t)) fun h => contDiffAt_const.mul
      (reCLM.contDiff.contDiffAt.comp _ (hqs _ hs h).1)
  have hC (s) (hs : s ∈ Icc x y) (t : ℝ) := contDiffAt_smul_and_fderiv hw
    (Φ := fun p => -2 * (q p).im) (p := (s, t)) fun h => contDiffAt_const.mul
      (imCLM.contDiff.contDiffAt.comp _ (hqs _ hs h).1)
  have hD (s) (hs : s ∈ Icc x y) (t : ℝ) := contDiffAt_smul_and_fderiv
    (contDiff_infty_iff_deriv.1 hw).2 (Φ := fun p => -φ p) (p := (s, t)) fun h =>
      (hφs _ hs (tsupport_deriv_subset h)).1.neg
  constructor
  · refine (integral_sub_integral hxy hwc.isCompact (fun s hs t => (hA s hs t).1.of_le (by simp))
      (G := fun _ => 0) (fun s hs t => contDiffAt_const) (fun s t ht => ?_) fun _ _ _ => rfl).trans
        (intervalIntegral.integral_congr fun s hs => integral_congr_ae (.of_forall fun t => ?_))
    · rw [(hw0 ht).1, zero_smul]
    · rw [uIcc_of_le hxy] at hs
      simp only [(hA s hs t).2, fderiv_fun_const]
      by_cases ht : t ∈ tsupport w
      · simp [(hφs (s, t) hs ht).2, hq]
      · simp [hw0 ht]
  · refine (integral_sub_integral hxy hwc.isCompact (fun s hs t => (hB s hs t).1.of_le (by simp))
      (fun s hs t => ((hC s hs t).1.add (hD s hs t).1).of_le (by simp)) (fun s t ht => ?_)
        fun s t ht => ?_).trans
          (intervalIntegral.integral_congr fun s hs => integral_congr_ae (.of_forall fun t => ?_))
    · rw [(hw0 ht).1, zero_smul]
    · rw [(hw0 ht).1, (hw0 ht).2.1, zero_smul, zero_smul, add_zero]
    · rw [uIcc_of_le hxy] at hs
      have h1 := fderiv_fun_add ((hC s hs t).1.differentiableAt (by simp))
        ((hD s hs t).1.differentiableAt (by simp))
      simp only [(hB s hs t).2, h1, _root_.add_apply, (hC s hs t).2, (hD s hs t).2]
      by_cases ht : t ∈ tsupport w
      · have h2 := ((hqs (s, t) hs ht).1.differentiableAt (by simp)).hasFDerivAt
        have h3 : fderiv ℝ (fun p => 2 * (q p).re) (s, t) (1, 0) =
            2 * (fderiv ℝ q (s, t) (1, 0)).re := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0))
          ((reCLM.hasFDerivAt.comp _ h2).const_mul 2).fderiv
        have h4 : fderiv ℝ (fun p => -2 * (q p).im) (s, t) (0, 1) =
            -2 * (fderiv ℝ q (s, t) (0, 1)).im := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1))
          ((imCLM.hasFDerivAt.comp _ h2).const_mul (-2)).fderiv
        have h5 : fderiv ℝ (fun p => -φ p) (s, t) (0, 1) = -(fderiv ℝ φ (s, t) (0, 1)) :=
          congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) fderiv_fun_neg
        rw [h3, h4, h5, (hqs _ hs ht).2, (hqs _ hs ht).2, (hφs _ hs ht).2, Complex.sq_norm,
          normSq_apply]
        simp [hφ]
        ring
      · simp [hw0 ht]

/-- The mean square of a holomorphic function over a vertical line is nearly convex. -/
theorem integral_norm_sq_le {h : ℂ → ℂ} {χ : ℝ → ℝ} {a b : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ)
    (hh : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ tsupport χ → AnalyticAt ℂ h z) {s : ℝ}
    (hs : s ∈ Icc a b) :
    ∫ t, χ t ^ 2 * ‖h ⟨s, t⟩‖ ^ 2 ≤
      max (∫ t, χ t ^ 2 * ‖h ⟨a, t⟩‖ ^ 2) (∫ t, χ t ^ 2 * ‖h ⟨b, t⟩‖ ^ 2) +
        (b - a) * ∫ s in a..b, ∫ t, |deriv (deriv fun t => χ t ^ 2) t| * ‖h ⟨s, t⟩‖ ^ 2 := by
  set w : ℝ → ℝ := fun t => χ t ^ 2 with hw
  have hws : ContDiff ℝ ∞ w := hχ.pow 2
  have hwχ : tsupport w ⊆ tsupport χ := closure_mono fun t ht h => ht (by simp [hw, h])
  have hwc : HasCompactSupport w := hχc.mono' fun t ht => hwχ (subset_tsupport _ ht)
  have hab := hs.1.trans hs.2
  have hh' (z : ℂ) (hz : z.re ∈ Icc a b) (ht : z.im ∈ tsupport w) : AnalyticAt ℂ h z :=
    hh z hz (hwχ ht)
  have hd (t : ℝ) (ht : t ∉ tsupport w) : deriv (deriv w) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (tsupport_deriv_subset (tsupport_deriv_subset h))
  have hd' : tsupport (fun t => |deriv (deriv w) t|) ⊆ tsupport w :=
    closure_minimal (fun t ht => by_contra fun h => ht (by simp [hd t h])) (isClosed_tsupport w)
  set P : ℝ → ℝ := fun s => ∫ t, w t • (2 * (conj (h ⟨s, t⟩) * deriv h ⟨s, t⟩).re)
  set e : ℝ → ℝ := fun s => ∫ t, |deriv (deriv w) t| * ‖h ⟨s, t⟩‖ ^ 2
  set m : ℝ → ℝ := fun s => ∫ t, w t * ‖h ⟨s, t⟩‖ ^ 2
  have hP : ContinuousOn P (Icc a b) := (continuousOn_integral_line hwc.isCompact
    (f := fun z => w z.im • (2 * (conj (h z) * deriv h z).re))
    (fun x hx t => continuousAt_smul_im hws.continuous fun ht => continuousAt_const.mul
      (continuous_re.continuousAt.comp ((continuous_conj.continuousAt.comp
        (hh' ⟨x, t⟩ hx ht).continuousAt).mul (hh' ⟨x, t⟩ hx ht).deriv.continuousAt)))
          fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]).1
  have hws' : Continuous (deriv (deriv w)) :=
    ((contDiff_infty_iff_deriv.1 hws).2.continuous_deriv (by simp))
  obtain ⟨he, he'⟩ := continuousOn_integral_line hwc.isCompact (s := Icc a b)
    (f := fun z => |deriv (deriv w) z.im| * ‖h z‖ ^ 2) (fun x hx t =>
      continuousAt_smul_im hws'.abs fun ht => (hh' ⟨x, t⟩ hx (hd' ht)).continuousAt.norm.pow 2)
        fun z hz => by simp [hd z.im hz]
  have key {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      m y - m x = ∫ s in x..y, P s ∧ -(∫ s in a..b, e s) ≤ P y - P x := by
    have hI : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨h1, h2⟩ := exists_sub_eq hxy hws hwc fun z hz => hh' z (hI hz)
    refine ⟨h1, ?_⟩
    obtain ⟨hR, hR'⟩ := continuousOn_integral_line hwc.isCompact (s := Icc a b)
      (f := fun z => w z.im • (4 * ‖deriv h z‖ ^ 2) + deriv (deriv w) z.im • -‖h z‖ ^ 2)
      (fun x hx t => (continuousAt_smul_im hws.continuous fun ht => continuousAt_const.mul
        ((hh' ⟨x, t⟩ hx ht).deriv.continuousAt.norm.pow 2)).add (continuousAt_smul_im hws'
          fun ht => ((hh' ⟨x, t⟩ hx (tsupport_deriv_subset (tsupport_deriv_subset ht))
            ).continuousAt.norm.pow 2).neg)) fun z hz => by
              simp [hd z.im hz, image_eq_zero_of_notMem_tsupport hz]
    rw [← uIcc_of_le hxy] at hI
    have h3 : ∫ s in x..y, e s ≤ ∫ s in a..b, e s :=
      intervalIntegral.integral_mono_interval hx.1 hxy hy.2
        (.of_forall fun s => integral_nonneg fun t => by positivity)
          (he.mono (uIcc_of_le hab).subset).intervalIntegrable
    refine (neg_le_neg h3).trans (le_of_le_of_eq ?_ h2.symm)
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hxy (he.mono hI).neg.intervalIntegrable
      (hR.mono hI).intervalIntegrable fun s hs => ?_
    rw [← integral_neg]
    rw [← uIcc_of_le hxy] at hs
    refine integral_mono (he' s (hI hs)).neg (hR' s (hI hs)) fun t => ?_
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self (deriv (deriv w) t))
      (sq_nonneg ‖h ⟨s, t⟩‖)
    have h5 : 0 ≤ w t * (4 * ‖deriv h ⟨s, t⟩‖ ^ 2) := by positivity
    simp only [smul_eq_mul]
    linarith
  have hE : 0 ≤ ∫ s in a..b, e s := intervalIntegral.integral_nonneg hab fun s _ =>
    integral_nonneg fun t => by positivity
  change m s ≤ max (m a) (m b) + (b - a) * ∫ s in a..b, e s
  have hPi {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : IntervalIntegrable P volume x y :=
    (hP.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  rcases le_total (P s) 0 with h0 | h0
  · have h1 : ∫ x in a..s, P x ≤ ∫ x in a..s, ∫ s in a..b, e s :=
      intervalIntegral.integral_mono_on hs.1 (hPi ha hs) (by simp) fun x hx => by
        linarith [(key ⟨hx.1, hx.2.trans hs.2⟩ hs hx.2).2]
    rw [← (key ha hs hs.1).1, intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [le_max_left (m a) (m b), hs.2]
  · have h1 : ∫ x in s..b, -∫ s in a..b, e s ≤ ∫ x in s..b, P x :=
      intervalIntegral.integral_mono_on hs.2 (by simp) (hPi hs hb) fun x hx => by
        linarith [(key hs ⟨hs.1.trans hx.1, hx.2⟩ hx.1).2]
    rw [← (key hs hb hs.2).1, intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [le_max_right (m a) (m b), hs.1]

end FloerAnalysis.NearbyStrips
