/-
Smooth functions with prescribed winding numbers, and how to extend them over a disc.
-/
import Canon.Lemmas.ContinuousLog.SignedZeros
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending a function over a disc

A smooth function without zeros on a ring in the plane that winds `n` times about the origin is,
near the outer circle, equal to a smooth function on the disc whose zeros are transverse and have
signs adding up to `n`.

## Main results

* `ContinuousLog.hasLogOn_sphere_of_periodic`: a logarithm on a circle from a periodic one.
* `ContinuousLog.exists_filling`: the function extends over the disc.
-/

open Set Complex Metric Filter Topology
open scoped ComplexConjugate ContDiff

namespace ContinuousLog

/-- The direction of a non-zero complex number depends continuously on it. -/
theorem continuousOn_exp_arg : ContinuousOn (fun z : ℂ => Circle.exp z.arg) {0}ᶜ := by
  refine continuousOn_iff_continuous_domRestrict.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2 ?_)
  have h0 : ∀ z : ({0}ᶜ : Set ℂ), ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := fun z =>
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)
  refine (Continuous.div (f := fun z : ({0}ᶜ : Set ℂ) => (z : ℂ))
    (g := fun z => ((‖(z : ℂ)‖ : ℝ) : ℂ)) continuous_subtype_val (by fun_prop) h0).congr fun z => ?_
  change (z : ℂ) / (‖(z : ℂ)‖ : ℝ) = (Circle.exp (z : ℂ).arg : ℂ)
  rw [Circle.coe_exp, div_eq_iff (h0 z), mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- A function with a periodic logarithm along a circle has a continuous logarithm on it. -/
theorem hasLogOn_sphere_of_periodic {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (hper : Function.Periodic φ (2 * Real.pi))
    (h : ∀ t : ℝ, g (r * exp (t * I)) = exp (φ t)) : HasLogOn g (sphere 0 r) := by
  have hΛ : Continuous hper.lift := hφ.quotient_liftOn' _
  have h1 : ContinuousOn (fun ζ : ℂ => Circle.exp ζ.arg) (sphere 0 r) :=
    continuousOn_exp_arg.mono fun ζ hζ h0 => by
      rw [mem_singleton_iff.1 h0, mem_sphere_zero_iff_norm, norm_zero] at hζ
      exact hr.ne hζ
  refine ⟨fun ζ => φ ζ.arg, ?_, fun ζ hζ => ?_⟩
  · refine ((hΛ.comp AddCircle.homeomorphCircle'.symm.continuous).comp_continuousOn h1).congr
      fun ζ _ => ?_
    change φ ζ.arg = hper.lift (AddCircle.homeomorphCircle'.symm (Circle.exp ζ.arg))
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    rfl
  · rw [← h, ← mem_sphere_zero_iff_norm.1 hζ, Complex.norm_mul_exp_arg_mul_I]

/-- A continuous logarithm of a smooth function is smooth. -/
theorem contDiffAt_of_exp_eq {f φ : ℂ → ℂ} {ζ : ℂ} (hf : ContDiffAt ℝ ∞ f ζ)
    (hφ : ContinuousAt φ ζ) (h : ∀ᶠ z in 𝓝 ζ, f z = exp (φ z)) : ContDiffAt ℝ ∞ φ ζ := by
  have h0 : f ζ ≠ 0 := by
    rw [h.self_of_nhds]
    exact exp_ne_zero _
  have h1 : ContDiffAt ℝ ∞ (fun z => φ ζ + log (f z / f ζ)) ζ := by
    have h2 : ContDiffAt ℝ ∞ log (f ζ / f ζ) :=
      (contDiffAt_log (by rw [div_self h0]; exact one_mem_slitPlane)).restrict_scalars ℝ
    exact contDiffAt_const.add (h2.comp (f := fun z => f z / f ζ) ζ (hf.div_const _))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h, hφ.eventually_mem (ball_mem_nhds _ Real.pi_pos)] with z hz hz'
  have h4 := abs_lt.1 ((abs_im_le_norm _).trans_lt ((dist_eq_norm (φ z) (φ ζ)).symm.trans_lt hz'))
  rw [hz, h.self_of_nhds, ← exp_sub, log_exp h4.1 h4.2.le]
  ring

/-- A smooth function of the plane with `n` zeros near the origin, counted with signs. -/
theorem exists_signed_zeros (n : ℤ) {r : ℝ} (hr : 0 < r) :
    ∃ (Q : ℂ → ℂ) (Y : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ), ContDiff ℝ ∞ Q ∧ (∀ ζ, Q ζ = 0 ↔ ζ ∈ Y) ∧
      (∀ ζ ∈ Y, ‖ζ‖ < r ∧ HasFDerivAt Q (L ζ) ζ ∧ planeDet (L ζ) ≠ 0) ∧
      ∑ ζ ∈ Y, orientationSign (L ζ) = n := by
  classical
  obtain ⟨Y, hY, hcard⟩ :=
    (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 hr)).exists_subset_card_eq n.natAbs
  let Q : ℂ → ℂ := fun ζ => ∏ y ∈ Y, (ζ - y)
  have hQ : ContDiff ℝ ∞ Q := contDiff_prod fun y _ => contDiff_id.sub contDiff_const
  have h0 : ∀ ζ, Q ζ = 0 ↔ ζ ∈ Y := fun ζ => by
    simp [Q, Finset.prod_eq_zero_iff, sub_eq_zero]
  let a : ℂ → ℂ := fun ζ => ∏ y ∈ Y.erase ζ, (ζ - y)
  have ha : ∀ ζ, a ζ ≠ 0 := fun ζ => Finset.prod_ne_zero_iff.2 fun y hy =>
    sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm
  let L : ℂ → ℂ →L[ℝ] ℂ := fun ζ => a ζ • ContinuousLinearMap.id ℝ ℂ
  have hd : ∀ ζ ∈ Y, HasFDerivAt Q (L ζ) ζ := fun ζ hζ => by
    have h1 : HasDerivAt (fun z => (z - ζ) * ∏ y ∈ Y.erase ζ, (z - y)) _ ζ :=
      ((hasDerivAt_id ζ).sub_const ζ).mul (DifferentiableAt.hasDerivAt (by fun_prop))
    have h2 := (h1.congr_of_eventuallyEq (Eventually.of_forall fun z =>
      (Finset.mul_prod_erase Y (fun y => z - y) hζ).symm)).hasFDerivAt.restrictScalars ℝ
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [L, a, mul_comm]
  have hdet : ∀ ζ, planeDet (L ζ) = normSq (a ζ) := fun ζ => by
    simp [planeDet, L, normSq_apply]
  have hdet' : ∀ ζ, planeDet ((conjCLE : ℂ →L[ℝ] ℂ).comp (L ζ)) = -normSq (a ζ) := fun ζ => by
    simp [planeDet, L, normSq_apply]
    ring
  have hpos : ∀ ζ, 0 < normSq (a ζ) := fun ζ => normSq_pos.2 (ha ζ)
  have hYr : ∀ ζ ∈ Y, ‖ζ‖ < r := fun ζ hζ => mem_ball_zero_iff.1 (hY hζ)
  rcases le_total 0 n with hn | hn
  · refine ⟨Q, Y, L, hQ, h0, fun ζ hζ => ⟨hYr ζ hζ, hd ζ hζ, (hdet ζ).trans_ne (hpos ζ).ne'⟩, ?_⟩
    simp [orientationSign, hdet, sign_pos (hpos _), hcard, abs_of_nonneg hn]
  · refine ⟨fun ζ => conj (Q ζ), Y, fun ζ => (conjCLE : ℂ →L[ℝ] ℂ).comp (L ζ),
      (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hQ, fun ζ => by simpa using h0 ζ, fun ζ hζ =>
        ⟨hYr ζ hζ, (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp ζ (hd ζ hζ),
          (hdet' ζ).trans_ne (neg_neg_of_pos (hpos ζ)).ne⟩, ?_⟩
    simp [orientationSign, hdet', Left.sign_neg, sign_pos (hpos _), hcard, abs_of_nonpos hn]

/-- **Filling a hole**: a smooth function without zeros on a ring, which winds `n` times about the
origin, is near the outer circle of the ring equal to a smooth function on the disc whose zeros are
transverse and have signs adding up to `n`. -/
theorem exists_filling {f : ℂ → ℂ} {r₀ r r₁ : ℝ} {n : ℤ} (h0 : 0 < r₀) (h01 : r₀ < r) (h12 : r < r₁)
    (hf : ∀ ζ, r₀ < ‖ζ‖ → ‖ζ‖ < r₁ → ContDiffAt ℝ ∞ f ζ ∧ f ζ ≠ 0)
    (hn : HasLogOn (fun ζ => f ζ * ζ ^ (-n)) (sphere 0 r)) :
    ∃ (F : ℂ → ℂ) (Y : Finset ℂ) (L : ℂ → ℂ →L[ℝ] ℂ) (r' : ℝ), r' < r ∧
      (∀ ζ, r' < ‖ζ‖ → F ζ = f ζ) ∧
      (∀ ζ, ‖ζ‖ < r₁ → ContDiffAt ℝ ∞ F ζ ∧ (F ζ = 0 ↔ ζ ∈ Y)) ∧
      (∀ ζ ∈ Y, ‖ζ‖ < r₀ ∧ HasFDerivAt F (L ζ) ζ ∧ planeDet (L ζ) ≠ 0) ∧
      ∑ ζ ∈ Y, orientationSign (L ζ) = n := by
  classical
  obtain ⟨Q, Y, L, hQ, hQ0, hY, hsum⟩ := exists_signed_zeros n h0
  obtain ⟨a, ha0, har⟩ := exists_between h01
  obtain ⟨a', haa', ha'r⟩ := exists_between har
  obtain ⟨r', har', hr'r⟩ := exists_between ha'r
  obtain ⟨b, hrb, hbr₁⟩ := exists_between h12
  have ha : 0 < a := h0.trans ha0
  have hring : ∀ ζ ∈ closedBall (0 : ℂ) b \ ball 0 a, a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ b := fun ζ hζ =>
    ⟨not_lt.1 fun h => hζ.2 (mem_ball_zero_iff.2 h), mem_closedBall_zero_iff.1 hζ.1⟩
  have hQne : ∀ ζ, r₀ ≤ ‖ζ‖ → Q ζ ≠ 0 := fun ζ hζ h =>
    hζ.not_gt (hY ζ ((hQ0 ζ).1 h)).1
  have hg : ∀ ζ, r₀ < ‖ζ‖ → ‖ζ‖ < r₁ → ContDiffAt ℝ ∞ (fun ζ => f ζ / Q ζ) ζ ∧ f ζ / Q ζ ≠ 0 :=
    fun ζ h1 h2 => ⟨by
      simp only [div_eq_mul_inv]
      exact (hf ζ h1 h2).1.mul (hQ.contDiffAt.inv (hQne ζ h1.le)),
      div_ne_zero (hf ζ h1 h2).2 (hQne ζ h1.le)⟩
  obtain ⟨d, hd⟩ := exists_zpow_hasLogOn_annulus (isCompact_closedBall (0 : ℂ) b)
    (convex_closedBall 0 b) ha (closedBall_subset_closedBall ((har.trans hrb).le))
    (f := fun ζ => f ζ / Q ζ)
    (fun ζ hζ => (hg ζ (ha0.trans_le (hring ζ hζ).1)
      ((hring ζ hζ).2.trans_lt hbr₁)).1.continuousAt.continuousWithinAt)
    fun ζ hζ => (hg ζ (ha0.trans_le (hring ζ hζ).1) ((hring ζ hζ).2.trans_lt hbr₁)).2
  have hd0 : d = 0 := by
    have hr : 0 < r := h0.trans h01
    have h1 : HasLogOn (fun ζ => f ζ / Q ζ * ζ ^ (-d)) (sphere 0 r) :=
      (hd.mono fun ζ hζ => ⟨?_, ?_⟩).congr fun ζ _ => by simp
    have h2 := hasLogOn_mul_zpow_neg_sum hr hQ.continuous.continuousOn Y
      (fun ζ hζ => (hY ζ hζ).1.trans h01) (fun ζ _ h => (hQ0 ζ).1 h) L
      fun ζ hζ => ⟨(hQ0 ζ).2 hζ, (hY ζ hζ).2⟩
    rw [hsum] at h2
    refine winding_unique hr h1 ((hn.div h2).congr fun ζ hζ => ?_)
    · have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ; exact hr.ne hζ
      have := zpow_ne_zero (-n) hζ0
      simp
      field_simp
    · exact closedBall_subset_closedBall hrb.le (sphere_subset_closedBall hζ)
    · rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]
      exact har.not_gt
  subst hd0
  obtain ⟨φ, hφ, he⟩ := hd
  let χ : ℂ → ℝ := fun ζ => Real.smoothTransition ((‖ζ‖ ^ 2 - a' ^ 2) / (r' ^ 2 - a' ^ 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have ha'0 : 0 < a' := ha.trans haa'
  have hden : 0 < r' ^ 2 - a' ^ 2 := by nlinarith
  have hχ0 : ∀ ζ, ‖ζ‖ < a' → χ ζ = 0 := fun ζ hζ => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg ζ]) hden.le)
  have hχ1 : ∀ ζ, r' < ‖ζ‖ → χ ζ = 1 := fun ζ hζ => Real.smoothTransition.one_of_one_le
    ((one_le_div hden).2 (by nlinarith [norm_nonneg ζ]))
  let F : ℂ → ℂ := fun ζ => if ‖ζ‖ < r then Q ζ * exp (χ ζ * φ ζ) else f ζ
  have hFf : ∀ ζ, r' < ‖ζ‖ → F ζ = f ζ := fun ζ hζ => by
    by_cases h : ‖ζ‖ < r
    · have h1 := he ζ ⟨mem_closedBall_zero_iff.2 (h.trans hrb).le, fun h2 =>
        (har'.trans hζ).not_gt ((mem_ball_zero_iff.1 h2).trans haa')⟩
      simp only [neg_zero, zpow_zero, mul_one, sub_zero] at h1
      simp only [F, if_pos h, hχ1 ζ hζ, ofReal_one, one_mul, ← h1]
      exact mul_div_cancel₀ _ (hQne ζ (((ha0.trans haa').trans har').trans hζ).le)
    · exact if_neg h
  have hFQ : ∀ ζ, ‖ζ‖ < a' → F =ᶠ[𝓝 ζ] Q := fun ζ hζ => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hζ] with z hz
    simp only [F, if_pos (hz.trans ha'r), hχ0 z hz, ofReal_zero, zero_mul, exp_zero, mul_one]
  have hYa : ∀ ζ ∈ Y, ‖ζ‖ < a' := fun ζ hζ => (hY ζ hζ).1.trans (ha0.trans haa')
  refine ⟨F, Y, L, r', hr'r, hFf, fun ζ hζ => ⟨?_, ?_⟩, fun ζ hζ => ⟨(hY ζ hζ).1,
    (hY ζ hζ).2.1.congr_of_eventuallyEq (hFQ ζ (hYa ζ hζ)), (hY ζ hζ).2.2⟩, hsum⟩
  · rcases lt_or_ge ‖ζ‖ a' with h | h
    · exact hQ.contDiffAt.congr_of_eventuallyEq (hFQ ζ h)
    rcases lt_or_ge ‖ζ‖ r with h' | h'
    · have hmem : closedBall (0 : ℂ) b \ ball 0 a ∈ 𝓝 ζ := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (h'.trans hrb),
          (isOpen_lt continuous_const continuous_norm).mem_nhds (haa'.trans_le h)] with z h1 h2
        exact ⟨mem_closedBall_zero_iff.2 h1.le, fun h3 => h2.not_gt (mem_ball_zero_iff.1 h3)⟩
      have hs : ContDiffAt ℝ ∞ φ ζ := contDiffAt_of_exp_eq
        (hg ζ ((ha0.trans haa').trans_le h) (h'.trans h12)).1 (hφ.continuousAt hmem)
        (mem_of_superset hmem fun z hz => by simpa using he z hz)
      have h1 : ContDiffAt ℝ ∞ (fun z => Q z * exp (χ z * φ z)) ζ :=
        hQ.contDiffAt.mul ((contDiff_exp.contDiffAt.comp ζ
          ((ofRealCLM.contDiff.contDiffAt.comp ζ hχ.contDiffAt).mul hs)))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h'] with z hz
      exact if_pos hz
    · refine (hf ζ (h01.trans_le h') hζ).1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hr'r.trans_le h')]
        with z hz
      exact hFf z hz
  · by_cases h : ‖ζ‖ < r
    · simp [F, h, hQ0]
    · rw [hFf ζ (hr'r.trans_le (not_lt.1 h))]
      exact iff_of_false (hf ζ (h01.trans_le (not_lt.1 h)) hζ).2
        fun h1 => h ((hYa ζ h1).trans ha'r)

end ContinuousLog
