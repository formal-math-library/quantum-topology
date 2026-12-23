/-
Lemmas only: from the parameter of a neck to the coordinate of its sheets.
-/
import Canon.Lemmas.BareCurves.Node.FlatPlanes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The parameter of a neck

The neck `a ↦ (a - r / a, a + r / a)` has the parameter `a`.  Its first coordinate is a
diffeomorphism near the unit circle, which is deformed to the identity outside of the unit circle.

## Main definition

* `BareCurves.warp`: the deformed coordinate.

## Main results

* `BareCurves.eventually_norm_warp_sub_le`: it is near the identity.
* `BareCurves.exists_warp_eq`: hence it is surjective.

This file contains definitions for lemmas only.
-/

open Filter Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The coordinate `a + m - r / a` inside of the unit circle, and `a` outside. -/
def warp (m r : ℝ) (a : ℂ) : ℂ :=
  a + Real.smoothTransition (4 - 4 * ‖a‖ ^ 2) * (m - r / a)

theorem warp_of_one_le {m r : ℝ} {a : ℂ} (h : 1 ≤ ‖a‖) : warp m r a = a := by
  rw [warp, Real.smoothTransition.zero_of_nonpos (by nlinarith), Complex.ofReal_zero, zero_mul,
    add_zero]

theorem warp_of_norm_le {m r : ℝ} {a : ℂ} (h : ‖a‖ ≤ 4 / 5) :
    warp m r a = a - r / a + m := by
  rw [warp, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg a]),
    Complex.ofReal_one, one_mul]
  ring

theorem warp_zero (a : ℂ) : warp 0 0 a = a := by
  simp [warp]

/-- The imaginary part keeps its sign. -/
theorem exists_im_warp {m r : ℝ} {a : ℂ} (h : |r| < ‖a‖ ^ 2) :
    ∃ c > 0, (warp m r a).im = c * a.im := by
  set χ := Real.smoothTransition (4 - 4 * ‖a‖ ^ 2)
  have h1 : 0 < ‖a‖ ^ 2 := (abs_nonneg r).trans_lt h
  refine ⟨1 + χ * (r / ‖a‖ ^ 2), ?_, ?_⟩
  · have h2 : |r / ‖a‖ ^ 2| < 1 := by rwa [abs_div, abs_of_pos h1, div_lt_one h1]
    have h3 := Real.smoothTransition.nonneg (4 - 4 * ‖a‖ ^ 2)
    have h4 := Real.smoothTransition.le_one (4 - 4 * ‖a‖ ^ 2)
    nlinarith [abs_lt.1 h2]
  · have h2 : ((r : ℂ) / a).im = -(r / ‖a‖ ^ 2 * a.im) := by
      rw [Complex.div_im, Complex.normSq_eq_norm_sq]
      simp
      ring
    simp only [warp, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im,
      h2]
    ring

theorem contDiffAt_warp {m r : ℝ} {a : ℂ} (ha : a ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => warp q.1.1 q.1.2 q.2) ((m, r), a) := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ =>
      ((Real.smoothTransition (4 - 4 * ‖q.2‖ ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))))
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (q.1.2 : ℂ) / q.2) ((m, r), a) := by
    simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffAt.mul
      (contDiffAt_snd.inv ha)
  exact contDiffAt_snd.add (h1.contDiffAt.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt.sub h2))

/-- **The coordinate is near the identity**, with its derivative. -/
theorem eventually_norm_warp_sub_le : ∀ᶠ q : ℝ × ℝ in 𝓝 0,
    ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
      ‖warp q.1 q.2 a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp q.1 q.2) a - .id ℝ ℂ‖ ≤ 1 / 4 := by
  refine ((isCompact_closedBall _ _).diff isOpen_ball).eventually_forall_of_forall_eventually
    fun a ha => ?_
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h1 := contDiffAt_warp (m := 0) (r := 0) ha0
  have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => fderiv ℝ (warp q.1.1 q.1.2) q.2) (0, a) :=
    (ContDiffAt.fderiv (n := ∞) (m := 0) (f := fun q : (ℝ × ℝ) × ℂ => warp q.1.1 q.1.2)
      (h1.comp (((0, 0), a), a) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt) contDiffAt_snd
        (by simp)).continuousAt
  have h3 : warp 0 0 = id := funext warp_zero
  have h4 := (h1.continuousAt.sub continuousAt_snd).norm
  have h5 := (h2.sub (continuousAt_const (y := ContinuousLinearMap.id ℝ ℂ))).norm
  filter_upwards [h4.eventually_le_const (u := 1 / 40) (by simp [warp_zero]),
    h5.eventually_le_const (u := 1 / 4) (by simp [h3])] with q hq hq' using ⟨hq, hq'⟩

/-- Linear maps near the identity preserve the orientation. -/
theorem det_pos_of_norm_sub_id_le {A : ℂ →L[ℝ] ℂ} (hA : ‖A - .id ℝ ℂ‖ ≤ 1 / 4) : 0 < A.det := by
  have h0 (z : ℂ) : ‖A z - z‖ ≤ 1 / 4 * ‖z‖ := by
    have h := ContinuousLinearMap.le_of_opNorm_le _ hA z
    rwa [sub_apply, ContinuousLinearMap.id_apply] at h
  have h1 := h0 1
  have h2 := h0 Complex.I
  have h3 := im_conj_apply_mul A 1 Complex.I
  rw [norm_one, mul_one] at h1
  rw [Complex.norm_I, mul_one] at h2
  generalize A 1 = a at *
  generalize A Complex.I = b at *
  have h4 := (Complex.abs_re_le_norm _).trans h1
  have h5 := (Complex.abs_im_le_norm _).trans h1
  have h6 := (Complex.abs_re_le_norm _).trans h2
  have h7 := (Complex.abs_im_le_norm _).trans h2
  simp [abs_le] at h3 h4 h5 h6 h7
  nlinarith

/-- **The coordinate takes every value.** -/
theorem exists_warp_eq {m r : ℝ} (h : ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
      ‖warp m r a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp m r) a - .id ℝ ℂ‖ ≤ 1 / 4) {a : ℂ}
    (ha : 1 / 2 ≤ ‖a‖) (ha' : ‖a‖ ≤ 19 / 10) : ∃ b, ‖b - a‖ ≤ 1 / 20 ∧ warp m r b = a := by
  have h1 : closedBall a (1 / 20) ⊆ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5) := fun b hb => by
    rw [mem_closedBall_iff_norm] at hb
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    have h2 := norm_sub_norm_le a b
    have h3 := norm_sub_norm_le b a
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  have h2 : ApproximatesLinearOn (warp m r) (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ)
      (closedBall a (1 / 20)) (1 / 4) := fun x hx y hy => by
    refine ((convex_closedBall a (1 / 20)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (φ := .id ℝ ℂ) (C := 1 / 4) (fun z hz => ?_) (fun z hz => (h z (h1 hz)).2) hy hx).trans_eq
        (by simp)
    have h3 : z ≠ 0 := by
      rintro rfl
      simpa using (h1 hz).2
    exact ((contDiffAt_warp h3).comp z (contDiff_const.prodMk contDiff_id).contDiffAt
      (f := fun z : ℂ => ((m, r), z))).differentiableAt (by simp)
  have h3 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖ = 1 :=
    ContinuousLinearMap.norm_id
  obtain ⟨b, hb, hb'⟩ := h2.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.toNonlinearRightInverse _) (by norm_num : (0 : ℝ) ≤ 1 / 20) subset_rfl
      (show a ∈ _ by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        refine (h a (h1 (mem_closedBall_self (by norm_num)))).1.trans ?_
        change _ ≤ ((‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖)⁻¹ - _) * _
        rw [h3]
        norm_num)
  exact ⟨b, mem_closedBall_iff_norm.1 hb, hb'⟩

end BareCurves
