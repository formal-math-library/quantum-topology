/-
The propagator of the closed unit disc as a one-form on pairs of complex numbers.
-/
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Analysis.Complex.ArgDeriv

/-!
# The kernel of the unit disc in the plane

On pairs of points `(z, w)` of the closed unit disc the one-form
`(2 π)⁻¹ (d arg ((w - z) (1 - z conj w)) - Im (conj z dz))` vanishes when `z` runs on the circle,
and its exterior derivative is the pull-back of `-(1 / π)` times the area form in `z`.

## Main definitions and results

* `BVBFV.ClosedDisc.planeKernel`: the one-form.
* `BVBFV.ClosedDisc.planeKernel_eq_zero`: it vanishes when the first point is on the circle.
* `BVBFV.ClosedDisc.extDeriv_planeKernel`: its exterior derivative.
-/

open Complex
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace BVBFV.ClosedDisc

/-- The number whose argument is the angle at the first point of a pair, of the direction of the
second point and of its reflection in the circle. -/
def gap (q : ℂ × ℂ) : ℂ :=
  (q.2 - q.1) * (1 - q.1 * conj q.2)

theorem contDiff_gap : ContDiff ℝ ∞ gap :=
  (contDiff_snd.sub contDiff_fst).mul
    (contDiff_const.sub (contDiff_fst.mul (conjCLE.contDiff.comp contDiff_snd)))

theorem one_sub_mul_conj_ne_zero {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : z ≠ w) :
    1 - z * conj w ≠ 0 := by
  intro h0
  have h1 : z * conj w = 1 := (sub_eq_zero.1 h0).symm
  have h2 : ‖z‖ * ‖w‖ = 1 := by
    rw [← norm_conj w, ← norm_mul, h1, norm_one]
  have h3 : ‖w‖ = 1 := by
    refine le_antisymm hw ?_
    nlinarith [norm_nonneg z, norm_nonneg w]
  have h4 : w * conj w = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, h3]
    simp
  have h5 : conj w ≠ 0 := fun h => by simp [h] at h4
  exact h (mul_right_cancel₀ h5 (h1.trans h4.symm))

theorem gap_ne_zero {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) (h : q.1 ≠ q.2) : gap q ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 h.symm) (one_sub_mul_conj_ne_zero h1 h2 h)

/-- The differential of the gap. -/
theorem fderiv_gap (q v : ℂ × ℂ) : fderiv ℝ gap q v =
    (v.2 - v.1) * (1 - q.1 * conj q.2) - (q.2 - q.1) * (v.1 * conj q.2 + q.1 * conj v.2) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) q := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℂ × ℂ => conj q.2)
      ((conjCLE : ℂ →L[ℝ] ℂ) ∘L ContinuousLinearMap.snd ℝ ℂ ℂ) q :=
    conjCLE.hasFDerivAt.comp q h2
  have h := (h2.sub h1).mul ((hasFDerivAt_const (1 : ℂ) q).sub (h1.mul h3))
  refine (DFunLike.congr_fun (h.fderiv : fderiv ℝ gap q = _) v).trans ?_
  simp
  ring

/-- The rotation form `Im (conj z dz)` of the first point, linear in the pair. -/
def sweep : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ ℝ imCLM) ∘L
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
      ((conjCLE : ℂ →L[ℝ] ℂ) ∘L ContinuousLinearMap.fst ℝ ℂ ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ)

theorem sweep_apply (q v : ℂ × ℂ) : sweep q v = (conj q.1 * v.1).im :=
  rfl

/-- The kernel of the unit disc as a one-form on pairs of complex numbers. -/
def planeKernel (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (argDeriv gap q - sweep q)

/-- The kernel is smooth where the gap is not zero. -/
theorem contDiffAt_planeKernel {q : ℂ × ℂ} (h : gap q ≠ 0) : ContDiffAt ℝ ∞ planeKernel q :=
  ((contDiffAt_argDeriv contDiff_gap.contDiffAt h).sub sweep.contDiff.contDiffAt).const_smul _

/-- The kernel vanishes when the first point moves on the circle. -/
theorem planeKernel_eq_zero {q v : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h : q.1 ≠ q.2)
    (h0 : (conj q.1 * v.1).re = 0) : planeKernel q v = 0 := by
  obtain ⟨z, w⟩ := q
  obtain ⟨a, b⟩ := v
  have hz : z * conj z = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, h1]
    simp
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  have hd : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have hdc : conj w - conj z ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero _).2 hd
  set m := conj z * a with hm
  have ha : a = z * m := by
    rw [hm, ← mul_assoc, hz, one_mul]
  have e1 : gap (z, w) = -z * (w - z) * (conj w - conj z) := by
    simp only [gap]
    linear_combination (z - w) * hz
  have e2 : (gap (z, w))⁻¹ * fderiv ℝ gap (z, w) (a, b) =
      m + m * (conj (z / (w - z)) - z / (w - z)) + (b / (w - z) + conj (b / (w - z))) := by
    have hg : gap (z, w) ≠ 0 := by
      rw [e1]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hz0) hd) hdc
    rw [inv_mul_eq_iff_eq_mul₀ hg, fderiv_gap, e1, ha, map_div₀, map_div₀, map_sub]
    field_simp
    linear_combination (z * m - b) * hz
  have e3 : argDeriv gap (z, w) (a, b) = sweep (z, w) (a, b) := by
    rw [argDeriv_apply, e2, show sweep (z, w) (a, b) = m.im from rfl]
    simp only [add_im, mul_im m, sub_im, sub_re, conj_im, conj_re, show m.re = 0 from h0]
    ring
  show (2 * π)⁻¹ * (argDeriv gap (z, w) (a, b) - sweep (z, w) (a, b)) = 0
  rw [e3, sub_self, mul_zero]

/-- The exterior derivative of the kernel is a multiple of the area form of the first point. -/
theorem extDeriv_planeKernel {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) (h : q.1 ≠ q.2)
    (u v : ℂ × ℂ) :
    extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1)
      (planeKernel y)) q ![u, v] = -(π⁻¹ * (conj u.1 * v.1).im) := by
  have hg : ContDiffAt ℝ ∞ gap q := contDiff_gap.contDiffAt
  have hg0 := gap_ne_zero h1 h2 h
  let J := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) (0 : Fin 1)
  have e : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1)
      (planeKernel y)) = (2 * π)⁻¹ • ((fun y => J (argDeriv gap y)) +
        (-1 : ℝ) • fun y => J (0 + sweep y)) := by
    funext y
    ext v
    show (2 * π)⁻¹ * (argDeriv gap y (v 0) - sweep y (v 0)) =
      (2 * π)⁻¹ * (argDeriv gap y (v 0) + -1 * (0 + sweep y (v 0)))
    ring
  have d1 : DifferentiableAt ℝ (fun y => J (argDeriv gap y)) q :=
    J.contDiff.contDiffAt.comp q (contDiffAt_argDeriv hg hg0) |>.differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (fun y => J (0 + sweep y)) q :=
    (J.contDiff.comp (contDiff_const.add sweep.contDiff)).contDiffAt.differentiableAt one_ne_zero
  have h3 : extDeriv (fun y => J (0 + sweep y)) q ![u, v] = sweep u v - sweep v u :=
    ContinuousAlternatingMap.extDeriv_ofSubsingleton_add_apply 0 sweep q u v
  have h4 : extDeriv (fun y => J (argDeriv gap y)) q = 0 := extDeriv_argDeriv hg hg0
  rw [e, extDeriv_smul, extDeriv_add d1 (d2.const_smul _), extDeriv_smul, h4, zero_add]
  show (2 * π)⁻¹ * (-1 * extDeriv (fun y => J (0 + sweep y)) q ![u, v]) = _
  rw [h3, sweep_apply, sweep_apply]
  simp only [mul_im, conj_re, conj_im]
  field_simp
  ring

end BVBFV.ClosedDisc
