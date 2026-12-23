/-
The angle along an arc that a germ of the plane maps into the round circle.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc

/-!
# Angles along germs at the circle

A germ with positive Jacobian that takes a segment of the vertical axis into the unit circle and
the right of it outside the disc moves along the circle counterclockwise.

## Main results

* `Standardisation.Extraction.exists_angle`: the angle, with positive derivative.
-/

noncomputable section

open Set Filter Complex Metric
open scoped Real Topology ContDiff

namespace Standardisation.Extraction

/-- A curve that starts at the circle and stays out of the disc leaves it outwards. -/
theorem inner_outward {f : ℝ → ℂ} {N : ℂ} (hf : HasDerivAt f N 0) (h0 : ‖f 0‖ = 1)
    (hout : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 ≤ ‖f s‖) :
    0 ≤ (f 0).re * N.re + (f 0).im * N.im := by
  have hn := hf.norm_sq
  have hslope := hn.tendsto_slope.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from
    nhdsWithin_mono (0 : ℝ) fun s hs => ne_of_gt hs)
  have hge := ge_of_tendsto hslope (hout.mp (eventually_mem_nhdsWithin.mono fun s hs h1 => by
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [mem_Ioi.1 hs])
    simp [h0]
    simpa using h1))
  simp only [Complex.inner] at hge
  simp at hge
  linarith

/-- **The angle.**  The angle along the image of a short vertical segment is smooth and
increases. -/
theorem exists_angle {Q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hdet : ∀ z ∈ O, 0 < (fderiv ℝ Q z).det) {r : ℝ} (hr : 0 < r)
    (hseg : ∀ y : ℝ, |y| ≤ r → (⟨0, y⟩ : ℂ) ∈ O) (hcircle : ∀ y : ℝ, |y| ≤ r → ‖Q ⟨0, y⟩‖ = 1)
    (hout : ∀ z ∈ O, 0 < z.re → 1 ≤ ‖Q z‖) {b : ℝ}
    (hb : circleMap 0 1 (2 * π * b) = Q ⟨0, 0⟩) :
    ∃ (η : ℝ) (v : ℝ → ℝ), 0 < η ∧ η ≤ r ∧ v 0 = b ∧ ∀ y, |y| < η → ContDiffAt ℝ ∞ v y ∧
      0 < deriv v y ∧ circleMap 0 1 (2 * π * v y) = Q ⟨0, y⟩ := by
  set q : ℝ → ℂ := fun y => Q ⟨0, y⟩
  set ax : ℝ → ℂ := fun y => (y : ℂ) * I
  have hax : ∀ y : ℝ, (⟨0, y⟩ : ℂ) = ax y := fun y => by apply Complex.ext <;> simp [ax]
  have haxd : ∀ y, HasDerivAt ax I y := fun y => by
    simpa [ax] using ((hasDerivAt_id y).ofReal_comp).mul_const I
  have hqd : ∀ y, |y| ≤ r → ContDiffAt ℝ ∞ q y ∧ HasDerivAt q (fderiv ℝ Q (ax y) I) y := by
    intro y hy
    have hm : ax y ∈ O := hax y ▸ hseg y hy
    have hc : ContDiffAt ℝ ∞ Q (ax y) := hQ.contDiffAt (hO.mem_nhds hm)
    have hq : q = Q ∘ ax := funext fun y => congrArg Q (hax y)
    rw [hq]
    exact ⟨hc.comp y (ofRealCLM.contDiff.mul contDiff_const).contDiffAt,
      (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y (haxd y)⟩
  have h0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
  have hq0 : q 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hcircle 0 h0]; exact one_ne_zero)
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), |y| < r ∧ q y / q 0 ∈ slitPlane :=
    Filter.Eventually.and ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |(0 : ℝ)| < r by simpa using hr))
      (((hqd 0 h0).1.continuousAt.div_const _).eventually
        (isOpen_slitPlane.mem_nhds (show q 0 / q 0 ∈ slitPlane by
        rw [div_self hq0]; exact one_mem_slitPlane)))
  obtain ⟨η, hη, hηe⟩ := Metric.eventually_nhds_iff.1 hev
  set v : ℝ → ℝ := fun y => b + (Complex.log (q y / q 0)).im / (2 * π) with hv
  refine ⟨min η r, v, lt_min hη hr, min_le_right _ _, by simp [hv, div_self hq0], fun y hy => ?_⟩
  have hmem : ∀ y, |y| < min η r → |y| < r ∧ q y / q 0 ∈ slitPlane := fun y hy =>
    hηe (by simpa using hy.trans_le (min_le_left _ _))
  have hsm : ∀ y, |y| < min η r → ContDiffAt ℝ ∞ v y := fun y hy => by
    obtain ⟨h1, h2⟩ := hmem y hy
    have hlog : ContDiffAt ℝ ∞ (fun y => Complex.log (q y / q 0)) y := ?_
    · exact contDiffAt_const.add ((imCLM.contDiff.contDiffAt.comp y hlog).div_const _)
    exact ((contDiffAt_log (n := ∞) h2).restrict_scalars ℝ).comp y ((hqd y h1.le).1.div_const _)
  have hval : ∀ y, |y| < min η r → circleMap 0 1 (2 * π * v y) = q y := fun y hy => by
    obtain ⟨h1, h2⟩ := hmem y hy
    have hn : ‖q y / q 0‖ = 1 := by rw [norm_div, hcircle y h1.le, hcircle 0 h0, div_one]
    have hlog : Complex.exp ((Complex.log (q y / q 0)).im * I) = q y / q 0 := by
      conv_rhs => rw [← Complex.exp_log (slitPlane_ne_zero h2)]
      congr 1
      apply Complex.ext <;>
        simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, Complex.log_re, hn,
          Real.log_one] <;> ring
    rw [hv, circleMap_zero, mul_add, mul_div_cancel₀ _ (by positivity), Complex.ofReal_add,
      add_mul, Complex.exp_add, hlog]
    have hb' : Complex.exp (((2 * π * b : ℝ) : ℂ) * I) = q 0 := by
      rw [← show circleMap 0 1 (2 * π * b) = q 0 from hb, circleMap_zero]
      simp
    rw [hb', ofReal_one, one_mul, mul_div_cancel₀ _ hq0]
  refine ⟨hsm y hy, ?_, hval y hy⟩
  obtain ⟨h1, -⟩ := hmem y hy
  -- the derivative of the curve is the angular speed along the circle
  have hvd := ((hsm y hy).differentiableAt (by simp)).hasDerivAt
  have hT : fderiv ℝ Q (ax y) I = ((2 * π * deriv v y : ℝ) : ℂ) * I * q y := by
    refine (hqd y h1.le).2.unique ?_
    have h := ((hasDerivAt_circleMap 0 1 (2 * π * v y)).scomp y
      (hvd.const_mul (2 * π))).congr_of_eventuallyEq (f₁ := q) ?_
    · refine h.congr_deriv ?_
      rw [show circleMap 0 1 (2 * π * v y) = q y from hval y hy, Complex.real_smul]
      ring
    · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with s hs
      exact (hval s hs).symm
  have hm : ax y ∈ O := hax y ▸ hseg y h1.le
  have hQd := ((hQ.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hout' := inner_outward (f := fun s : ℝ => Q (ax y + (s : ℂ)))
    (N := fderiv ℝ Q (ax y) 1) (by
      have hp : HasDerivAt (fun s : ℝ => ax y + (s : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (ax y)
      exact (show HasFDerivAt Q (fderiv ℝ Q (ax y)) (ax y + ((0 : ℝ) : ℂ)) by
        simpa using hQd).comp_hasDerivAt (0 : ℝ) hp)
    (by simpa [← hax] using hcircle y h1.le) (by
      have hc : ContinuousAt (fun s : ℝ => ax y + (s : ℂ)) 0 := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.eventually (hO.mem_nhds (by simpa using hm))),
        self_mem_nhdsWithin] with s hs hs0
      exact hout _ hs (by simpa [ax] using hs0))
  simp only [ofReal_zero, add_zero, ← hax] at hout'
  have hd := hdet _ hm
  rw [Canon.det_clm_complex, hT] at hd
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, ← hax] at hd
  by_contra hle
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hout', Real.pi_pos]

end Standardisation.Extraction
