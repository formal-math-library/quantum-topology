/-
A smooth closed curve made of two turns of the standard Borromean ring joined along the band.
-/
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.StdTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The curve along an edge

`Clasper.edgeCurve` is a smooth closed curve of period `4π` in `ℝ × ℂ`.  On `[0, 2π]` it is
`Clasper.halfTurn`: from the middle of the standard band along a strand to the disc, along the
standard Borromean ring through the disc, and back along the other strand; on `[2π, 4π]` it is
the image of this under the half turn of the band.

## Main results

* `Clasper.contDiff_edgeCurve`, `Clasper.edgeCurve_add_two_pi`: smoothness and the half turn.
* `Clasper.halfTurn_eq_stdTube`: the middle part is the Borromean ring.
* `Clasper.deriv_halfTurn_ne_zero`, `Clasper.halfTurn_injOn`: it is an embedded arc.
-/

open scoped ContDiff

open Set Real

noncomputable section

namespace Clasper

/-- The switch between the band and the ring: `0` where `cos t ≥ 13/20`, `1` where
`cos t ≤ 11/20`. -/
def turnCut (t : ℝ) : ℝ := smoothTransition (13 / 2 - 10 * cos t)

/-- The height of the half turn. -/
def turnH (t : ℝ) : ℝ := turnCut t * -(sin (3 * t) / 4)

/-- The coordinate of the half turn along the band. -/
def turnX (t : ℝ) : ℝ := (1 - turnCut t) * (13 / 5 - sin (t / 2) / 2) + turnCut t * (1 + 2 * cos t)

/-- The coordinate of the half turn across the band. -/
def turnY (t : ℝ) : ℝ := (1 - turnCut t) * (sqrt 3 * cos (t / 2)) + turnCut t * (2 * sin t)

/-- The half of the closed curve along an edge on the side of one end, for `t ∈ [0, 2π]`. -/
def halfTurn (t : ℝ) : ℝ × ℂ := (turnH t, ⟨turnX t, turnY t⟩)

/-- The closed curve along an edge, of period `4π`. -/
def edgeCurve (t : ℝ) : ℝ × ℂ :=
  if 0 ≤ sin (t / 2) then halfTurn t else stdFlip false (halfTurn (t - 2 * π))

/-- The switch takes values in `[0, 1]`. -/
theorem turnCut_mem (t : ℝ) : turnCut t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The switch is `0` where the cosine is at least `13/20`. -/
theorem turnCut_eq_zero {t : ℝ} (h : 13 / 20 ≤ cos t) : turnCut t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The switch is `1` where the cosine is at most `11/20`. -/
theorem turnCut_eq_one {t : ℝ} (h : cos t ≤ 11 / 20) : turnCut t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Where the sine of half the angle vanishes the cosine is one. -/
private theorem cos_eq_one_of_sin_half {t : ℝ} (h : sin (t / 2) = 0) : cos t = 1 := by
  have h1 := Real.cos_two_mul' (t / 2)
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
  rw [h] at h1 h2
  nlinarith

/-- The cut-off of the turn has period `2 π`. -/
private theorem turnCut_sub_two_pi (t : ℝ) : turnCut (t - 2 * π) = turnCut t := by
  simp [turnCut, Real.cos_sub_two_pi]

/-- Shifting by `2 π` negates the sine and cosine of half the angle. -/
private theorem half_sub_two_pi (t : ℝ) :
    sin ((t - 2 * π) / 2) = -sin (t / 2) ∧ cos ((t - 2 * π) / 2) = -cos (t / 2) := by
  have e : (t - 2 * π) / 2 = t / 2 - π := by ring
  rw [e]
  exact ⟨Real.sin_sub_pi _, Real.cos_sub_pi _⟩

/-- Where the switch is off the two halves agree. -/
theorem halfTurn_eq_of_turnCut_eq_zero {t : ℝ} (h : turnCut t = 0) :
    stdFlip false (halfTurn (t - 2 * π)) = halfTurn t := by
  obtain ⟨h1, h2⟩ := half_sub_two_pi t
  simp only [stdFlip, Bool.false_eq_true, if_false, halfTurn, turnH, turnX, turnY,
    turnCut_sub_two_pi, h, h1, h2]
  refine Prod.ext (by simp) (Complex.ext ?_ ?_)
  · simp
    ring
  · simp

/-- The half turn is smooth. -/
theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn := by
  have hc : ContDiff ℝ ∞ turnCut :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))
  have hd : ContDiff ℝ ∞ fun t : ℝ => t / 2 := contDiff_id.div_const _
  have hH : ContDiff ℝ ∞ turnH :=
    hc.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).neg
  have hX : ContDiff ℝ ∞ turnX :=
    ((contDiff_const.sub hc).mul
      (contDiff_const.sub ((Real.contDiff_sin.comp hd).div_const _))).add
      (hc.mul (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)))
  have hY : ContDiff ℝ ∞ turnY :=
    ((contDiff_const.sub hc).mul (contDiff_const.mul (Real.contDiff_cos.comp hd))).add
      (hc.mul (contDiff_const.mul Real.contDiff_sin))
  have he : halfTurn = fun t => (turnH t, Complex.equivRealProdCLM.symm (turnX t, turnY t)) := by
    funext t
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;>
      simp [halfTurn, Complex.equivRealProdCLM_symm_apply_re,
        Complex.equivRealProdCLM_symm_apply_im]
  rw [he]
  exact hH.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp (hX.prodMk hY))

/-- The unflipped standard map is smooth. -/
private theorem contDiff_stdFlip_false : ContDiff ℝ ∞ (stdFlip false) := by
  have h : stdFlip false = fun p : ℝ × ℂ => (p.1, 26 / 5 - p.2) := by
    funext p
    simp [stdFlip]
  rw [h]
  exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

/-- The curve along an edge is smooth. -/
theorem contDiff_edgeCurve : ContDiff ℝ ∞ edgeCurve := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hcs : Continuous fun u : ℝ => sin (u / 2) := by fun_prop
  rcases lt_trichotomy (sin (t / 2)) 0 with h | h | h
  · refine ((contDiff_stdFlip_false.comp
      (contDiff_halfTurn.comp (contDiff_id.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq
        (f := fun u => stdFlip false (halfTurn (u - 2 * π))) ?_
    filter_upwards [(hcs.tendsto t).eventually (gt_mem_nhds h)] with u hu
    simp [edgeCurve, not_le.2 hu]
  · refine contDiff_halfTurn.contDiffAt.congr_of_eventuallyEq (f := halfTurn) ?_
    have h1 : (13 / 20 : ℝ) < cos t := by rw [cos_eq_one_of_sin_half h]; norm_num
    filter_upwards [(Real.continuous_cos.tendsto t).eventually (lt_mem_nhds h1)] with u hu
    unfold edgeCurve
    split_ifs
    · rfl
    · exact halfTurn_eq_of_turnCut_eq_zero (turnCut_eq_zero hu.le)
  · refine contDiff_halfTurn.contDiffAt.congr_of_eventuallyEq (f := halfTurn) ?_
    filter_upwards [(hcs.tendsto t).eventually (lt_mem_nhds h)] with u hu
    simp [edgeCurve, hu.le]

/-- The curve along an edge is periodic with period `4π`. -/
theorem edgeCurve_periodic : Function.Periodic edgeCurve (4 * π) := by
  intro t
  have h1 : sin ((t + 4 * π) / 2) = sin (t / 2) := by
    rw [show (t + 4 * π) / 2 = t / 2 + 2 * π by ring, Real.sin_add_two_pi]
  have h2 : ∀ u, halfTurn (u + 4 * π) = halfTurn u := by
    intro u
    have e1 : sin ((u + 4 * π) / 2) = sin (u / 2) := by
      rw [show (u + 4 * π) / 2 = u / 2 + 2 * π by ring, Real.sin_add_two_pi]
    have e2 : cos ((u + 4 * π) / 2) = cos (u / 2) := by
      rw [show (u + 4 * π) / 2 = u / 2 + 2 * π by ring, Real.cos_add_two_pi]
    have e3 : cos (u + 4 * π) = cos u := by
      rw [show u + 4 * π = u + 2 * π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_two_pi]
    have e4 : sin (u + 4 * π) = sin u := by
      rw [show u + 4 * π = u + 2 * π + 2 * π by ring, Real.sin_add_two_pi, Real.sin_add_two_pi]
    have e5 : sin (3 * (u + 4 * π)) = sin (3 * u) := by
      rw [show 3 * (u + 4 * π) = 3 * u + (6 : ℕ) * (2 * π) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi]
    simp [halfTurn, turnH, turnX, turnY, turnCut, e1, e2, e3, e4, e5]
  unfold edgeCurve
  rw [h1, h2, show t + 4 * π - 2 * π = t - 2 * π + 4 * π by ring, h2]

/-- On `[0, 2π]` the curve along an edge is the half turn. -/
theorem edgeCurve_eq_halfTurn {t : ℝ} (h : t ∈ Icc 0 (2 * π)) : edgeCurve t = halfTurn t := by
  have : 0 ≤ sin (t / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [edgeCurve, this]

/-- On `[2π, 4π]` the curve along an edge is the image of the half turn under the half turn of
the band. -/
theorem edgeCurve_add_two_pi {t : ℝ} (h : t ∈ Icc 0 (2 * π)) :
    edgeCurve (t + 2 * π) = stdFlip false (halfTurn t) := by
  have h0 : 0 ≤ sin (t / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 : sin ((t + 2 * π) / 2) = -sin (t / 2) := by
    rw [show (t + 2 * π) / 2 = t / 2 + π by ring, Real.sin_add_pi]
  unfold edgeCurve
  rw [h1]
  split_ifs with h2
  · have hz : sin (t / 2) = 0 := by linarith
    have hc := turnCut_eq_zero (t := t + 2 * π) (by
      rw [Real.cos_add_two_pi, cos_eq_one_of_sin_half hz]; norm_num)
    rw [← halfTurn_eq_of_turnCut_eq_zero hc, add_sub_cancel_right]
  · rw [add_sub_cancel_right]

/-- The reflection of the half turn in the middle of the disc. -/
theorem halfTurn_two_pi_sub (t : ℝ) :
    halfTurn (2 * π - t) = (-turnH t, ⟨turnX t, -turnY t⟩) := by
  have e1 : sin ((2 * π - t) / 2) = sin (t / 2) := by
    rw [show (2 * π - t) / 2 = π - t / 2 by ring, Real.sin_pi_sub]
  have e2 : cos ((2 * π - t) / 2) = -cos (t / 2) := by
    rw [show (2 * π - t) / 2 = π - t / 2 by ring, Real.cos_pi_sub]
  have e3 : cos (2 * π - t) = cos t := by rw [Real.cos_two_pi_sub]
  have e4 : sin (2 * π - t) = -sin t := by rw [Real.sin_two_pi_sub]
  have e5 : sin (3 * (2 * π - t)) = -sin (3 * t) := by
    rw [show 3 * (2 * π - t) = (3 : ℕ) * (2 * π) - 3 * t by push_cast; ring,
      Real.sin_nat_mul_two_pi_sub]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [halfTurn, turnH, turnCut, e3, e5]
    ring
  · simp [halfTurn, turnX, turnCut, e1, e3]
  · simp [halfTurn, turnY, turnCut, e2, e3, e4]
    ring

/-- The cosine is at most one half between `π / 3` and `5 π / 3`. -/
private theorem cos_le_half {t : ℝ} (h : t ∈ Icc (π / 3) (5 * π / 3)) : cos t ≤ 1 / 2 := by
  rw [← Real.cos_pi_div_three]
  rcases le_total t π with ht | ht
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) ht h.1
  · rw [← Real.cos_two_pi_sub t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
      (by linarith [h.2])

/-- In the middle the half turn is the core of the standard Borromean ring. -/
theorem halfTurn_eq_stdTube {t : ℝ} (h : t ∈ Icc (π / 3) (5 * π / 3)) :
    halfTurn t = stdTube (t, 0) := by
  have hc := turnCut_eq_one (le_trans (cos_le_half h) (by norm_num))
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t 0
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · rw [a1]; simp [halfTurn, turnH, hc]
  · rw [a2]; simp [halfTurn, turnX, hc]
  · rw [a3]; simp [halfTurn, turnY, hc]

/-- At the middle of the band the half turn is at `13/5 + i√3`. -/
theorem halfTurn_zero : halfTurn 0 = (0, ⟨13 / 5, sqrt 3⟩) := by
  have h : turnCut 0 = 0 := turnCut_eq_zero (by rw [Real.cos_zero]; norm_num)
  simp [halfTurn, turnH, turnX, turnY, h]

/-- The heights of the half turn are at most `1/4` in absolute value. -/
theorem abs_turnH_le (t : ℝ) : |turnH t| ≤ 1 / 4 := by
  obtain ⟨h0, h1⟩ := turnCut_mem t
  have := Real.abs_sin_le_one (3 * t)
  rw [turnH, abs_mul, abs_neg, abs_div, abs_of_nonneg h0]
  norm_num
  nlinarith [abs_nonneg (sin (3 * t))]

/-- The second strand stays on its side of the band, in the thickened band. -/
theorem turnY_mem {t : ℝ} (h : t ∈ Icc 0 (π / 3)) : turnY t ∈ Ioo 0 (11 / 5) := by
  obtain ⟨h0, h1⟩ := turnCut_mem t
  have hπ := Real.pi_pos
  have hs3 : sqrt 3 * sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsn : 0 ≤ sin t := Real.sin_nonneg_of_mem_Icc ⟨h.1, by linarith [h.2]⟩
  have hc1 := Real.cos_le_one (t / 2)
  have hs1 := Real.sin_le_one t
  have hs3' : sqrt 3 < 11 / 5 := by nlinarith
  constructor
  · rcases eq_or_lt_of_le h.1 with rfl | ht
    · rw [turnY, turnCut_eq_zero (by rw [Real.cos_zero]; norm_num)]
      simp [hs]
    · have hsn' : 0 < sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [h.2])
      rcases eq_or_lt_of_le h0 with h' | h'
      · rw [turnY, ← h']
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        positivity
      · have : 0 ≤ (1 - turnCut t) * (sqrt 3 * cos (t / 2)) :=
          mul_nonneg (by linarith) (mul_nonneg hs.le hc.le)
        have := mul_pos h' (mul_pos two_pos hsn')
        rw [turnY]
        linarith
  · have h2 : sqrt 3 * cos (t / 2) ≤ sqrt 3 := by nlinarith
    rw [turnY]
    nlinarith

/-- Along the first strand the coordinate along the band has negative derivative. -/
theorem hasDerivAt_turnX_neg {t : ℝ} (h : t ∈ Icc 0 (π / 3)) :
    ∃ d < 0, HasDerivAt turnX d t := by
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := turnCut_mem t
  have hsn : 0 ≤ sin t := Real.sin_nonneg_of_mem_Icc ⟨h.1, by linarith [h.2]⟩
  have hc : 0 < cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  set u := 13 / 2 - 10 * cos t with hu
  have hd : HasDerivAt turnCut (deriv smoothTransition u * (10 * sin t)) t := by
    have hin : HasDerivAt (fun x => 13 / 2 - 10 * cos x) (10 * sin t) t := by
      simpa using (((Real.hasDerivAt_cos t).const_mul (10 : ℝ)).const_sub (13 / 2))
    exact (((smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero u).hasDerivAt).comp t hin
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hX := (((hd.const_sub (1 : ℝ)).mul ((((Real.hasDerivAt_sin (t / 2)).comp t hhalf).div_const
    2).const_sub (13 / 5))).add (hd.mul (((Real.hasDerivAt_cos t).const_mul (2 : ℝ)).const_add 1)))
  refine ⟨_, ?_, hX⟩
  simp only [Function.comp_apply]
  have hD : 0 ≤ deriv smoothTransition u * (10 * sin t) :=
    mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)
  have hprod : deriv smoothTransition u * (10 * sin t) *
      (1 + 2 * cos t - (13 / 5 - sin (t / 2) / 2)) ≤ 0 := by
    rcases le_or_gt (cos t) (13 / 20) with hcl | hcl
    · refine mul_nonpos_of_nonneg_of_nonpos hD ?_
      have : sin (t / 2) ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1]) (by linarith)
          (by linarith [h.2])
      linarith
    · have hz : deriv smoothTransition u = 0 := by
        have : smoothTransition =ᶠ[nhds u] fun _ => 0 := by
          filter_upwards [gt_mem_nhds (show u < 0 by rw [hu]; linarith)] with x hx
          exact smoothTransition.zero_of_nonpos hx.le
        rw [this.deriv_eq, deriv_const]
      simp [hz]
  have hmain : (1 - turnCut t) * -(cos (t / 2) * (1 / 2) / 2) + turnCut t * (2 * -sin t) < 0 := by
    rcases eq_or_lt_of_le h1 with h' | h'
    · have ht : 0 < sin t := by
        rcases eq_or_lt_of_le h.1 with rfl | ht
        · rw [turnCut_eq_zero (by rw [Real.cos_zero]; norm_num)] at h'
          norm_num at h'
        · exact Real.sin_pos_of_pos_of_lt_pi ht (by linarith [h.2])
      rw [h']
      linarith
    · have := mul_pos (sub_pos.2 h') hc
      have := mul_nonneg h0 hsn
      linarith
  linarith

/-- Along the first strand the coordinate along the band strictly decreases. -/
theorem turnX_strictAntiOn : StrictAntiOn turnX (Icc 0 (π / 3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun t ht => ?_
  · intro t ht
    obtain ⟨d, -, hd⟩ := hasDerivAt_turnX_neg ht
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, hd0, hd⟩ := hasDerivAt_turnX_neg (interior_subset ht)
    rwa [hd.deriv]

/-- The coordinate along the band runs from `13/5` to `2` on the first strand. -/
theorem turnX_zero_and_pi_div_three : turnX 0 = 13 / 5 ∧ turnX (π / 3) = 2 := by
  constructor
  · rw [turnX, turnCut_eq_zero (by rw [Real.cos_zero]; norm_num)]
    simp
  · rw [turnX, turnCut_eq_one (by rw [Real.cos_pi_div_three]; norm_num), Real.cos_pi_div_three]
    ring

/-- On the first strand the coordinate along the band lies in `[2, 13/5]`. -/
theorem turnX_mem {t : ℝ} (h : t ∈ Icc 0 (π / 3)) : turnX t ∈ Icc 2 (13 / 5) := by
  obtain ⟨e0, e1⟩ := turnX_zero_and_pi_div_three
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  constructor
  · rw [← e1]
    exact turnX_strictAntiOn.antitoneOn h (right_mem_Icc.2 hπ) h.2
  · rw [← e0]
    exact turnX_strictAntiOn.antitoneOn (left_mem_Icc.2 hπ) h h.1

/-- In the middle the coordinate along the band is at most `2`. -/
theorem turnX_le_two {t : ℝ} (h : t ∈ Icc (π / 3) (5 * π / 3)) : turnX t ≤ 2 := by
  rw [turnX, turnCut_eq_one (le_trans (cos_le_half h) (by norm_num))]
  linarith [cos_le_half h]

/-- Every parameter of the half turn lies on the first strand, in the middle, or on the mirror
image of the first strand. -/
theorem halfTurn_cases {t : ℝ} (h : t ∈ Icc 0 (2 * π)) :
    t ∈ Icc 0 (π / 3) ∨ t ∈ Icc (π / 3) (5 * π / 3) ∨ 2 * π - t ∈ Icc 0 (π / 3) := by
  rcases le_total t (π / 3) with h1 | h1
  · exact Or.inl ⟨h.1, h1⟩
  rcases le_total t (5 * π / 3) with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨by linarith [h.2], by linarith⟩)

/-- Reflecting the time about `π` keeps the first coordinate of the turn and negates the second. -/
private theorem turnXY_two_pi_sub (t : ℝ) :
    turnX t = turnX (2 * π - t) ∧ turnY t = -turnY (2 * π - t) := by
  have := congrArg Prod.snd (halfTurn_two_pi_sub t)
  exact ⟨(congrArg Complex.re this).symm, by
    have h := congrArg Complex.im this
    simp [halfTurn] at h
    linarith⟩

/-- The half turn stays below the middle of the band, and reaches it only at its two ends. -/
theorem halfTurn_re_le {t : ℝ} (h : t ∈ Icc 0 (2 * π)) :
    (halfTurn t).2.re ≤ 13 / 5 ∧ ((halfTurn t).2.re = 13 / 5 → t = 0 ∨ t = 2 * π) := by
  obtain ⟨e0, -⟩ := turnX_zero_and_pi_div_three
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  rcases halfTurn_cases h with h | h | h
  · refine ⟨(turnX_mem h).2, fun he => Or.inl ?_⟩
    exact turnX_strictAntiOn.injOn h (left_mem_Icc.2 hπ) (he.trans e0.symm)
  · have := turnX_le_two h
    refine ⟨show turnX t ≤ _ by linarith, fun he => ?_⟩
    have he' : turnX t = 13 / 5 := he
    linarith
  · have e := (turnXY_two_pi_sub t).1
    refine ⟨show turnX t ≤ _ by rw [e]; exact (turnX_mem h).2, fun he => Or.inr ?_⟩
    have he' : turnX t = 13 / 5 := he
    rw [e] at he'
    have := turnX_strictAntiOn.injOn h (left_mem_Icc.2 hπ) (he'.trans e0.symm)
    linarith

/-- A point of the half turn either lies on the Borromean ring or lies over the band, at most
`11/5` from its middle plane. -/
theorem halfTurn_core_or_band {t : ℝ} (h : t ∈ Icc 0 (2 * π)) :
    (t ∈ Icc (π / 3) (5 * π / 3) ∧ (halfTurn t).2.re ≤ 2) ∨
      (2 ≤ (halfTurn t).2.re ∧ |(halfTurn t).2.im| < 11 / 5) := by
  rcases halfTurn_cases h with h | h | h
  · exact Or.inr ⟨(turnX_mem h).1, show |turnY t| < _ by
      rw [abs_of_pos (turnY_mem h).1]; exact (turnY_mem h).2⟩
  · exact Or.inl ⟨h, turnX_le_two h⟩
  · obtain ⟨e1, e2⟩ := turnXY_two_pi_sub t
    refine Or.inr ⟨show 2 ≤ turnX t by rw [e1]; exact (turnX_mem h).1, show |turnY t| < _ from ?_⟩
    rw [e2, abs_neg, abs_of_pos (turnY_mem h).1]
    exact (turnY_mem h).2

/-- Up to `π / 3` the first coordinate reaches two only at `π / 3`. -/
private theorem eq_pi_div_three {t : ℝ} (h : t ∈ Icc 0 (π / 3)) (he : turnX t = 2) : t = π / 3 :=
  turnX_strictAntiOn.injOn h (right_mem_Icc.2 (by positivity))
    (he.trans turnX_zero_and_pi_div_three.2.symm)

/-- The middle part of the turn is injective. -/
private theorem eq_of_core {s t : ℝ} (hs : s ∈ Icc (π / 3) (5 * π / 3))
    (ht : t ∈ Icc (π / 3) (5 * π / 3)) (hx : turnX s = turnX t) (hy : turnY s = turnY t) :
    s = t := by
  have cs := turnCut_eq_one (le_trans (cos_le_half hs) (by norm_num : (1 / 2 : ℝ) ≤ 11 / 20))
  have ct := turnCut_eq_one (le_trans (cos_le_half ht) (by norm_num : (1 / 2 : ℝ) ≤ 11 / 20))
  simp [turnX, turnY, cs, ct] at hx hy
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (θ := s) (ψ := t) (by linarith) (by linarith))
  have hπ := Real.pi_pos
  have hlo : (-1 : ℝ) < k := by nlinarith [hs.1, ht.2]
  have hhi : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1]
  have : k = 0 := by
    have a : (-1 : ℤ) < k := by exact_mod_cast hlo
    have b : k < (1 : ℤ) := by exact_mod_cast hhi
    omega
  subst this
  push_cast at hk
  linarith

/-- The half turn is injective on `[0, 2π]`. -/
theorem halfTurn_injOn : InjOn halfTurn (Icc 0 (2 * π)) := by
  intro s hs t ht he
  have hx : turnX s = turnX t := congrArg (fun p : ℝ × ℂ => p.2.re) he
  have hy : turnY s = turnY t := congrArg (fun p : ℝ × ℂ => p.2.im) he
  have first_core : ∀ {a b : ℝ}, a ∈ Icc 0 (π / 3) → b ∈ Icc (π / 3) (5 * π / 3) →
      turnX a = turnX b → turnY a = turnY b → a = b := by
    intro a b ha hb hxx hyy
    have := (turnX_mem ha).1
    have := turnX_le_two hb
    have ha' : a = π / 3 := eq_pi_div_three ha (by linarith)
    subst ha'
    exact eq_of_core ⟨le_rfl, by linarith [Real.pi_pos]⟩ hb hxx hyy
  have last_core : ∀ {a b : ℝ}, 2 * π - a ∈ Icc 0 (π / 3) → b ∈ Icc (π / 3) (5 * π / 3) →
      turnX a = turnX b → turnY a = turnY b → a = b := by
    intro a b ha hb hxx hyy
    have := (turnX_mem ha).1
    have := turnX_le_two hb
    have ha' : 2 * π - a = π / 3 := eq_pi_div_three ha (by linarith [(turnXY_two_pi_sub a).1])
    exact eq_of_core ⟨by linarith [Real.pi_pos], by linarith⟩ hb hxx hyy
  rcases halfTurn_cases hs with hs' | hs' | hs' <;> rcases halfTurn_cases ht with ht' | ht' | ht'
  · exact turnX_strictAntiOn.injOn hs' ht' hx
  · exact first_core hs' ht' hx hy
  · linarith [(turnY_mem hs').1, (turnY_mem ht').1, (turnXY_two_pi_sub t).2]
  · exact (first_core ht' hs' hx.symm hy.symm).symm
  · exact eq_of_core hs' ht' hx hy
  · exact (last_core ht' hs' hx.symm hy.symm).symm
  · linarith [(turnY_mem hs').1, (turnY_mem ht').1, (turnXY_two_pi_sub s).2]
  · exact last_core hs' ht' hx hy
  · have := turnX_strictAntiOn.injOn hs' ht'
      ((turnXY_two_pi_sub s).1.symm.trans (hx.trans (turnXY_two_pi_sub t).1))
    linarith

/-- The derivative of the half turn does not vanish on `[0, 2π]`. -/
theorem deriv_halfTurn_ne_zero {t : ℝ} (h : t ∈ Icc 0 (2 * π)) : deriv halfTurn t ≠ 0 := by
  have hd : HasDerivAt halfTurn (deriv halfTurn t) t :=
    ((contDiff_halfTurn.differentiable (by simp)) t).hasDerivAt
  have hre : HasDerivAt turnX (deriv halfTurn t).2.re t := by
    have := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t hd
    simpa [halfTurn, Function.comp_def] using this
  have him : HasDerivAt turnY (deriv halfTurn t).2.im t := by
    have := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t hd
    simpa [halfTurn, Function.comp_def] using this
  intro h0
  rcases halfTurn_cases h with h | h | h
  · obtain ⟨d, hd0, hd1⟩ := hasDerivAt_turnX_neg h
    have := hre.unique hd1
    rw [h0] at this
    simp at this
    linarith
  · have hc : cos t < 11 / 20 := by linarith [cos_le_half h]
    have hev : ∀ᶠ u in nhds t, turnCut u = 1 := by
      filter_upwards [(Real.continuous_cos.tendsto t).eventually (gt_mem_nhds hc)] with u hu
      exact turnCut_eq_one hu.le
    have hx' : HasDerivAt turnX (-(2 * sin t)) t := by
      have h1 : HasDerivAt (fun u => 1 + 2 * cos u) (-(2 * sin t)) t := by
        simpa using ((Real.hasDerivAt_cos t).const_mul (2 : ℝ)).const_add 1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu
      simp [turnX, hu]
    have hy' : HasDerivAt turnY (2 * cos t) t := by
      refine ((Real.hasDerivAt_sin t).const_mul (2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with u hu
      simp [turnY, hu]
    have a := hre.unique hx'
    have b := him.unique hy'
    rw [h0] at a b
    simp at a b
    have := Real.sin_sq_add_cos_sq t
    rw [a, b] at this
    norm_num at this
  · obtain ⟨d, hd0, hd1⟩ := hasDerivAt_turnX_neg h
    have h2 : HasDerivAt turnX (-d) t := by
      have := hd1.comp t ((hasDerivAt_id t).const_sub (2 * π))
      simp only [Function.comp_def, mul_neg, mul_one] at this
      exact this.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => (turnXY_two_pi_sub u).1)
    have := hre.unique h2
    rw [h0] at this
    simp at this
    linarith

end Clasper
