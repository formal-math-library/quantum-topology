import Canon.CobordismSingularities.Proofs.Excision.RadialPush

/-!
# Squeezing one coordinate into the band

An odd increasing diffeomorphism of the line onto an interval inside `(-1, 1)` which fixes a
neighbourhood of `0` and has slope at most one: `r ↦ r / √(1 + δ(r²))` for a smooth `δ ≥ 0` which
vanishes near `0` and exceeds `x - 1`.  Followed only as far as a bound and scaled by an amount in
`[0, 1]`, its difference from the identity is bounded, so it gives radial moves: with amount `1`
they take everything within the bound into the band, and with any amount they keep the band.

## Main definitions

* `CobordismSingularities.Excision.squeeze`: the diffeomorphism.
* `CobordismSingularities.Excision.squeezeMove u M`: the radial moves.

## Main results

* `CobordismSingularities.Excision.abs_squeeze_lt_one`, `deriv_squeeze_mem`.
* `CobordismSingularities.Excision.abs_squeezeMove_lt_one`: the moves take the bound into the band.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

/-- The delay: zero up to `1/8`, then rising to a distance less than one below the identity. -/
def squeezeDelay (x : ℝ) : ℝ :=
  (x - 1 / 8) * expNegInvGlue (8 * x - 1)

/-- The delay vanishes up to `1/8`. -/
theorem squeezeDelay_of_le {x : ℝ} (h : x ≤ 1 / 8) : squeezeDelay x = 0 := by
  rw [squeezeDelay, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The delay is not negative. -/
theorem squeezeDelay_nonneg (x : ℝ) : 0 ≤ squeezeDelay x := by
  rcases le_or_gt x (1 / 8) with h | h
  · rw [squeezeDelay_of_le h]
  · exact mul_nonneg (by linarith) (expNegInvGlue.nonneg _)

/-- The delay is smooth. -/
theorem contDiff_squeezeDelay : ContDiff ℝ ∞ squeezeDelay :=
  (contDiff_id.sub contDiff_const).mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The delay stays less than one below the identity. -/
theorem sub_one_lt_squeezeDelay (x : ℝ) : x - 1 < squeezeDelay x := by
  rcases le_or_gt x (1 / 8) with h | h
  · rw [squeezeDelay_of_le h]
    linarith
  · have h₀ : 0 < 8 * x - 1 := by linarith
    rw [squeezeDelay, expNegInvGlue, if_neg (not_le.2 h₀)]
    have h₂ : 1 - (8 * x - 1)⁻¹ ≤ Real.exp (-(8 * x - 1)⁻¹) := by
      linarith [Real.add_one_le_exp (-(8 * x - 1)⁻¹)]
    have h₃ : (x - 1 / 8) * (8 * x - 1)⁻¹ = 1 / 8 := by
      rw [← div_eq_mul_inv, div_eq_iff h₀.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ x - 1 / 8)]

/-- The delay does not fall, and its tangents meet the vertical axis above `-1`. -/
theorem deriv_squeezeDelay (x : ℝ) :
    0 ≤ deriv squeezeDelay x ∧ x * deriv squeezeDelay x - squeezeDelay x < 1 := by
  rcases le_or_gt x (1 / 8) with h | h
  · have hm : IsLocalMin squeezeDelay x := Eventually.of_forall fun y ↦ by
      rw [squeezeDelay_of_le h]
      exact squeezeDelay_nonneg y
    rw [hm.deriv_eq_zero, squeezeDelay_of_le h]
    norm_num
  · have h₀ : 0 < 8 * x - 1 := by linarith
    have e : squeezeDelay =ᶠ[𝓝 x] fun y ↦ (y - 1 / 8) * Real.exp (-(8 * y - 1)⁻¹) :=
      (eventually_gt_nhds h).mono fun y (hy : 1 / 8 < y) ↦ by
        rw [squeezeDelay, expNegInvGlue, if_neg (not_le.2 (by linarith))]
    have hd : HasDerivAt (fun y ↦ (y - 1 / 8) * Real.exp (-(8 * y - 1)⁻¹))
        (1 * Real.exp (-(8 * x - 1)⁻¹) + (x - 1 / 8) * (Real.exp (-(8 * x - 1)⁻¹) *
          -(-(8 * 1) / (8 * x - 1) ^ 2))) x :=
      ((hasDerivAt_id x).sub_const _).mul
        (((((hasDerivAt_id x).const_mul 8).sub_const 1).inv h₀.ne').neg.exp)
    rw [e.deriv_eq, hd.deriv, e.eq_of_nhds]
    set u := (8 * x - 1)⁻¹ with hu
    have hu₀ : 0 < u := inv_pos.2 h₀
    have hue : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      linarith [Real.add_one_le_exp u]
    have he₁ : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have key : (x - 1 / 8) * (Real.exp (-u) * -(-(8 * 1) / (8 * x - 1) ^ 2)) =
        Real.exp (-u) * u := by
      rw [hu, show x - 1 / 8 = (8 * x - 1) / 8 by ring]
      field_simp
    rw [key]
    have hxu : x * u = 1 / 8 + u / 8 := by linarith [inv_mul_cancel₀ h₀.ne']
    exact ⟨by positivity, by nlinarith [Real.exp_pos (-u)]⟩

/-- The squeeze of the line into the band. -/
def squeeze (r : ℝ) : ℝ :=
  r / √(1 + squeezeDelay (r ^ 2))

/-- The squeeze is odd. -/
theorem squeeze_neg (r : ℝ) : squeeze (-r) = -squeeze r := by
  rw [squeeze, squeeze, neg_sq, neg_div]

/-- The squeeze fixes a neighbourhood of `0`. -/
theorem squeeze_of_sq_le {r : ℝ} (h : r ^ 2 ≤ 1 / 8) : squeeze r = r := by
  simp [squeeze, squeezeDelay_of_le h]

/-- The squeeze takes the line into the band. -/
theorem abs_squeeze_lt_one (r : ℝ) : |squeeze r| < 1 := by
  have h := squeezeDelay_nonneg (r ^ 2)
  have hs : 0 < √(1 + squeezeDelay (r ^ 2)) := Real.sqrt_pos.2 (by linarith)
  rw [squeeze, abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith [sub_one_lt_squeezeDelay (r ^ 2)])

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_id.div ((contDiff_const.add (contDiff_squeezeDelay.comp (contDiff_id.pow 2))).sqrt
    fun r ↦ by
      show 1 + squeezeDelay (id r ^ 2) ≠ 0
      linarith [squeezeDelay_nonneg (id r ^ 2)])
    fun r ↦ (Real.sqrt_pos.2 (by linarith [squeezeDelay_nonneg (r ^ 2)])).ne'

/-- The slope of the squeeze is positive and at most one. -/
theorem deriv_squeeze_mem (r : ℝ) : deriv squeeze r ∈ Ioc (0 : ℝ) 1 := by
  have hnn := squeezeDelay_nonneg (r ^ 2)
  obtain ⟨hd₀, hd₁⟩ := deriv_squeezeDelay (r ^ 2)
  have hd : HasDerivAt squeezeDelay (deriv squeezeDelay (r ^ 2)) (r ^ 2) :=
    ((contDiff_squeezeDelay.differentiable (by simp)) _).hasDerivAt
  have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hne : (1 + squeezeDelay (r ^ 2)) ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun x : ℝ ↦ √(1 + squeezeDelay (x ^ 2)))
      (deriv squeezeDelay (r ^ 2) * (2 * r) / (2 * √(1 + squeezeDelay (r ^ 2)))) r :=
    ((HasDerivAt.comp (h₂ := squeezeDelay) (h := fun x : ℝ ↦ x ^ 2) r hd hq).const_add 1).sqrt hne
  set s := √(1 + squeezeDelay (r ^ 2)) with hs
  have hs₁ : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hss : s * s = 1 + squeezeDelay (r ^ 2) := Real.mul_self_sqrt (by linarith)
  have h₂ : HasDerivAt squeeze
      ((1 * s - r * (deriv squeezeDelay (r ^ 2) * (2 * r) / (2 * s))) / s ^ 2) r :=
    (hasDerivAt_id r).div h₁ (by positivity)
  rw [h₂.deriv, show (1 * s - r * (deriv squeezeDelay (r ^ 2) * (2 * r) / (2 * s))) / s ^ 2 =
    (1 + squeezeDelay (r ^ 2) - r ^ 2 * deriv squeezeDelay (r ^ 2)) / s ^ 3 by
      rw [← hss]; field_simp]
  refine ⟨div_pos (by linarith) (by positivity), (div_le_one (by positivity)).2 ?_⟩
  nlinarith [mul_nonneg (sq_nonneg r) hd₀, mul_le_mul_of_nonneg_left hs₁ (by linarith : 0 ≤ s * s)]

/-- The squeeze has its slope as derivative. -/
theorem hasDerivAt_squeeze (r : ℝ) : HasDerivAt squeeze (deriv squeeze r) r :=
  ((contDiff_squeeze.differentiable (by simp)) r).hasDerivAt

/-- The squeeze does not move points of positive sign outwards or across `0`. -/
theorem squeeze_mem_Icc {r : ℝ} (hr : 0 ≤ r) : squeeze r ∈ Icc 0 r := by
  have h := squeezeDelay_nonneg (r ^ 2)
  exact ⟨div_nonneg hr (Real.sqrt_nonneg _), div_le_self hr (Real.one_le_sqrt.2 (by linarith))⟩

/-- The bounded stand-in of a point: the point itself within the bound `M`. -/
def saturate (M : ℝ) (r : ℝ) : ℝ :=
  4 * M * squeeze (r / (4 * M))

/-- Within the bound the stand-in is the point. -/
theorem saturate_of_abs_le {M r : ℝ} (hM : 0 < M) (h : |r| ≤ M) : saturate M r = r := by
  have hb : |r / (4 * M)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * M), div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 hb
  rw [saturate, squeeze_of_sq_le (by nlinarith)]
  field_simp

/-- The distance of a point within the bound to its squeeze, continued to a bounded function. -/
def squeezeShift (M : ℝ) (r : ℝ) : ℝ :=
  saturate M r - squeeze (saturate M r)

/-- The stand-in is smooth. -/
theorem contDiff_saturate (M : ℝ) : ContDiff ℝ ∞ (saturate M) :=
  contDiff_const.mul (contDiff_squeeze.comp (contDiff_id.div_const _))

/-- The shift is smooth. -/
theorem contDiff_squeezeShift (M : ℝ) : ContDiff ℝ ∞ (squeezeShift M) :=
  (contDiff_saturate M).sub (contDiff_squeeze.comp (contDiff_saturate M))

/-- The slope of the shift lies in `[0, 1)`. -/
theorem deriv_squeezeShift_mem {M : ℝ} (hM : 0 < M) (r : ℝ) :
    deriv (squeezeShift M) r ∈ Ico (0 : ℝ) 1 := by
  have hs : HasDerivAt (saturate M) (deriv squeeze (r / (4 * M))) r := by
    have h := ((hasDerivAt_squeeze (r / (4 * M))).comp r
      ((hasDerivAt_id r).div_const (4 * M))).const_mul (4 * M)
    exact h.congr_deriv (by field_simp)
  obtain ⟨h₀, h₁⟩ := deriv_squeeze_mem (r / (4 * M))
  obtain ⟨h₂, h₃⟩ := deriv_squeeze_mem (saturate M r)
  have hd : HasDerivAt (squeezeShift M)
      (deriv squeeze (r / (4 * M)) -
        deriv squeeze (saturate M r) * deriv squeeze (r / (4 * M))) r :=
    hs.sub ((hasDerivAt_squeeze (saturate M r)).comp r hs)
  rw [hd.deriv]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The bounded squeeze: with an amount depending on the parameter, the shift towards the band
within a bound. -/
def squeezeMove {P : Type} [TopologicalSpace P] (u : C(P, unitInterval)) {M : ℝ} (hM : 0 < M) :
    RadialMove P where
  shift q := -((u q.2 : ℝ) * squeezeShift M q.1)
  isSmoothAlongFibres :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun q : ℝ × ℝ ↦ -(q.2 * squeezeShift M q.1))
      ((contDiff_snd.mul ((contDiff_squeezeShift M).comp contDiff_fst)).neg)
      (φ := fun s ↦ (u s : ℝ)) (continuous_subtype_val.comp u.continuous) univ
  shift_neg r s := by
    simp only [squeezeShift, saturate, neg_div, squeeze_neg, mul_neg, neg_sub_neg]
    ring
  speed_pos r s := by
    obtain ⟨h₀, h₁⟩ := deriv_squeezeShift_mem hM r
    have hd := (((contDiff_squeezeShift M).differentiable (by simp)) r).hasDerivAt.const_mul
      ((u s : ℝ))
    rw [show (fun x ↦ -((u s : ℝ) * squeezeShift M x)) =
      -(fun x ↦ (u s : ℝ) * squeezeShift M x) from rfl, hd.neg.deriv]
    nlinarith [(u s).2.1, (u s).2.2]
  bounded := ⟨4 * M + 1, fun q ↦ by
    have h₁ := abs_squeeze_lt_one (q.1 / (4 * M))
    have h₂ := abs_squeeze_lt_one (saturate M q.1)
    have h₃ : |squeezeShift M q.1| ≤ 4 * M + 1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ h₂.le)
      rw [saturate, abs_mul, abs_of_pos (by linarith : 0 < 4 * M)]
      exact mul_le_of_le_one_right (by linarith) h₁.le
    rw [abs_neg, abs_mul, abs_of_nonneg (u q.2).2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (u q.2).2.2).trans h₃⟩
  exists_fixed s₀ := ⟨min M (1 / 4), lt_min hM (by norm_num), Eventually.of_forall fun s r hr ↦ by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hr.trans (min_le_right _ _))
    rw [squeezeShift, saturate_of_abs_le hM (hr.trans (min_le_left _ _)),
      squeeze_of_sq_le (by nlinarith), sub_self, mul_zero, neg_zero]⟩

variable {P : Type} [TopologicalSpace P] {u : C(P, unitInterval)} {M : ℝ} (hM : 0 < M) (s : P)

/-- Within the bound a full amount is the squeeze. -/
theorem squeezeMove_eq_squeeze (h₁ : (u s : ℝ) = 1) {r : ℝ} (hr : |r| ≤ M) :
    (squeezeMove u hM).toFun s r = squeeze r := by
  simp only [RadialMove.toFun, squeezeMove, squeezeShift, h₁, saturate_of_abs_le hM hr]
  ring

/-- A full amount takes the points within the bound into the band. -/
theorem abs_squeezeMove_lt_one (h₁ : (u s : ℝ) = 1) {r : ℝ} (hr : |r| ≤ M) :
    |(squeezeMove u hM).toFun s r| < 1 :=
  squeezeMove_eq_squeeze hM s h₁ hr ▸ abs_squeeze_lt_one r

/-- Points are moved towards `0`. -/
theorem abs_squeezeMove_le (r : ℝ) : |(squeezeMove u hM).toFun s r| ≤ |r| := by
  rw [← RadialMove.toFun_abs]
  have hr := abs_nonneg r
  have hsat : 0 ≤ saturate M |r| :=
    mul_nonneg (by linarith) (squeeze_mem_Icc (div_nonneg hr (by linarith))).1
  refine add_le_of_nonpos_right (neg_nonpos.2 (mul_nonneg (u s).2.1 ?_))
  exact sub_nonneg.2 (squeeze_mem_Icc hsat).2

end CobordismSingularities.Excision

end
