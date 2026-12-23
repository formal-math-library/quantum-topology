/-
A loop of homeomorphisms of the disc turning about a point off the middle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StagePattern

/-!
# Turning the disc about a point off its middle

The disc is the union of the circles about `(1 - l) / 2` of radius `l`, for `0 ≤ l ≤ 1`. Parametrised
from a point at most half a radius off their middle, and from `0` where this is possible, they
give new polar coordinates. Turning in them is a loop of homeomorphisms which turns the boundary
rigidly, keeps the small circles near `1 / 2` and moves the large circles linearly in the angle
about `0`.
-/

open Set Metric Topology

namespace DiscEmbedding

namespace StageHandle

noncomputable section

/-- The radius of the circle through a point. -/
def circleRadius (v : ℂ) : ℝ :=
  ((v.re - 1 / 2) / 2 + Real.sqrt ((v.re - 1 / 2) ^ 2 + 3 / 4 * v.im ^ 2)) * (4 / 3)

/-- The offset of the point from which the circle of radius `l` is parametrised. -/
def circleOffset (l : ℝ) : ℝ := max 0 (min ((1 - l) / 2) (l / 2))

/-- The vector to a point from the point from which its circle is parametrised. -/
def circleVector (v : ℂ) : ℂ :=
  v - (((1 - circleRadius v) / 2 - circleOffset (circleRadius v) : ℝ) : ℂ)

/-- The new polar coordinates. -/
def flatPoint (v : ℂ) : ℂ := (circleRadius v / ‖circleVector v‖) • circleVector v

/-- The distance along the direction `w` from the offset point to the circle. -/
def circleReach (l : ℝ) (w : ℂ) : ℝ :=
  circleOffset l * w.re + Real.sqrt (l ^ 2 - circleOffset l ^ 2 * w.im ^ 2)

/-- The point with given new polar coordinates. -/
def discPoint (f : ℂ) : ℂ :=
  (((1 - ‖f‖) / 2 - circleOffset ‖f‖ : ℝ) : ℂ) + circleReach ‖f‖ (‖f‖⁻¹ • f) • (‖f‖⁻¹ • f)

theorem circleOffset_nonneg (l : ℝ) : 0 ≤ circleOffset l := le_max_left _ _

theorem circleOffset_le_half {l : ℝ} (hl : 0 ≤ l) : circleOffset l ≤ l / 2 :=
  max_le (by linarith) (min_le_right _ _)

theorem circleRadius_sq (v : ℂ) :
    (v.re - (1 - circleRadius v) / 2) ^ 2 + v.im ^ 2 = circleRadius v ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ (v.re - 1 / 2) ^ 2 + 3 / 4 * v.im ^ 2 by positivity)
  simp only [circleRadius]
  linear_combination (-4 / 3) * h

theorem abs_le_two_circleRadius (v : ℂ) : |v.re - 1 / 2| ≤ 2 * circleRadius v := by
  have h : |v.re - 1 / 2| ≤ Real.sqrt ((v.re - 1 / 2) ^ 2 + 3 / 4 * v.im ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg v.im])
  have := neg_abs_le (v.re - 1 / 2)
  simp only [circleRadius]
  linarith [abs_nonneg (v.re - 1 / 2)]

theorem circleRadius_nonneg (v : ℂ) : 0 ≤ circleRadius v := by
  linarith [abs_le_two_circleRadius v, abs_nonneg (v.re - 1 / 2)]

theorem circleRadius_eq {v : ℂ} {l : ℝ} (hl : 0 ≤ l)
    (h : (v.re - (1 - l) / 2) ^ 2 + v.im ^ 2 = l ^ 2) : circleRadius v = l := by
  set L := circleRadius v with hL
  have h1 := circleRadius_sq v
  have h0 := circleRadius_nonneg v
  have h2 : (L - l) * (v.re - 1 / 2 - 3 / 4 * (L + l)) = 0 := by linear_combination h1 - h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · have hd : v.re - 1 / 2 = 3 / 4 * (L + l) := by linarith
    nlinarith [sq_nonneg v.im, sq_nonneg (L - l), h, h1]

theorem circleRadius_le_one {v : ℂ} (hv : ‖v‖ ≤ 1) : circleRadius v ≤ 1 := by
  have hs : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm v
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg v]
  have hr : v.re ≤ 1 := (Complex.re_le_norm v).trans hv
  have hq : Real.sqrt ((v.re - 1 / 2) ^ 2 + 3 / 4 * v.im ^ 2) ≤ 1 - v.re / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  simp only [circleRadius]
  linarith

theorem norm_sq_of_circle {v : ℂ} {l : ℝ}
    (h : (v.re - (1 - l) / 2) ^ 2 + v.im ^ 2 = l ^ 2) (hl : l ∈ Icc (0 : ℝ) 1) : ‖v‖ ≤ 1 := by
  have hr : v.re ≤ (1 - l) / 2 + l := by nlinarith [sq_nonneg v.im, hl.1]
  have h1 := Complex.sq_norm v
  rw [Complex.normSq_apply] at h1
  nlinarith [norm_nonneg v, hl.1, hl.2]

theorem continuous_circleRadius : Continuous circleRadius := by
  unfold circleRadius
  fun_prop

theorem continuous_circleVector : Continuous circleVector := by
  unfold circleVector circleOffset
  exact continuous_id.sub (Complex.continuous_ofReal.comp
    (((continuous_const.sub continuous_circleRadius).div_const _).sub (continuous_const.max
      (((continuous_const.sub continuous_circleRadius).div_const _).min
        (continuous_circleRadius.div_const _)))))

theorem norm_circleVector_ge (v : ℂ) : circleRadius v / 2 ≤ ‖circleVector v‖ := by
  set l := circleRadius v
  have hl := circleRadius_nonneg v
  have hz : ‖v - ((1 - l) / 2 : ℝ)‖ = l := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hl, Complex.sq_norm, Complex.normSq_apply,
      ← circleRadius_sq v]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have he : circleVector v = (v - ((1 - l) / 2 : ℝ)) + (circleOffset l : ℝ) := by
    simp only [circleVector, l]
    push_cast
    ring
  have := norm_sub_norm_le (v - ((1 - l) / 2 : ℝ)) (-(circleOffset l : ℂ))
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (circleOffset_nonneg l), hz,
    sub_neg_eq_add, ← he] at this
  linarith [circleOffset_le_half hl]

theorem circleVector_ne_zero {v : ℂ} (h : circleRadius v ≠ 0) : circleVector v ≠ 0 := fun h0 => by
  have := norm_circleVector_ge v
  rw [h0, norm_zero] at this
  exact h (le_antisymm (by linarith) (circleRadius_nonneg v))

theorem norm_flatPoint (v : ℂ) : ‖flatPoint v‖ = circleRadius v := by
  rcases eq_or_ne (circleRadius v) 0 with h | h
  · simp [flatPoint, h]
  · rw [flatPoint, norm_smul, Real.norm_of_nonneg (div_nonneg (circleRadius_nonneg v) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (circleVector_ne_zero h))]

theorem continuous_flatPoint : Continuous flatPoint := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne (circleRadius v) 0 with h | h
  · have h0 : flatPoint v = 0 := by simp [flatPoint, h]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_flatPoint]
    exact h ▸ continuous_circleRadius.tendsto v
  · exact (continuous_circleRadius.continuousAt.div continuous_circleVector.norm.continuousAt
      (norm_ne_zero_iff.2 (circleVector_ne_zero h))).smul continuous_circleVector.continuousAt

theorem circleReach_sq {l : ℝ} (hl : 0 ≤ l) {w : ℂ} (hw : ‖w‖ = 1) :
    (circleReach l w * w.re - circleOffset l) ^ 2 + (circleReach l w * w.im) ^ 2 = l ^ 2 := by
  have h1 := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h1
  have hnn : 0 ≤ l ^ 2 - circleOffset l ^ 2 * w.im ^ 2 := by
    nlinarith [circleOffset_le_half hl, circleOffset_nonneg l, sq_nonneg w.re, sq_nonneg w.im]
  have h := Real.sq_sqrt hnn
  simp only [circleReach]
  set k := circleOffset l
  set R := Real.sqrt (l ^ 2 - k ^ 2 * w.im ^ 2)
  linear_combination (-(k * w.re + R) ^ 2 + k ^ 2) * h1 + h

theorem circleReach_nonneg {l : ℝ} (hl : 0 ≤ l) {w : ℂ} (hw : ‖w‖ = 1) : 0 ≤ circleReach l w := by
  have h1 := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h1
  have hk := circleOffset_le_half hl
  have hk0 := circleOffset_nonneg l
  have : |circleOffset l * w.re| ≤ Real.sqrt (l ^ 2 - circleOffset l ^ 2 * w.im ^ 2) :=
    Real.abs_le_sqrt (by nlinarith)
  simp only [circleReach]
  linarith [neg_abs_le (circleOffset l * w.re)]

theorem flatPoint_discPoint {f : ℂ} (hf : ‖f‖ ≤ 1) : flatPoint (discPoint f) = f := by
  rcases eq_or_ne f 0 with rfl | h0
  · have e : discPoint 0 = ((1 / 2 : ℝ) : ℂ) := by
      simp [discPoint, circleOffset]
    have h : circleRadius (discPoint 0) = 0 := circleRadius_eq le_rfl (by rw [e]; simp)
    rw [flatPoint, h, zero_div, zero_smul]
  set l := ‖f‖
  have hl : 0 < l := norm_pos_iff.2 h0
  set w := l⁻¹ • f with hwdef
  have hw : ‖w‖ = 1 := by rw [hwdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl.ne']
  set T := circleReach l w
  have hv : discPoint f = (((1 - l) / 2 - circleOffset l : ℝ) : ℂ) + T • w := rfl
  have hr : circleRadius (discPoint f) = l := by
    refine circleRadius_eq hl.le ?_
    rw [hv, ← circleReach_sq hl.le hw]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hvec : circleVector (discPoint f) = T • w := by
    rw [circleVector, hr, hv, add_sub_cancel_left]
  have hT : T ≠ 0 := fun hT => by
    have h2 := norm_circleVector_ge (discPoint f)
    rw [hr, hvec, hT, zero_smul, norm_zero] at h2
    linarith
  rw [flatPoint, hr, hvec, norm_smul, hw, mul_one, Real.norm_of_nonneg (circleReach_nonneg hl.le hw),
    smul_smul, div_mul_cancel₀ _ hT, hwdef, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]

theorem discPoint_flatPoint (v : ℂ) : discPoint (flatPoint v) = v := by
  set l := circleRadius v
  have hn : ‖flatPoint v‖ = l := norm_flatPoint v
  rcases eq_or_ne l 0 with h | h
  · have h0 := circleRadius_sq v
    rw [show circleRadius v = 0 from h] at h0
    have e1 : v.re = 1 / 2 := by nlinarith [sq_nonneg v.im]
    have e2 : v.im = 0 := by nlinarith [sq_nonneg v.im]
    rw [discPoint, hn, h]
    apply Complex.ext <;> simp [circleOffset, e1, e2]
  have hl : 0 < l := lt_of_le_of_ne (circleRadius_nonneg v) (Ne.symm h)
  set a := circleVector v
  have ha : 0 < ‖a‖ := norm_pos_iff.2 (circleVector_ne_zero h)
  have hw : l⁻¹ • flatPoint v = ‖a‖⁻¹ • a := by
    rw [flatPoint, smul_smul]
    congr 1
    show l⁻¹ * (l / ‖a‖) = ‖a‖⁻¹
    field_simp
  have hT : circleReach l (‖a‖⁻¹ • a) = ‖a‖ := by
    have hw1 : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    set w := ‖a‖⁻¹ • a with hwdef
    have hav : a = ‖a‖ • w := by rw [hwdef, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have h1 := circleRadius_sq v
    have hre : v.re = (1 - l) / 2 - circleOffset l + ‖a‖ * w.re := by
      have := congrArg Complex.re hav
      simp only [Complex.smul_re, smul_eq_mul] at this
      have e : a.re = v.re - ((1 - l) / 2 - circleOffset l) := by
        simp [a, circleVector, l]
      linarith
    have him : v.im = ‖a‖ * w.im := by
      have := congrArg Complex.im hav
      simp only [Complex.smul_im, smul_eq_mul] at this
      rw [← this]
      simp [a, circleVector]
    rw [hre, him] at h1
    have h2 := circleReach_sq hl.le hw1
    have h3 := circleReach_nonneg hl.le hw1
    have hk := circleOffset_le_half hl.le
    have hk0 := circleOffset_nonneg l
    have hs := Complex.sq_norm w
    rw [hw1, Complex.normSq_apply] at hs
    set T := circleReach l w
    have h4 : (T - ‖a‖) * ((T + ‖a‖) * (w.re ^ 2 + w.im ^ 2) - 2 * circleOffset l * w.re) = 0 := by
      linear_combination h2 - h1
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · nlinarith [mul_nonneg h3 ha.le, sq_nonneg l, abs_le.1 (Complex.abs_re_le_norm w)]
  rw [discPoint, hn, hw, hT, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  simp [a, circleVector, l]

theorem discPoint_mem {f : ℂ} (hf : ‖f‖ ≤ 1) : ‖discPoint f‖ ≤ 1 := by
  have h := norm_flatPoint (discPoint f)
  rw [flatPoint_discPoint hf] at h
  exact norm_sq_of_circle (circleRadius_sq _) ⟨circleRadius_nonneg _, h ▸ hf⟩

theorem flatPoint_mem {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖flatPoint v‖ ≤ 1 :=
  (norm_flatPoint v).trans_le (circleRadius_le_one hv)

theorem continuousOn_discPoint : ContinuousOn discPoint (closedBall 0 1) := by
  have hb : BijOn flatPoint (closedBall 0 1) (closedBall 0 1) :=
    ⟨fun v hv => mem_closedBall_zero_iff.2 (flatPoint_mem (mem_closedBall_zero_iff.1 hv)),
      fun v _ w _ h => by rw [← discPoint_flatPoint v, h, discPoint_flatPoint],
      fun f hf => ⟨discPoint f,
        mem_closedBall_zero_iff.2 (discPoint_mem (mem_closedBall_zero_iff.1 hf)),
        flatPoint_discPoint (mem_closedBall_zero_iff.1 hf)⟩⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_of_bijOn (isCompact_closedBall _ _)
    continuous_flatPoint.continuousOn hb
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp h.symm.continuous).congr fun f => ?_
  show ((h.symm f : _) : ℂ) = discPoint f
  conv_rhs => rw [← h.apply_symm_apply f, hh, discPoint_flatPoint]

/-- Turning the disc by `τ` turns in the new coordinates. -/
def spinDisc (τ : ℝ) (v : ℂ) : ℂ := discPoint (unitPoint τ * flatPoint v)

theorem norm_unitPoint_mul (τ : ℝ) (b : ℂ) : ‖unitPoint τ * b‖ = ‖b‖ := by
  rw [norm_mul, norm_unitPoint, one_mul]

theorem unitPoint_add (s t : ℝ) : unitPoint (s + t) = unitPoint s * unitPoint t := by
  simp only [unitPoint, AddCircle.coe_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem unitPoint_zero : unitPoint 0 = 1 := by simp [unitPoint]

theorem spinDisc_mem (τ : ℝ) {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖spinDisc τ v‖ ≤ 1 :=
  discPoint_mem ((norm_unitPoint_mul τ _).trans_le (flatPoint_mem hv))

theorem spinDisc_spinDisc (s t : ℝ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    spinDisc s (spinDisc t v) = spinDisc (s + t) v := by
  rw [spinDisc, spinDisc, flatPoint_discPoint ((norm_unitPoint_mul t _).trans_le (flatPoint_mem hv)),
    ← mul_assoc, ← unitPoint_add]
  rfl

theorem spinDisc_int (n : ℤ) (v : ℂ) : spinDisc n v = v := by
  have h : unitPoint (n : ℝ) = 1 := by simpa [unitPoint_zero] using unitPoint_add_int 0 n
  rw [spinDisc, h, one_mul, discPoint_flatPoint]

theorem circleRadius_spinDisc (τ : ℝ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    circleRadius (spinDisc τ v) = circleRadius v := by
  rw [← norm_flatPoint, spinDisc,
    flatPoint_discPoint ((norm_unitPoint_mul τ _).trans_le (flatPoint_mem hv)),
    norm_unitPoint_mul, norm_flatPoint]

theorem continuousOn_spinDisc :
    ContinuousOn (fun p : ℝ × ℂ => spinDisc p.1 p.2) (univ ×ˢ closedBall 0 1) := by
  refine continuousOn_discPoint.comp ?_ fun p hp => mem_closedBall_zero_iff.2
    ((norm_unitPoint_mul p.1 _).trans_le (flatPoint_mem (mem_closedBall_zero_iff.1 hp.2)))
  refine (Continuous.mul ?_ (continuous_flatPoint.comp continuous_snd)).continuousOn
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    ((AddCircle.continuous_mk' 1).comp continuous_fst))

/-- On the circles of radius at least `1 / 2` the turning is the rigid one in the angle about `0`. -/
theorem exists_spinDisc_eq_smul (τ : ℝ) {v : ℂ} (hv : ‖v‖ ≤ 1) (hl : 1 / 2 ≤ circleRadius v) :
    ∃ r : ℝ, 0 < r ∧ spinDisc τ v = r • (unitPoint τ * v) := by
  set l := circleRadius v
  have h1 := circleRadius_le_one hv
  have hoff : ∀ {w : ℂ}, circleRadius w = l → circleVector w = w := fun {w} hw => by
    rw [circleVector, hw, circleOffset, min_eq_left (by linarith), max_eq_right (by linarith),
      sub_self, Complex.ofReal_zero, sub_zero]
  have e := circleRadius_spinDisc τ hv
  have hF : flatPoint (spinDisc τ v) = unitPoint τ * flatPoint v :=
    flatPoint_discPoint ((norm_unitPoint_mul τ _).trans_le (flatPoint_mem hv))
  rw [flatPoint, e, hoff e, flatPoint, hoff rfl] at hF
  have hpos : ∀ {w : ℂ}, circleRadius w = l → 0 < ‖w‖ := fun {w} hw => by
    have := norm_circleVector_ge w
    rw [hoff hw, hw] at this
    linarith
  have hv0 : 0 < ‖v‖ := hpos rfl
  have hw0 : 0 < ‖spinDisc τ v‖ := hpos e
  refine ⟨‖spinDisc τ v‖ / ‖v‖, div_pos hw0 hv0, ?_⟩
  have := congrArg (fun x => (‖spinDisc τ v‖ / l) • x) hF
  simp only [smul_smul] at this
  rw [show ‖spinDisc τ v‖ / l * (l / ‖spinDisc τ v‖) = 1 by field_simp, one_smul] at this
  refine this.trans ?_
  rw [mul_smul_comm, smul_smul]
  congr 1
  show ‖spinDisc τ v‖ / l * (l / ‖v‖) = _
  field_simp

/-- On the boundary the turning is rigid. -/
theorem spinDisc_of_norm_eq_one (τ : ℝ) {v : ℂ} (hv : ‖v‖ = 1) :
    spinDisc τ v = unitPoint τ * v := by
  have hs : v.re ^ 2 + v.im ^ 2 = 1 := by
    have := Complex.sq_norm v
    rw [hv, Complex.normSq_apply] at this
    linarith
  have hl : circleRadius v = 1 := circleRadius_eq zero_le_one (by linarith)
  have he := circleRadius_spinDisc τ hv.le
  have h1 := circleRadius_sq (spinDisc τ v)
  rw [he, hl] at h1
  have hn : ‖spinDisc τ v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    linarith
  obtain ⟨r, hr, e⟩ := exists_spinDisc_eq_smul τ hv.le (by rw [hl]; norm_num)
  have := congrArg norm e
  rw [hn, norm_smul, norm_unitPoint_mul, hv, mul_one, Real.norm_of_nonneg hr.le] at this
  rw [e, ← this, one_smul]

/-- The circles near `1 / 2` lie to the right, well off the middle and steep. -/
theorem spinDisc_near (τ : ℝ) {v : ℂ} (hv : ‖v‖ ≤ 1) (hl : circleRadius v ≤ 1 / 10) :
    7 / 20 ≤ (spinDisc τ v).re ∧ |(spinDisc τ v).im| ≤ 1 / 10 := by
  have h := circleRadius_sq (spinDisc τ v)
  rw [circleRadius_spinDisc τ hv] at h
  have h0 := circleRadius_nonneg v
  constructor
  · nlinarith [sq_nonneg (spinDisc τ v).im]
  · exact abs_le.2 ⟨by nlinarith [sq_nonneg ((spinDisc τ v).re - (1 - circleRadius v) / 2)],
      by nlinarith [sq_nonneg ((spinDisc τ v).re - (1 - circleRadius v) / 2)]⟩

end

end StageHandle

end DiscEmbedding
