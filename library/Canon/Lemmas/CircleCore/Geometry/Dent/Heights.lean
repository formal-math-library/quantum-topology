/-
A plain sheet with a dent over the disc of the bounding circle.
-/
import Canon.Lemmas.CircleCore.Geometry.Bowl.Heights

/-!
# The heights of a sheet with a dent

A plain sheet `t₁ = c - r x` has a dent. At the levels near `0` it consists of the bounding circle
and of a line beside it, at high levels only of a line. All this is on the scale of the bowl.

## Main definitions

* `AdditionalLemmas.CircleCore.Dent.plain`: the plain sheet.
* `AdditionalLemmas.CircleCore.Dent.dent`: the sheet with the dent.
* `AdditionalLemmas.CircleCore.Dent.part`: one of the two sides of a surface.

## Main results

* `AdditionalLemmas.CircleCore.Dent.dent_eq_iff`: the circle and the line.
* `AdditionalLemmas.CircleCore.Dent.exists_fderiv_dent_ne_zero`,
  `AdditionalLemmas.CircleCore.Dent.fderiv_dent_ne_zero`: regular levels and lines.
-/

open HigherFusion Set Real

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore.Dent

open Bowl

/-- The plain sheet. -/
def plain (q : ℝ × ℝ) : ℝ := 172 - 4 * across q

/-- The weight of the plain sheet: `0` over the disc and `1` outside the dent. -/
def weight (q : ℝ × ℝ) : ℝ := smoothTransition (8 * circleHeight q - 17 / 2)

/-- **The sheet with the dent.** -/
def dent (q : ℝ × ℝ) : ℝ := circleHeight q + weight q * (plain q - circleHeight q)

variable {q : ℝ × ℝ} {t : ℝ}

theorem weight_mem (q : ℝ × ℝ) : weight q ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem weight_of_le (h : circleHeight q ≤ 17 / 16) : weight q = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem weight_of_ge (h : 19 / 16 ≤ circleHeight q) : weight q = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem dent_of_le (h : circleHeight q ≤ 17 / 16) : dent q = circleHeight q := by
  rw [dent, weight_of_le h, zero_mul, add_zero]

theorem dent_of_ge (h : 19 / 16 ≤ circleHeight q) : dent q = plain q := by
  rw [dent, weight_of_ge h]
  ring

/-- The dent is small. -/
theorem abs_lt (h : circleHeight q ≤ 19 / 16) : |across q| < 42 ∧ |along q| < 42 := by
  rw [circleHeight_eq] at h
  exact ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (along q)]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (across q)]) (by norm_num)⟩

theorem plain_mem (h : circleHeight q ≤ 19 / 16) : plain q ∈ Ioo 4 340 := by
  have h₁ := _root_.abs_lt.1 (abs_lt h).1
  exact ⟨by unfold plain; linarith [h₁.2], by unfold plain; linarith [h₁.1]⟩

/-- In the dent the sheet is between the circle and the plain sheet. -/
theorem dent_mem (h : circleHeight q ≤ 19 / 16) : dent q ∈ Icc (circleHeight q) (plain q) := by
  have h₁ := weight_mem q
  have h₂ := (plain_mem h).1
  constructor <;> unfold dent <;> nlinarith [h₁.1, h₁.2]

theorem dent_le_plain (q : ℝ × ℝ) : dent q ≤ plain q := by
  rcases le_total (circleHeight q) (19 / 16) with h | h
  · exact (dent_mem h).2
  · exact (dent_of_ge h).le

theorem contDiff_circleHeight : ContDiff ℝ ∞ circleHeight :=
  circleHeight_eq_discHeight ▸ contDiff_discHeight _

theorem contDiff_across : ContDiff ℝ ∞ across := by
  unfold across
  fun_prop

theorem contDiff_plain : ContDiff ℝ ∞ plain :=
  contDiff_const.sub (contDiff_const.mul contDiff_across)

theorem contDiff_dent : ContDiff ℝ ∞ dent :=
  contDiff_circleHeight.add ((smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_circleHeight).sub contDiff_const)).mul
      (contDiff_plain.sub contDiff_circleHeight))

/-- **Near the lowest level** the sheet consists of the circle and the line. -/
theorem dent_eq_iff (ht : t ≤ 1) : dent q = t ↔ plain q = t ∨ circleHeight q = t := by
  rcases le_or_gt (circleHeight q) (17 / 16) with h | h
  · rw [dent_of_le h, or_iff_right]
    exact (ht.trans_lt (by linarith [(plain_mem (q := q) (by linarith)).1])).ne'
  rw [or_iff_left (by linarith)]
  rcases le_or_gt (circleHeight q) (19 / 16) with h' | h'
  · exact iff_of_false (by linarith [(dent_mem h').1]) (by linarith [(plain_mem h').1])
  · rw [dent_of_ge h'.le]

/-! ### Regular points -/

theorem hasDerivAt_smoothTransition (u : ℝ) : HasDerivAt smoothTransition
    (smoothTransition u * (1 - smoothTransition u) * (u⁻¹ ^ 2 + (1 - u)⁻¹ ^ 2)) u := by
  have h := smoothTransition.pos_denom u
  have h₁ := (hasDerivAt_expNegInvGlue (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
  refine ((hasDerivAt_expNegInvGlue u).div ((hasDerivAt_expNegInvGlue u).add h₁)
    h.ne').congr_deriv ?_
  simp only [smoothTransition, Function.comp_apply, Pi.add_apply]
  field_simp
  ring

/-- The weight of the circle in the derivative of the sheet. -/
def slope (q : ℝ × ℝ) : ℝ :=
  (1 - weight q) * (1 + 8 * weight q * ((8 * circleHeight q - 17 / 2)⁻¹ ^ 2 +
    (1 - (8 * circleHeight q - 17 / 2))⁻¹ ^ 2) * (plain q - circleHeight q))

theorem hasFDerivAt_dent (q : ℝ × ℝ) : HasFDerivAt dent
    (slope q • fderiv ℝ circleHeight q + weight q • fderiv ℝ plain q) q := by
  have h₁ := (contDiff_circleHeight.differentiable (by simp) q).hasFDerivAt
  have h₂ := (contDiff_plain.differentiable (by simp) q).hasFDerivAt
  have h₃ := (hasDerivAt_smoothTransition _).comp_hasFDerivAt q
    ((h₁.const_mul 8).sub_const (17 / 2))
  refine (h₁.add (h₃.mul (h₂.sub h₁))).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [slope, weight]
  ring

theorem hasDerivAt_across (q : ℝ × ℝ) : HasDerivAt (fun x => across (x, q.2)) 256 q.1 :=
  ((hasDerivAt_id q.1).const_mul (256 : ℝ)).congr_deriv (mul_one _)

theorem fderiv_plain (q : ℝ × ℝ) : fderiv ℝ plain q (1, 0) = -1024 :=
  fderiv_apply_fst (contDiff_plain.differentiable (by simp) q)
    ((((hasDerivAt_across q).const_mul 4).const_sub 172).congr_deriv (by norm_num))

theorem fderiv_dent_fst (q : ℝ × ℝ) :
    fderiv ℝ dent q (1, 0) = slope q * (across q / 2) - 1024 * weight q := by
  have h₁ : fderiv ℝ circleHeight q (1, 0) = across q / 2 :=
    fderiv_apply_fst (contDiff_circleHeight.differentiable (by simp) q) (by
      simp only [circleHeight_eq]
      refine (((((hasDerivAt_across q).pow 2).add_const (along q ^ 2)).div_const 1024).sub_const
        (1 / 2)).congr_deriv ?_
      ring)
  rw [(hasFDerivAt_dent q).fderiv]
  change slope q * fderiv ℝ circleHeight q (1, 0) + weight q * fderiv ℝ plain q (1, 0) = _
  rw [h₁, fderiv_plain]
  ring

theorem fderiv_dent_snd (q : ℝ × ℝ) : fderiv ℝ dent q (0, 1) = slope q * (along q / 2) := by
  have h : HasDerivAt (fun t => along (q.1, t)) 256 q.2 :=
    (((hasDerivAt_id q.2).sub_const (1 / 2)).const_mul (256 : ℝ)).congr_deriv (mul_one _)
  have h₁ : fderiv ℝ circleHeight q (0, 1) = along q / 2 :=
    fderiv_apply_snd (contDiff_circleHeight.differentiable (by simp) q) (by
      simp only [circleHeight_eq]
      refine ((((h.pow 2).const_add (across q ^ 2)).div_const 1024).sub_const
        (1 / 2)).congr_deriv ?_
      ring)
  have h₂ : fderiv ℝ plain q (0, 1) = 0 :=
    fderiv_apply_snd (contDiff_plain.differentiable (by simp) q) (hasDerivAt_const q.2 (plain q))
  rw [(hasFDerivAt_dent q).fderiv]
  change slope q * fderiv ℝ circleHeight q (0, 1) + weight q * fderiv ℝ plain q (0, 1) = _
  rw [h₁, h₂, mul_zero, add_zero]

theorem slope_pos (h : circleHeight q < 19 / 16) : 0 < slope q := by
  have h₁ := (weight_mem q).1
  have h₂ : 0 < plain q - circleHeight q := by linarith [(plain_mem h.le).1]
  exact mul_pos (sub_pos.2 (smoothTransition.lt_one_of_lt_one (by linarith))) (by positivity)

theorem slope_of_ge (h : 19 / 16 ≤ circleHeight q) : slope q = 0 := by
  rw [slope, weight_of_ge h, sub_self, zero_mul]

/-- **The falling side is regular.** -/
theorem fderiv_dent_neg (h : across q < 0) : fderiv ℝ dent q (1, 0) < 0 := by
  rw [fderiv_dent_fst]
  rcases lt_or_ge (circleHeight q) (19 / 16) with h₁ | h₁
  · linarith [mul_neg_of_pos_of_neg (slope_pos h₁) (by linarith : across q / 2 < 0),
      (weight_mem q).1]
  · rw [slope_of_ge h₁, weight_of_ge h₁]
    norm_num

/-- Where the sheet is not regular along `x`. -/
theorem of_fderiv_dent_eq_zero (h : fderiv ℝ dent q (1, 0) = 0) :
    circleHeight q < 19 / 16 ∧ 0 ≤ across q := by
  refine ⟨?_, not_lt.1 fun h₁ => (fderiv_dent_neg h₁).ne h⟩
  by_contra! h₁
  rw [fderiv_dent_fst, slope_of_ge h₁, weight_of_ge h₁] at h
  norm_num at h

/-- **In the middle there is only the falling side** at high levels. -/
theorem across_neg (h : 16 ≤ dent q) (h' : |along q| ≤ 8) : across q < 0 := by
  by_contra! h₁
  have h₂ : 16 ≤ 172 - 4 * across q := h.trans (dent_le_plain q)
  have h₃ : along q ^ 2 ≤ 8 ^ 2 := sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2
  have h₄ : circleHeight q ≤ 17 / 16 := by
    rw [circleHeight_eq]
    nlinarith
  rw [dent_of_le h₄] at h
  linarith

/-- **Regular lines** that cross the disc. -/
theorem fderiv_dent_ne_zero (h : dent q ∈ Icc 0 17) (h' : |along q| ∈ Icc 20 21) :
    fderiv ℝ dent q (1, 0) ≠ 0 := fun e => by
  obtain ⟨h₁, h₂⟩ := of_fderiv_dent_eq_zero e
  have h₃ : along q ^ 2 ∈ Icc (20 ^ 2) (21 ^ 2) :=
    ⟨(pow_le_pow_left₀ (by norm_num) h'.1 2).trans_eq (sq_abs _),
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h'.2 2)⟩
  have h₄ := circleHeight_eq q
  rw [fderiv_dent_fst] at e
  rcases le_or_gt (circleHeight q) (17 / 16) with h₅ | h₅
  · have h₆ := h.1
    rw [dent_of_le h₅] at h₆
    rw [slope, weight_of_le h₅] at e
    have h₇ : across q = 0 := by linarith
    rw [h₇] at h₄
    linarith [h₃.2]
  · have h₆ : 34 < across q := lt_of_pow_lt_pow_left₀ 2 h₂ (by linarith [h₃.2])
    have h₇ : across q < 73 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith [h₃.1])
    obtain ⟨h₈, h₉⟩ := weight_mem q
    have h₁₀ : 1 ≤ (8 * circleHeight q - 17 / 2)⁻¹ ^ 2 +
        (1 - (8 * circleHeight q - 17 / 2))⁻¹ ^ 2 :=
      le_add_of_le_of_nonneg (one_le_pow₀ ((one_le_inv₀ (by linarith)).2 (by linarith)))
        (sq_nonneg _)
    have h₁₁ : 9 ≤ (1 - weight q) * (plain q - circleHeight q) := by
      have h₁₂ : circleHeight q + weight q * (plain q - circleHeight q) ≤ 17 := h.2
      have h₁₃ : plain q = 172 - 4 * across q := rfl
      linarith
    have h₁₂ : 1 - weight q + 72 * weight q ≤ slope q := by
      rw [slope]
      nlinarith [mul_nonneg h₈ (by linarith : 0 ≤ (1 - weight q) * (plain q - circleHeight q)),
        mul_le_mul h₁₀ h₁₁ (by norm_num) (by linarith)]
    nlinarith

/-- **Regular levels.** -/
theorem exists_fderiv_dent_ne_zero (h : dent q ≤ -1 ∨ dent q ∈ Icc 0 1 ∨ 16 ≤ dent q) :
    ∃ v, fderiv ℝ dent q v ≠ 0 := by
  by_contra! e
  obtain ⟨h₁, h₂⟩ := of_fderiv_dent_eq_zero (e (1, 0))
  have h₃ : along q = 0 := by
    have h₃ := (fderiv_dent_snd q).symm.trans (e (0, 1))
    linarith [(mul_eq_zero.1 h₃).resolve_left (slope_pos h₁).ne']
  have h₄ := circleHeight_eq q
  rw [h₃] at h₄
  have h₅ : dent q < 16 := by
    by_contra! h₅
    exact h₂.not_gt (across_neg h₅ (by norm_num [h₃]))
  rcases le_or_gt (circleHeight q) (17 / 16) with h₆ | h₆
  · have h₇ := (fderiv_dent_fst q).symm.trans (e (1, 0))
    rw [slope, weight_of_le h₆] at h₇
    have h₈ : across q = 0 := by linarith
    rw [h₈] at h₄
    rw [dent_of_le h₆] at h h₅
    rcases h with h | h | h
    · linarith
    · linarith [h.1]
    · linarith
  · have h₇ := (dent_mem h₁.le).1
    rcases h with h | h | h
    · linarith
    · linarith [h.2]
    · linarith

/-! ### The sides of a surface -/

/-- The side of the surface `g` where `ε x` is negative. -/
def part (ε : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  g q - (200 + across q ^ 2) * smoothTransition (ε * across q)

/-- Surfaces that are low in the middle, so that they have two sides there. -/
structure HasSides (g : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  lt {q : ℝ × ℝ} : |along q| ≤ 21 → g q < 200 + across q ^ 2
  neg {q : ℝ × ℝ} : |along q| ≤ 21 → |across q| ≤ 1 → g q < 0

theorem circleHeight_neg (h : |along q| ≤ 21) (h' : |across q| ≤ 1) : circleHeight q < 0 := by
  rw [circleHeight_eq]
  nlinarith [sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2, sq_le_sq' (abs_le.1 h').1 (abs_le.1 h').2]

theorem hasSides_circleHeight : HasSides circleHeight where
  contDiff := contDiff_circleHeight
  lt {q} h := by
    rw [circleHeight_eq]
    nlinarith [sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2, sq_nonneg (across q)]
  neg := circleHeight_neg

theorem hasSides_dent : HasSides dent where
  contDiff := contDiff_dent
  lt {q} _ := by
    have h := dent_le_plain q
    unfold plain at h
    nlinarith [sq_nonneg (across q + 2)]
  neg h h' := by
    have h₁ := circleHeight_neg h h'
    rwa [dent_of_le (by linarith)]

variable {g : ℝ × ℝ → ℝ} {ε : ℝ}

theorem part_of_nonpos (h : ε * across q ≤ 0) : part ε g q = g q := by
  rw [part, smoothTransition.zero_of_nonpos h, mul_zero, sub_zero]

theorem part_eventuallyEq (h : ε * across q < 0) : part ε g =ᶠ[𝓝 q] g := by
  filter_upwards [(contDiff_const.mul contDiff_across).continuous.continuousAt.eventually
    (gt_mem_nhds h)] with p hp
  exact part_of_nonpos hp.le

namespace HasSides

variable (hg : HasSides g)

include hg

theorem contDiff_part : ContDiff ℝ ∞ (part ε g) :=
  hg.contDiff.sub ((contDiff_const.add (contDiff_across.pow 2)).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_across)))

theorem part_eq_iff (hε : |ε| = 1) (hq : |along q| ≤ 21) (ht : 0 ≤ t) :
    part ε g q = t ↔ ε * across q < 0 ∧ g q = t := by
  rcases lt_or_ge (ε * across q) 0 with h | h
  · rw [part_of_nonpos h.le, and_iff_right h]
  refine iff_of_false (fun e => ?_) fun e => h.not_gt e.1
  refine (ht.trans_eq e.symm).not_gt ?_
  rcases le_or_gt 1 (ε * across q) with h' | h'
  · rw [part, smoothTransition.one_of_one_le h']
    linarith [hg.lt hq]
  · have h₁ : |across q| = ε * across q := by rw [← abs_of_nonneg h, abs_mul, hε, one_mul]
    have h₂ : 0 ≤ (200 + across q ^ 2) * smoothTransition (ε * across q) :=
      mul_nonneg (by positivity) (smoothTransition.nonneg _)
    rw [part]
    linarith [hg.neg hq (h₁.trans_le h'.le)]

/-- **A surface consists of its two sides.** -/
theorem eq_iff (hq : |along q| ≤ 21) (ht : 0 ≤ t) :
    g q = t ↔ part 1 g q = t ∨ part (-1) g q = t := by
  rw [hg.part_eq_iff (by simp) hq ht, hg.part_eq_iff (by simp) hq ht, ← or_and_right,
    iff_and_self]
  intro e
  have h : across q ≠ 0 := fun h => (hg.neg hq (by norm_num [h])).not_ge (ht.trans_eq e.symm)
  rcases lt_or_gt_of_ne h with h | h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

end HasSides

/-- Near the lowest level only the falling side of the circle belongs to that of the sheet. -/
theorem part_dent_eq_iff (hq : |along q| ≤ 21) (ht : t ∈ Icc 0 1) :
    (part 1 dent q = t ↔ part 1 circleHeight q = t) ∧
      (part (-1) dent q = t ↔ part (-1) circleHeight q = t ∨ plain q = t) := by
  have h : |(-1 : ℝ)| = 1 := by simp
  have h₁ (e : plain q = t) : 0 < across q := by
    have h₂ : 172 - 4 * across q ≤ 1 := e.trans_le ht.2
    linarith
  rw [hasSides_dent.part_eq_iff abs_one hq ht.1, hasSides_dent.part_eq_iff h hq ht.1,
    hasSides_circleHeight.part_eq_iff abs_one hq ht.1, hasSides_circleHeight.part_eq_iff h hq ht.1,
    dent_eq_iff ht.2]
  refine ⟨and_congr_right fun h₂ => or_iff_right fun e => ?_, ?_⟩
  · linarith [h₁ e]
  · rw [and_or_left, or_comm]
    exact or_congr_right (and_iff_right_of_imp fun e => by linarith [h₁ e])

end AdditionalLemmas.CircleCore.Dent

end
