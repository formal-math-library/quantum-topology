import Canon.Lemmas.ComplementaryLemmas.Slice.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# An arc of the circle that is not symmetric

The arc `l ↦ exp(i (l + l² (1 - l²) / 4))`, `|l| ≤ 1`, has all properties of a slice of the trivial
subgroup of the circle but one: it is symmetric at the ends only.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.SliceExample

/-- The polynomial `l + l² (1 - l²) / 4`. -/
def skewPoly (l : ℝ) : ℝ := l + l ^ 2 * (1 - l ^ 2) / 4

/-- The number `l + l² (1 - l²) / 4` for `|l| ≤ 1`, and `l` for the other `l`. -/
def skewAngle (l : ℝ) : ℝ := if ‖l‖ < 1 then skewPoly l else l

theorem skewAngle_of_le {l : ℝ} (hl : ‖l‖ ≤ 1) : skewAngle l = skewPoly l := by
  rcases hl.lt_or_eq with h | h
  · exact if_pos h
  · rw [skewAngle, if_neg h.not_lt, skewPoly, ← sq_abs, ← Real.norm_eq_abs, h]
    ring

theorem hasDerivAt_skewPoly (l : ℝ) : HasDerivAt skewPoly (1 + (l / 2 - l ^ 3)) l := by
  have h : HasDerivAt skewPoly (1 + (2 * l * (1 - l ^ 2) + l ^ 2 * (-(2 * l))) / 4) l := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * l) l := by simpa using hasDerivAt_pow 2 l
    exact (hasDerivAt_id l).add ((h2.mul (h2.const_sub 1)).div_const 4)
  exact h.congr_deriv (by ring)

theorem skewPoly_sub (x y : ℝ) :
    skewPoly x - skewPoly y = (x - y) * (1 + (x + y) * (1 - x ^ 2 - y ^ 2) / 4) := by
  rw [skewPoly, skewPoly]
  ring

theorem skewPoly_lt {x y : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : x < y) :
    skewPoly x < skewPoly y := by
  have hp : 0 < 1 + (y + x) * (1 - y ^ 2 - x ^ 2) / 4 := by
    rw [Real.norm_eq_abs] at hx hy
    have h1 : |y + x| ≤ 2 := (abs_add_le y x).trans (by linarith)
    have h2 : |1 - y ^ 2 - x ^ 2| ≤ 1 := by
      have hx2 := (sq_le_one_iff_abs_le_one x).2 hx
      have hy2 := (sq_le_one_iff_abs_le_one y).2 hy
      rw [abs_le]
      constructor <;> linarith [sq_nonneg x, sq_nonneg y]
    have h3 : |(y + x) * (1 - y ^ 2 - x ^ 2)| ≤ 2 * 1 := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_two
    linarith [neg_abs_le ((y + x) * (1 - y ^ 2 - x ^ 2))]
  have := mul_pos (sub_pos.2 h) hp
  rw [← skewPoly_sub] at this
  linarith

theorem skewPoly_one : skewPoly 1 = 1 := by norm_num [skewPoly]

theorem skewPoly_neg_one : skewPoly (-1) = -1 := by norm_num [skewPoly]

theorem norm_skewPoly_le {l : ℝ} (hl : ‖l‖ ≤ 1) : ‖skewPoly l‖ ≤ 1 := by
  have h := hl
  rw [Real.norm_eq_abs, abs_le] at h ⊢
  constructor
  · rcases h.1.eq_or_lt with rfl | h'
    · exact skewPoly_neg_one.ge
    · exact skewPoly_neg_one.ge.trans (skewPoly_lt (by simp) hl h').le
  · rcases h.2.eq_or_lt with rfl | h'
    · exact skewPoly_one.le
    · exact (skewPoly_lt hl (by simp) h').le.trans skewPoly_one.le

/-- The arc `l ↦ exp(i (l + l² (1 - l²) / 4))`. -/
def skewArc (l : ℝ) : Circle := Circle.exp (skewAngle l)

theorem skewArc_of_le {l : ℝ} (hl : ‖l‖ ≤ 1) : skewArc l = Circle.exp (skewPoly l) := by
  rw [skewArc, skewAngle_of_le hl]

theorem skewArc_zero : skewArc 0 = 1 := by
  rw [skewArc_of_le (by simp), skewPoly]
  simp

theorem skewArc_neg {l : ℝ} (hl : 1 ≤ ‖l‖) : skewArc (-l) = (skewArc l)⁻¹ := by
  rw [skewArc, skewArc, skewAngle, skewAngle, norm_neg, if_neg hl.not_gt, if_neg hl.not_gt,
    Circle.exp_neg]

theorem contMDiffOn_skewArc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ skewArc (Metric.closedBall 0 1) := by
  have h : ContDiff ℝ ∞ skewPoly := by
    unfold skewPoly
    fun_prop
  exact ((contMDiff_circleExp.comp h.contMDiff).contMDiffOn).congr fun l hl =>
    skewArc_of_le (mem_closedBall_zero_iff.1 hl)

theorem hasMFDerivAt_exp_skewPoly (l : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun x => Circle.exp (skewPoly x - skewPoly l)) l
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (1 + (l / 2 - l ^ 3) : ℝ))) := by
  have h := (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) (skewPoly l - skewPoly l)
    |>.hasMFDerivAt
  have h' := HasMFDerivAt.comp (f := fun x => skewPoly x - skewPoly l) l h
    ((hasDerivAt_skewPoly l).sub_const (skewPoly l)).hasFDerivAt.hasMFDerivAt
  rwa [sub_self] at h'

theorem imaginaryPart_mfderiv_skewArc (v : ℝ) :
    imaginaryPart (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) skewArc 0 v) = v := by
  have h := (hasMFDerivAt_exp_skewPoly 0).congr_of_eventuallyEq (f₁ := skewArc) (by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [skewArc_of_le (mem_closedBall_zero_iff.1 hx), show skewPoly 0 = 0 by simp [skewPoly],
      sub_zero])
  rw [h.mfderiv]
  refine (imaginaryPart_mfderiv_exp _).trans ?_
  change v * (1 + ((0 : ℝ) / 2 - 0 ^ 3)) = v
  norm_num

theorem imaginaryPart_mfderivWithin_skewArc {l : ℝ} (hl : ‖l‖ ≤ 1) (v : ℝ) :
    imaginaryPart (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) (fun x => (skewArc l)⁻¹ * skewArc x)
      (Metric.closedBall 0 1) l v) = v * (1 + (l / 2 - l ^ 3)) := by
  have e : ∀ x, ‖x‖ ≤ 1 → (skewArc l)⁻¹ * skewArc x = Circle.exp (skewPoly x - skewPoly l) :=
    fun x hx => by
      rw [skewArc_of_le hl, skewArc_of_le hx, ← Circle.exp_neg, ← Circle.exp_add, neg_add_eq_sub]
  have h := (hasMFDerivAt_exp_skewPoly l).hasMFDerivWithinAt (s := Metric.closedBall 0 1)
  have h' := h.congr_of_eventuallyEq (f₁ := fun x => (skewArc l)⁻¹ * skewArc x)
    (eventually_nhdsWithin_of_forall fun x hx => e x (mem_closedBall_zero_iff.1 hx)) (e l hl)
  rw [h'.mfderivWithin (uniqueMDiffWithinAt_interval hl)]
  exact imaginaryPart_mfderiv_exp _

theorem skewSlope_ne_zero {l : ℝ} (hl : ‖l‖ ≤ 1) : 1 + (l / 2 - l ^ 3) ≠ 0 := by
  rw [Real.norm_eq_abs, abs_le] at hl
  intro h0
  nlinarith [sq_nonneg (l - 1), sq_nonneg (l + 1 / 2)]

theorem skewArc_injective {l l' : ℝ} (hl : ‖l‖ ≤ 1) (hl' : ‖l'‖ ≤ 1)
    (e : skewArc l = skewArc l') : l = l' := by
  rw [skewArc_of_le hl, skewArc_of_le hl'] at e
  have h : skewPoly l = skewPoly l' := arc_injective (c := 1) abs_one (norm_skewPoly_le hl)
    (norm_skewPoly_le hl') (by rw [arc, arc, one_mul, one_mul, e])
  rcases lt_trichotomy l l' with h' | h' | h'
  · exact absurd h (skewPoly_lt hl hl' h').ne
  · exact h'
  · exact absurd h (skewPoly_lt hl' hl h').ne'

theorem isOpen_skewArc_tube :
    IsOpen {g : Circle | ∃ q : ℝ × (⊥ : Subgroup Circle), ‖q.1‖ < 1 ∧ g = skewArc q.1 * q.2} := by
  convert isOpen_arc_tube abs_one using 1
  ext g
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(skewPoly q.1, q.2), ?_, by rw [skewArc_of_le hq.le, arc, one_mul]⟩
    have h := hq
    rw [Real.norm_eq_abs, abs_lt] at h ⊢
    exact ⟨skewPoly_neg_one.symm.trans_lt (skewPoly_lt (by simp) hq.le h.1),
      (skewPoly_lt hq.le (by simp) h.2).trans_eq skewPoly_one⟩
  · rintro ⟨q, hq, rfl⟩
    have hc : ContinuousOn skewPoly (Icc (-1) 1) := fun x _ =>
      (hasDerivAt_skewPoly x).continuousAt.continuousWithinAt
    rw [Real.norm_eq_abs, abs_lt] at hq
    obtain ⟨l, hl, e⟩ := intermediate_value_Ioo (by norm_num) hc
      (show q.1 ∈ Ioo (skewPoly (-1)) (skewPoly 1) by
        rw [skewPoly_neg_one, skewPoly_one]; exact hq)
    have hl' : ‖l‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; exact hl
    exact ⟨(l, q.2), hl', by rw [skewArc_of_le hl'.le, e, arc, one_mul]⟩

/-- The points of the arc at `1 / 2` and `-1 / 2` have different real parts. -/
theorem re_skewArc_half : (skewArc (-(1 / 2)) : ℂ).re ≠ (skewArc (1 / 2) : ℂ).re := by
  rw [skewArc_of_le (by norm_num), skewArc_of_le (by norm_num), Circle.coe_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have h1 : skewPoly (-(1 / 2)) = -(29 / 64) := by norm_num [skewPoly]
  have h2 : skewPoly (1 / 2) = 35 / 64 := by norm_num [skewPoly]
  rw [h1, h2, Real.cos_neg]
  have := Real.two_le_pi
  exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num)).ne'

end ComplementaryLemmas.SliceExample
