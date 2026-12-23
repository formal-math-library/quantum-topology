/-
The checkerboard colouring of the kink and the directions of its two smoothings.
-/
import Canon.Lemmas.Diagram.KinkCube.Ball
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The checkerboard colouring of the kink

The insides of the two lobes are black and the rest of the plane is white.  The lobes are cut out
by the inequality `W ^ 2 * blend a < U ^ 2 * a` with `a = 1 - U ^ 2 / 4` and `U ^ 2 < 4`.  Outside
the ball of the crossing both smoothings run with black on the left.

## Main results

* `Diagram.KinkCube.eventually_lobeColour_eq`: the colouring is locally constant off the kink.
* `Diagram.KinkCube.lobeColour_oneCurve`, `Diagram.KinkCube.lobeColour_zeroCurve`: the sides.
* `Diagram.KinkCube.lobeColour_crossCurve`: the two sides of the kink have different colours.
-/

open Set Metric Real Knot Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

namespace KinkCube

/-- The function whose sign cuts out the lobes. -/
def lobeFun (U W : ℝ) : ℝ := U ^ 2 * (1 - U ^ 2 / 4) - W ^ 2 * blend (1 - U ^ 2 / 4)

/-- The checkerboard colouring of the kink: the insides of the lobes are black. -/
def lobeColour (x : EuclideanSpace ℝ (Fin 2)) : Bool :=
  decide (x 0 ^ 2 < 4 ∧ 0 < lobeFun (x 0) (x 1))

/-- The function of the lobes vanishes on the kink and on its mirror images. -/
theorem lobeFun_apply_curve (τ : ℝ) {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    lobeFun (a * kinkU τ) (b * (kinkU τ * kinkQ τ)) = 0 := by
  rw [lobeFun, mul_pow, mul_pow, mul_pow, ha, hb, one_mul, one_mul, ← cos_sq_eq, kinkQ,
    roundSign_sq_eq, mul_assoc, div_mul_cancel₀ _ (blend_pos (sq_nonneg _)).ne', sub_self]

/-- A zero of the function over `U ^ 2 ≤ 4` lies on the kink. -/
theorem mem_range_of_lobeFun_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ^ 2 ≤ 4)
    (h : lobeFun (x 0) (x 1) = 0) : x ∈ vertProj '' crossKnot.carrier := by
  have h1 : |x 0 / 2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hsin : sin (arcsin (x 0 / 2)) = x 0 / 2 := sin_arcsin h2 h3
  have hu : kinkU (arcsin (x 0 / 2)) = x 0 := by rw [kinkU, hsin]; ring
  have hW : x 1 ^ 2 = (x 0 * kinkQ (arcsin (x 0 / 2))) ^ 2 := by
    have hpos := blend_pos (sq_nonneg (cos (arcsin (x 0 / 2))))
    rw [mul_pow, kinkQ, roundSign_sq_eq, cos_sq_eq, hu, ← mul_div_assoc]
    rw [cos_sq_eq, hu] at hpos
    rw [lobeFun, sub_eq_zero] at h
    rw [h, mul_div_assoc, div_self hpos.ne', mul_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hW with hW | hW
  · refine ⟨crossCurve (arcsin (x 0 / 2)), mem_carrier_crossKnot.2 ⟨_, rfl⟩, ?_⟩
    ext k
    fin_cases k <;> simp [vertProj, crossCurve, hu, hW]
  · refine ⟨crossCurve (-(arcsin (x 0 / 2)) + π), mem_carrier_crossKnot.2 ⟨_, rfl⟩, ?_⟩
    ext k
    fin_cases k <;> simp [vertProj, crossCurve, hu, hW]

/-- The function of the lobes is continuous. -/
theorem continuous_lobeFun :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) => lobeFun (x 0) (x 1) := by
  have hb : Continuous blend := contDiff_blend.continuous
  unfold lobeFun
  fun_prop

/-- The colouring is locally constant off the kink. -/
theorem eventually_lobeColour_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ vertProj '' crossKnot.carrier) : ∀ᶠ y in 𝓝 x, lobeColour y = lobeColour x := by
  have hc0 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0 ^ 2) x :=
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 ^ 2).continuousAt
  have hcF := (continuous_lobeFun).continuousAt (x := x)
  rcases lt_trichotomy (x 0 ^ 2) 4 with h | h | h
  · rcases lt_trichotomy (lobeFun (x 0) (x 1)) 0 with hF | hF | hF
    · filter_upwards [hcF.eventually_lt continuousAt_const hF] with y hy
      simp [lobeColour, hF.not_gt, hy.not_gt]
    · exact absurd (mem_range_of_lobeFun_eq_zero h.le hF) hx
    · filter_upwards [continuousAt_const.eventually_lt hcF hF,
        hc0.eventually_lt continuousAt_const h] with y hy hy0
      simp [lobeColour, hF, hy, h, hy0]
  · have hne : lobeFun (x 0) (x 1) ≠ 0 := fun hF => hx (mem_range_of_lobeFun_eq_zero h.le hF)
    have hF : lobeFun (x 0) (x 1) < 0 := by
      refine lt_of_le_of_ne ?_ hne
      rw [lobeFun, h]
      norm_num
      exact mul_nonneg (sq_nonneg _) (blend_pos le_rfl).le
    filter_upwards [hcF.eventually_lt continuousAt_const hF] with y hy
    simp [lobeColour, h, hy.not_gt]
  · filter_upwards [continuousAt_const.eventually_lt hc0 h] with y hy
    simp [lobeColour, h.not_gt, hy.not_gt]

/-- The derivative of the function along a plane curve. -/
theorem hasDerivAt_lobeFun {X Y : ℝ → ℝ} {t dX dY : ℝ} (hX : HasDerivAt X dX t)
    (hY : HasDerivAt Y dY t) :
    HasDerivAt (fun s => lobeFun (X s) (Y s))
      ((2 * X t * (1 - X t ^ 2 / 4) - X t ^ 3 / 2 +
          Y t ^ 2 * deriv blend (1 - X t ^ 2 / 4) * (X t / 2)) * dX +
        -2 * Y t * blend (1 - X t ^ 2 / 4) * dY) t := by
  have hA : HasDerivAt (fun s => 1 - X s ^ 2 / 4) _ t := ((hX.pow 2).div_const 4).const_sub 1
  have hG : HasDerivAt (fun s => blend (1 - X s ^ 2 / 4)) _ t :=
    HasDerivAt.comp (h₂ := blend) t (contDiff_blend.differentiable (by simp) _).hasDerivAt hA
  refine (((hX.pow 2).mul hA).sub ((hY.pow 2).mul hG)).congr_deriv ?_
  simp
  ring

/-- A function with a zero and a positive derivative there is positive just after and negative
just before. -/
theorem exists_pos_forall_sign {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0)
    (hpos : 0 < f') : ∃ ε > 0, ∀ r ∈ Ioo 0 ε, 0 < f r ∧ f (-r) < 0 := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun r hr => ⟨?_, ?_⟩⟩
  · have h1 := h (y := r) (by rw [Real.dist_0_eq_abs, abs_of_pos hr.1]; exact hr.2) hr.1.ne'
    rw [slope_def_field, h0, sub_zero, sub_zero] at h1
    exact (div_pos_iff_of_pos_right hr.1).1 h1
  · have h1 := h (y := -r) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos hr.1]; exact hr.2)
      (neg_ne_zero.2 hr.1.ne')
    rw [slope_def_field, h0, sub_zero, sub_zero] at h1
    rcases div_pos_iff.1 h1 with h2 | h2
    · linarith [h2.2, hr.1]
    · exact h2.1

/-- Along the curve `τ ↦ (a u, b u q)` with `a b u < 0`, away from the double point, black is on
the left and white on the right. -/
theorem lobeColour_sides {a b τ lam q' : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : a * b * kinkU τ < 0) (hlam : 0 < lam)
    (hq : HasDerivAt kinkQ q' τ) :
    ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε,
      lobeColour !₂[a * kinkU τ + r * -(lam * (b * (2 * cos τ * kinkQ τ + kinkU τ * q'))),
          b * (kinkU τ * kinkQ τ) + r * (lam * (a * (2 * cos τ)))] = true ∧
      lobeColour !₂[a * kinkU τ - r * -(lam * (b * (2 * cos τ * kinkQ τ + kinkU τ * q'))),
          b * (kinkU τ * kinkQ τ) - r * (lam * (a * (2 * cos τ)))] = false := by
  set v₀ := lam * (a * (2 * cos τ)) with hv₀
  set v₁ := lam * (b * (2 * cos τ * kinkQ τ + kinkU τ * q')) with hv₁
  by_cases hc : cos τ = 0
  · -- the tip of a lobe
    have hq' : q' = 3 * -sin τ := hq.unique (hasDerivAt_kinkQ_of_cos_eq_zero hc)
    have hS : sin τ ^ 2 = 1 := by rw [sin_sq, hc]; ring
    have hq0 : kinkQ τ = 0 := by rw [kinkQ, hc, roundSign_zero]
    have hu4 : (a * kinkU τ) ^ 2 = 4 := by rw [mul_pow, ha, kinkU, mul_pow, hS]; norm_num
    have hv0 : v₀ = 0 := by rw [hv₀, hc]; ring
    have hv1 : v₁ = -(6 * lam * b) := by
      rw [hv₁, hc, hq', kinkU, hq0]
      linear_combination (-6 * lam * b) * hS
    simp only [hv0, hq0, mul_zero, add_zero, sub_zero]
    rcases mul_self_eq_mul_self_iff.1 (show b * b = 1 * 1 by linarith) with rfl | rfl
    · have e : a * kinkU τ = -2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hu4.trans (show (4 : ℝ) = 2 ^ 2 by norm_num)) with e | e
        · linarith
        · exact e
      refine ⟨2 / (6 * lam), by positivity, fun r hr => ?_⟩
      have hr2 : r * (6 * lam) < 2 := (lt_div_iff₀ (by positivity)).1 hr.2
      have hr0 : 0 < r * (6 * lam) := mul_pos hr.1 (by positivity)
      constructor
      · have h4 : (a * kinkU τ + r * -v₁) ^ 2 < 4 := by rw [e, hv1]; nlinarith
        have h0 : 0 < (a * kinkU τ + r * -v₁) ^ 2 := by rw [e, hv1]; nlinarith
        simp [lobeColour, lobeFun]
        exact ⟨by simpa [mul_neg, ← sub_eq_add_neg] using h4,
          mul_pos (by simpa [mul_neg, ← sub_eq_add_neg] using h0) (by
            simp [mul_neg, ← sub_eq_add_neg] at h4; linarith)⟩
      · have h4 : 4 < (a * kinkU τ - r * -v₁) ^ 2 := by rw [e, hv1]; nlinarith
        simp [lobeColour]
        intro h5
        simp at h4
        linarith
    · have e : a * kinkU τ = 2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hu4.trans (show (4 : ℝ) = 2 ^ 2 by norm_num)) with e | e
        · exact e
        · linarith
      refine ⟨2 / (6 * lam), by positivity, fun r hr => ?_⟩
      have hr2 : r * (6 * lam) < 2 := (lt_div_iff₀ (by positivity)).1 hr.2
      have hr0 : 0 < r * (6 * lam) := mul_pos hr.1 (by positivity)
      constructor
      · have h4 : (a * kinkU τ + r * -v₁) ^ 2 < 4 := by rw [e, hv1]; nlinarith
        have h0 : 0 < (a * kinkU τ + r * -v₁) ^ 2 := by rw [e, hv1]; nlinarith
        simp [lobeColour, lobeFun]
        exact ⟨by simpa [mul_neg, ← sub_eq_add_neg] using h4,
          mul_pos (by simpa [mul_neg, ← sub_eq_add_neg] using h0) (by
            simp [mul_neg, ← sub_eq_add_neg] at h4; linarith)⟩
      · have h4 : 4 < (a * kinkU τ - r * -v₁) ^ 2 := by rw [e, hv1]; nlinarith
        simp [lobeColour]
        intro h5
        simp at h4
        linarith
  · -- a point where the curve is not vertical in the plane
    have hX : HasDerivAt (fun s => a * kinkU s) (a * (2 * cos τ)) τ :=
      (hasDerivAt_kinkU τ).const_mul a
    have hY : HasDerivAt (fun s => b * (kinkU s * kinkQ s))
        (b * (2 * cos τ * kinkQ τ + kinkU τ * q')) τ := ((hasDerivAt_kinkU τ).mul hq).const_mul b
    have hcurve := hasDerivAt_lobeFun hX hY
    have hzero : HasDerivAt (fun s => lobeFun (a * kinkU s) (b * (kinkU s * kinkQ s))) 0 τ :=
      (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => lobeFun_apply_curve s ha hb)
    have horth := hcurve.unique hzero
    have hX' : HasDerivAt (fun r => a * kinkU τ + r * -v₁) (-v₁) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-v₁)).const_add (a * kinkU τ)
    have hY' : HasDerivAt (fun r => b * (kinkU τ * kinkQ τ) + r * v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₀).const_add (b * (kinkU τ * kinkQ τ))
    have hline := hasDerivAt_lobeFun hX' hY'
    simp only [zero_mul, add_zero] at hline
    set FU := 2 * (a * kinkU τ) * (1 - (a * kinkU τ) ^ 2 / 4) - (a * kinkU τ) ^ 3 / 2 +
      (b * (kinkU τ * kinkQ τ)) ^ 2 * deriv blend (1 - (a * kinkU τ) ^ 2 / 4) *
        (a * kinkU τ / 2) with hFU
    set FW := -2 * (b * (kinkU τ * kinkQ τ)) * blend (1 - (a * kinkU τ) ^ 2 / 4) with hFW
    have harg : 1 - (a * kinkU τ) ^ 2 / 4 = cos τ ^ 2 := by rw [cos_sq_eq, mul_pow, ha, one_mul]
    have hFWv : 0 < FW * v₀ := by
      have hpos : 0 < -(a * b * kinkU τ) * (cos τ * kinkQ τ) *
          blend (cos τ ^ 2) * (4 * lam) :=
        mul_pos (mul_pos (mul_pos (neg_pos.2 hab) (mul_roundSign_pos hc))
          (blend_pos (sq_nonneg _))) (by positivity)
      rw [hFW, harg, hv₀]
      linarith
    have horth' : FU * v₀ + FW * v₁ = 0 := by
      rw [hv₀, hv₁]
      linear_combination lam * horth
    have hkey : (FU * -v₁ + FW * v₀) * (FW * v₀) = FW ^ 2 * (v₀ ^ 2 + v₁ ^ 2) := by
      linear_combination (-FW * v₁) * horth'
    have hd : 0 < FU * -v₁ + FW * v₀ := by
      refine pos_of_mul_pos_left ?_ hFWv.le
      rw [hkey]
      have : FW ≠ 0 := left_ne_zero_of_mul hFWv.ne'
      have : v₀ ≠ 0 := right_ne_zero_of_mul hFWv.ne'
      positivity
    obtain ⟨ε, hε, hsign⟩ := exists_pos_forall_sign hline (by
      simpa using lobeFun_apply_curve τ ha hb) hd
    have hlt : (a * kinkU τ) ^ 2 < 4 := by
      have : 0 < cos τ ^ 2 := by positivity
      linarith
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      ((hX'.continuousAt.pow 2).eventually_lt (g := fun _ => (4 : ℝ)) continuousAt_const
        (by simpa using hlt))
    refine ⟨min ε δ, lt_min hε hδ, fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := hsign r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have h3 := hδ' (y := r) (by
      rw [Real.dist_0_eq_abs, abs_of_pos hr.1]; exact hr.2.trans_le (min_le_right _ _))
    simp only [neg_mul, mul_neg, neg_neg, Pi.pow_apply] at h1 h2 h3
    constructor
    · simp [lobeColour]
      exact ⟨h3, h1⟩
    · simp [lobeColour]
      intro _
      simp only [← sub_eq_add_neg] at h2
      exact h2.le

/-- Outside the ball the band knot runs with black on the left. -/
theorem lobeColour_oneCurve {t : ℝ} (ht : oneCurve t ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε,
      lobeColour (vertProj (oneCurve t) +
          r • !₂[-vertProj (deriv oneCurve t) 1, vertProj (deriv oneCurve t) 0]) = true ∧
      lobeColour (vertProj (oneCurve t) -
          r • !₂[-vertProj (deriv oneCurve t) 1, vertProj (deriv oneCurve t) 0]) = false := by
  rw [oneCurve_mem_ball_iff, not_le] at ht
  rw [← deriv_vertProj_comp (contDiff_oneCurve.differentiable (by simp) t)]
  have hne := kinkU_ne_zero_of_lt ht
  have hq : HasDerivAt kinkQ (deriv kinkQ t) t :=
    (contDiff_kinkQ.differentiable (by simp) t).hasDerivAt
  obtain ⟨b, hb, hbu, hev⟩ : ∃ b : ℝ, b ^ 2 = 1 ∧ 0 < b * kinkU t ∧
      (fun s => roundAbs (kinkU s)) =ᶠ[𝓝 t] fun s => b * kinkU s := by
    have hev1 : ∀ᶠ s in 𝓝 t, 1 / 3 < kinkU s ^ 2 :=
      continuousAt_const.eventually_lt (contDiff_kinkU.continuous.pow 2).continuousAt ht
    have hcu : ContinuousAt kinkU t := contDiff_kinkU.continuous.continuousAt
    rcases hne.lt_or_gt with h | h
    · refine ⟨-1, by norm_num, by linarith, ?_⟩
      filter_upwards [hev1, hcu.eventually_lt continuousAt_const h] with s h1 h2
      rw [roundAbs_of_le (by linarith), abs_of_neg h2, neg_one_mul]
    · refine ⟨1, by norm_num, by linarith, ?_⟩
      filter_upwards [hev1, continuousAt_const.eventually_lt hcu h] with s h1 h2
      rw [roundAbs_of_le (by linarith), abs_of_pos h2, one_mul]
  obtain ⟨ε, hε, h⟩ := lobeColour_sides (a := -1) (b := b) (by norm_num) hb (by linarith)
    one_pos hq
  have d0 := deriv_vertProj_apply contDiff_oneCurve 0 0 (fun _ => rfl) (hasDerivAt_kinkU t).neg
  have hW : (fun s => oneCurve s 1) =ᶠ[𝓝 t] fun s => b * (kinkU s * kinkQ s) := by
    filter_upwards [hev] with s hs
    rw [(oneCurve_apply s).2.1, hs, mul_assoc]
  have d1 := deriv_vertProj_apply contDiff_oneCurve 1 1 (fun _ => rfl)
    ((((hasDerivAt_kinkU t).mul hq).const_mul b).congr_of_eventuallyEq hW)
  have hp : vertProj (oneCurve t) = !₂[-1 * kinkU t, b * (kinkU t * kinkQ t)] := by
    ext k
    fin_cases k
    · simp [vertProj, oneCurve]
    · exact hW.self_of_nhds
  rw [d0, d1, hp]
  refine ⟨ε, hε, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨Eq.trans (congrArg lobeColour ?_) h1, Eq.trans (congrArg lobeColour ?_) h2⟩ <;>
    (ext k; fin_cases k <;> simp)

/-- Away from the double point the two sides of the kink have different colours: black is on the
left on one lobe and on the right on the other. -/
theorem lobeColour_crossCurve {t : ℝ} (ht : kinkU t ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε,
      lobeColour (vertProj (crossCurve t) +
          r • !₂[-vertProj (deriv crossCurve t) 1, vertProj (deriv crossCurve t) 0]) ≠
      lobeColour (vertProj (crossCurve t) -
          r • !₂[-vertProj (deriv crossCurve t) 1, vertProj (deriv crossCurve t) 0]) := by
  rw [← deriv_vertProj_comp (contDiff_crossCurve.differentiable (by simp) t)]
  have hq : ∀ τ, HasDerivAt kinkQ (deriv kinkQ τ) τ := fun τ =>
    (contDiff_kinkQ.differentiable (by simp) τ).hasDerivAt
  have d0 := deriv_vertProj_apply contDiff_crossCurve 0 0 (fun _ => rfl) (hasDerivAt_kinkU t)
  have d1 := deriv_vertProj_apply contDiff_crossCurve 1 1 (fun _ => rfl)
    ((hasDerivAt_kinkU t).mul (hq t))
  have hp : vertProj (crossCurve t) = !₂[kinkU t, kinkU t * kinkQ t] := by
    ext k
    fin_cases k <;> simp [vertProj, crossCurve]
  rw [d0, d1, hp]
  rcases ht.lt_or_gt with hu | hu
  · obtain ⟨ε, hε, h⟩ := lobeColour_sides (a := 1) (b := 1) (τ := t) (by norm_num) (by norm_num)
      (by linarith) one_pos (hq t)
    refine ⟨ε, hε, fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := h r hr
    intro heq
    refine Bool.false_ne_true (h2.symm.trans (Eq.trans ?_ h1))
    refine Eq.trans (congrArg lobeColour ?_) (heq.symm.trans (congrArg lobeColour ?_)) <;>
      (ext k; fin_cases k <;> simp)
  · -- the lobe on which the kink runs backwards
    obtain ⟨ε, hε, h⟩ := lobeColour_sides (a := -1) (b := -1) (τ := -t) (by norm_num)
      (by norm_num) (by rw [kinkU_neg]; linarith) one_pos (hq (-t))
    have hQ : kinkQ (-t) = kinkQ t := by simp [kinkQ]
    have hQ' : deriv kinkQ (-t) = -deriv kinkQ t := by
      have e : (fun s => kinkQ (-s)) = kinkQ := funext fun s => by simp [kinkQ]
      have h' := deriv_comp_neg kinkQ t
      rw [e] at h'
      rw [h', neg_neg]
    rw [kinkU_neg, hQ, hQ', cos_neg] at h
    refine ⟨ε, hε, fun r hr => ?_⟩
    obtain ⟨h1, h2⟩ := h r hr
    intro heq
    refine Bool.false_ne_true (h2.symm.trans (Eq.trans ?_ h1))
    refine Eq.trans (congrArg lobeColour ?_) (heq.trans (congrArg lobeColour ?_)) <;>
      (ext k; fin_cases k <;> simp <;> ring)

/-- Outside the ball the lobes run with black on the left. -/
theorem lobeColour_zeroCurve (j : Fin 2) {t : ℝ}
    (ht : zeroCurve j t ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ε > (0 : ℝ), ∀ r ∈ Ioo 0 ε,
      lobeColour (vertProj (zeroCurve j t) +
          r • !₂[-vertProj (deriv (zeroCurve j) t) 1, vertProj (deriv (zeroCurve j) t) 0]) = true ∧
      lobeColour (vertProj (zeroCurve j t) -
          r • !₂[-vertProj (deriv (zeroCurve j) t) 1, vertProj (deriv (zeroCurve j) t) 0]) =
        false := by
  rw [zeroCurve_mem_ball_iff, not_le] at ht
  rw [← deriv_vertProj_comp ((contDiff_zeroCurve j).differentiable (by simp) t)]
  set τ := t / 2 with hτdef
  have hne := kinkU_ne_zero_of_lt ht
  have hτ : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  have hu : HasDerivAt (fun s => kinkU (s / 2)) (2 * cos τ * (1 / 2)) t :=
    HasDerivAt.comp (h₂ := kinkU) t (hasDerivAt_kinkU τ) hτ
  have hq : HasDerivAt kinkQ (deriv kinkQ τ) τ :=
    (contDiff_kinkQ.differentiable (by simp) τ).hasDerivAt
  have hq2 : HasDerivAt (fun s => kinkQ (s / 2)) (deriv kinkQ τ * (1 / 2)) t :=
    HasDerivAt.comp (h₂ := kinkQ) t hq hτ
  obtain ⟨b, hb, hbu, hev⟩ : ∃ b : ℝ, b ^ 2 = 1 ∧ 0 < b * kinkU τ ∧
      (fun s => roundAbs (kinkU (s / 2))) =ᶠ[𝓝 t] fun s => b * kinkU (s / 2) := by
    have hev1 : ∀ᶠ s in 𝓝 t, 1 / 3 < kinkU (s / 2) ^ 2 :=
      continuousAt_const.eventually_lt (hu.continuousAt.pow 2) ht
    rcases hne.lt_or_gt with h | h
    · refine ⟨-1, by norm_num, by linarith, ?_⟩
      filter_upwards [hev1, hu.continuousAt.eventually_lt continuousAt_const h] with s h1 h2
      rw [roundAbs_of_le (by linarith), abs_of_neg h2, neg_one_mul]
    · refine ⟨1, by norm_num, by linarith, ?_⟩
      filter_upwards [hev1, continuousAt_const.eventually_lt hu.continuousAt h] with s h1 h2
      rw [roundAbs_of_le (by linarith), abs_of_pos h2, one_mul]
  have hε2 := lobeSign_sq j
  obtain ⟨ε, hε, h⟩ := lobeColour_sides (a := lobeSign j * b) (b := -lobeSign j)
    (by rw [mul_pow, hε2, hb, one_mul]) (by rw [neg_sq, hε2]) (by
      rw [show lobeSign j * b * -lobeSign j * kinkU τ = -(lobeSign j ^ 2 * (b * kinkU τ)) by ring,
        hε2, one_mul]
      linarith) (show (0 : ℝ) < 1 / 2 by norm_num) hq
  have hU : (fun s => zeroCurve j s 0) =ᶠ[𝓝 t] fun s => lobeSign j * b * kinkU (s / 2) := by
    filter_upwards [hev] with s hs
    rw [(zeroCurve_apply j s).1, hs, mul_assoc]
  have d0 := deriv_vertProj_apply (contDiff_zeroCurve j) 0 0 (fun _ => rfl)
    ((hu.const_mul (lobeSign j * b)).congr_of_eventuallyEq hU)
  have d1 := deriv_vertProj_apply (contDiff_zeroCurve j) 1 1 (fun _ => rfl)
    ((hu.mul hq2).const_mul (lobeSign j)).neg
  have hp : vertProj (zeroCurve j t) =
      !₂[lobeSign j * b * kinkU τ, -lobeSign j * (kinkU τ * kinkQ τ)] := by
    ext k
    fin_cases k
    · exact hU.self_of_nhds
    · simp [vertProj, zeroCurve, ← hτdef]
  rw [d0, d1, hp]
  refine ⟨ε, hε, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := h r hr
  refine ⟨Eq.trans (congrArg lobeColour ?_) h1, Eq.trans (congrArg lobeColour ?_) h2⟩ <;>
    (ext k; fin_cases k <;> simp [← hτdef] <;> ring_nf <;> simp)

/-- A point of the kink over which the kink has no other point has `u ≠ 0`: over the origin lie
the two points of the crossing. -/
theorem kinkU_ne_zero_of_unique {t : ℝ}
    (h : ∀ s, vertProj (crossCurve s) = vertProj (crossCurve t) → crossCurve s = crossCurve t) :
    kinkU t ≠ 0 := by
  intro h0
  have hp : ∀ s, kinkU s = 0 → vertProj (crossCurve s) = 0 := fun s hs => by
    ext k
    fin_cases k <;> simp [vertProj, crossCurve, hs]
  have hu : ∀ x : ℝ, sin x = 0 → kinkU x = 0 := fun x hx => by simp [kinkU, hx]
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
    (h 0 ((hp 0 (hu 0 sin_zero)).trans (hp t h0).symm))
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
    (h π ((hp π (hu π sin_pi)).trans (hp t h0).symm))
  have hg : roundAbs 0 ≠ 0 := by linarith [third_le_roundAbs' 0]
  simp only [(crossCurve_apply 0).2.2, (crossCurve_apply π).2.2, hu 0 sin_zero, hu π sin_pi] at e1 e2
  have e := mul_left_cancel₀ hg (e1.trans e2.symm)
  have hπ : kinkQ π = -kinkQ 0 := by rw [← kinkQ_add_pi, zero_add]
  have h1 : kinkQ 0 ^ 2 = 1 := kinkQ_sq (by rw [hu 0 sin_zero]; norm_num)
  rw [hπ] at e
  have h2 : kinkQ 0 = 0 := by linarith
  rw [h2] at h1
  norm_num at h1

/-- Away from the double point the kink has one point over each point of the diagram. -/
theorem crossCurve_eq_of_vertProj_eq {s t : ℝ} (ht : kinkU t ≠ 0)
    (h : vertProj (crossCurve s) = vertProj (crossCurve t)) : crossCurve s = crossCurve t := by
  have hu : kinkU s = kinkU t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : kinkU s * kinkQ s = kinkU t * kinkQ t := congrFun (congrArg WithLp.ofLp h) 1
  rw [hu] at h1
  rw [crossCurve, crossCurve, hu, mul_left_cancel₀ ht h1]

/-! ### Two points of the colouring -/

/-- The points `(x, 0)` with `0 < x ^ 2 < 4` are off the kink. -/
theorem notMem_image_crossKnot {x : ℝ} (h0 : x ≠ 0) (h4 : x ^ 2 < 4) :
    (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∉ vertProj '' crossKnot.carrier := by
  rintro ⟨p, hp, hpx⟩
  obtain ⟨t, rfl⟩ := mem_carrier_crossKnot.1 hp
  have hu : kinkU t = x := congrFun (congrArg WithLp.ofLp hpx) 0
  have hw : kinkU t * kinkQ t = 0 := congrFun (congrArg WithLp.ofLp hpx) 1
  rcases mul_eq_zero.1 hw with h | h
  · exact h0 (hu ▸ h)
  · have hc : cos t = 0 := roundSign_eq_zero h
    have := cos_sq_eq t
    rw [hc, hu] at this
    linarith

/-- The kink at the tip of its right lobe runs downwards. -/
theorem crossCurve_tip :
    crossCurve (π / 2) = !₂[2, 0, 0] ∧ vertProj (deriv crossCurve (π / 2)) = !₂[0, -6] := by
  have hq : HasDerivAt kinkQ (3 * -sin (π / 2)) (π / 2) :=
    hasDerivAt_kinkQ_of_cos_eq_zero cos_pi_div_two
  refine ⟨by simp [crossCurve, kinkU, kinkQ], ?_⟩
  rw [← deriv_vertProj_comp (contDiff_crossCurve.differentiable (by simp) _)]
  ext k
  fin_cases k
  · exact (deriv_cross_apply_zero _).trans (by simp)
  · refine (deriv_cross_apply_one hq).trans ?_
    simp [kinkU]
    norm_num

/-- The right lobe at its tip runs upwards. -/
theorem zeroCurve_tip :
    zeroCurve 0 π = !₂[2, 0, 0] ∧ vertProj (deriv (zeroCurve 0) π) = !₂[0, 3] := by
  have hu2 : kinkU (π / 2) = 2 := by simp [kinkU]
  have hg2 : roundAbs 2 = 2 := by rw [roundAbs_of_le (by norm_num)]; norm_num
  have hτ : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) π := (hasDerivAt_id π).div_const 2
  have hu : HasDerivAt (fun s => kinkU (s / 2)) (2 * cos (π / 2) * (1 / 2)) π :=
    HasDerivAt.comp (h₂ := kinkU) π (hasDerivAt_kinkU _) hτ
  have hq : HasDerivAt (fun s => kinkQ (s / 2)) (3 * -sin (π / 2) * (1 / 2)) π :=
    HasDerivAt.comp (h₂ := kinkQ) π (hasDerivAt_kinkQ_of_cos_eq_zero cos_pi_div_two) hτ
  refine ⟨by simp [zeroCurve, kinkU, kinkQ, lobeSign, hg2], ?_⟩
  rw [← deriv_vertProj_comp ((contDiff_zeroCurve 0).differentiable (by simp) _)]
  ext k
  fin_cases k
  · refine (deriv_vertProj_apply (contDiff_zeroCurve 0) 0 0 (fun _ => rfl)
      ((HasDerivAt.comp (h₂ := roundAbs) π
        (contDiff_roundAbs.differentiable (by simp) _).hasDerivAt hu).const_mul (lobeSign 0))).trans ?_
    simp
  · refine (deriv_vertProj_apply (contDiff_zeroCurve 0) 1 1 (fun _ => rfl)
      ((hu.mul hq).const_mul (lobeSign 0)).neg).trans ?_
    simp [kinkU, lobeSign]
    norm_num

end KinkCube

end Diagram
