/-
Coordinates near a half disc which are straight below the line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Circle
import Canon.Lemmas.Analysis.SmoothReparametrisation

/-!
# Coordinates on a half disc and the band below it

The coordinates `(v, t)` with `t < 1` cover the plane beside a gap on the circle.  For `v ≤ 0` they
are those of the fractional linear map in `((1 - t)² v, t)`, so that `t = 0` is the circle and
`v = 0` the line; from `v₁` on they are straight: the first coordinate of the plane is proportional
to `v` and the second one depends on `t` alone.  In between, the plane point `(a, b)` of the chart
keeps the ratio `a / b = v (1 - t)`.

## Main definitions

* `DefectTQFT.FRS.halfShape v₁`: the change of coordinates.
* `DefectTQFT.FRS.halfMap c r σ v₁`: the coordinates.

## Main results

* `DefectTQFT.FRS.halfMap_area`, `DefectTQFT.FRS.injOn_halfMap`: they are coordinates of a sign.
* `DefectTQFT.FRS.exists_halfShape_eq`: which points are covered.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane dir)

/-- The signed area of two vectors of the coordinate plane. -/
def pairDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- A linear map multiplies signed areas by that of the images of the axes. -/
theorem pairDet_map (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    pairDet (L u) (L v) = pairDet (L (1, 0)) (L (0, 1)) * pairDet u v := by
  have h : ∀ w : ℝ × ℝ, L w = w.1 • L (1, 0) + w.2 • L (0, 1) := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (Prod.ext (by simp) (by simp))
  rw [h u, h v]
  simp only [pairDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The weight of the fractional linear map: `1` up to `0`, none from `v₁` on. -/
def halfWeight (v₁ v : ℝ) : ℝ :=
  1 - Real.smoothStep 0 v₁ v

/-- The damping of the chart. -/
def halfScale (v₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + halfWeight v₁ p.1 * (p.1 * (1 - p.2)) ^ 2)⁻¹

/-- The change of coordinates. -/
def halfShape (v₁ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * halfScale v₁ p, halfScale v₁ p * (1 - p.2)⁻¹)

/-- The coordinates round the half disc of radius `r` about `c`; for `σ = -1` the line is run
backwards. -/
def halfMap (c : Plane) (r σ v₁ : ℝ) (p : ℝ × ℝ) : Plane :=
  c + (-(2 * r * (halfShape v₁ p).1)) • dir 0 +
    (σ * r * (1 - 2 * (halfShape v₁ p).2)) • dir (Real.pi / 2)

variable {c : Plane} {r σ v₁ : ℝ}

/-- The weight lies between `0` and `1`. -/
theorem halfWeight_mem (v : ℝ) : halfWeight v₁ v ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The weight is `1` up to `0`. -/
theorem halfWeight_of_nonpos (hv₁ : 0 < v₁) {v : ℝ} (h : v ≤ 0) : halfWeight v₁ v = 1 := by
  rw [halfWeight, Real.smoothStep_of_le hv₁ h, sub_zero]

/-- The weight vanishes from `v₁` on. -/
theorem halfWeight_of_ge (hv₁ : 0 < v₁) {v : ℝ} (h : v₁ ≤ v) : halfWeight v₁ v = 0 := by
  rw [halfWeight, Real.smoothStep_of_ge hv₁ h, sub_self]

/-- The weight decreases. -/
theorem antitone_halfWeight (hv₁ : 0 < v₁) : Antitone (halfWeight v₁) := fun _ _ h =>
  sub_le_sub_left (Real.monotone_smoothStep hv₁ h) 1

/-- The damping is at most `1`. -/
theorem halfScale_mem (p : ℝ × ℝ) : halfScale v₁ p ∈ Ioc (0 : ℝ) 1 := by
  have h : 1 ≤ 1 + halfWeight v₁ p.1 * (p.1 * (1 - p.2)) ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg (halfWeight_mem p.1).1 (sq_nonneg _))
  exact ⟨inv_pos.2 (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

/-- From `v₁` on the coordinates are straight. -/
theorem halfShape_of_ge (hv₁ : 0 < v₁) {p : ℝ × ℝ} (h : v₁ ≤ p.1) :
    halfShape v₁ p = (p.1, (1 - p.2)⁻¹) := by
  simp [halfShape, halfScale, halfWeight_of_ge hv₁ h]

/-- The first coordinate has the sign of `v`. -/
theorem halfShape_sign (p : ℝ × ℝ) :
    ((halfShape v₁ p).1 < 0 ↔ p.1 < 0) ∧ ((halfShape v₁ p).1 = 0 ↔ p.1 = 0) ∧
      (0 < (halfShape v₁ p).1 ↔ 0 < p.1) := by
  have h := (halfScale_mem (v₁ := v₁) p).1
  exact ⟨⟨fun h' => neg_of_mul_neg_left h' h.le, fun h' => mul_neg_of_neg_of_pos h' h⟩,
    by simp [halfShape, h.ne'], mul_pos_iff_of_pos_right h⟩

/-- The first coordinate of the plane point. -/
theorem halfMap_zero (p : ℝ × ℝ) :
    (halfMap c r σ v₁ p - c) 0 = -(2 * r * (halfShape v₁ p).1) := by
  simp [halfMap]

/-- The second coordinate of the plane point. -/
theorem halfMap_one (p : ℝ × ℝ) :
    (halfMap c r σ v₁ p - c) 1 = σ * r * (1 - 2 * (halfShape v₁ p).2) := by
  simp [halfMap]

/-- Up to `0` the coordinates are those of the fractional linear map. -/
theorem halfMap_of_nonpos (hv₁ : 0 < v₁) (hσ : σ ^ 2 = 1) {p : ℝ × ℝ} (h : p.1 ≤ 0)
    (ht : p.2 < 1) :
    halfMap c r σ v₁ p = discMap c r (σ * (Real.pi / 2)) σ ((1 - p.2) ^ 2 * p.1, p.2) := by
  obtain ⟨v, t⟩ := p
  have hcs : Real.cos (σ * (Real.pi / 2)) = 0 ∧ Real.sin (σ * (Real.pi / 2)) = σ := by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp [neg_mul]
  have h1 : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht).ne'
  have h2 : 1 + (v * (1 - t)) ^ 2 ≠ 0 := by positivity
  have hw : halfScale v₁ (v, t) = (1 + (v * (1 - t)) ^ 2)⁻¹ := by
    rw [halfScale, halfWeight_of_nonpos hv₁ h, one_mul]
  have hD : discDenom ((1 - t) ^ 2 * v, t) = (1 - t) ^ 2 * (1 + (v * (1 - t)) ^ 2) := by
    rw [discDenom]
    ring
  refine sub_left_injective (b := c) ?_
  ext i
  fin_cases i
  · show (halfMap c r σ v₁ (v, t) - c) 0 = (discMap c r _ σ _ - c) 0
    rw [halfMap_zero, discMap_zero, hcs.1, hcs.2, halfShape, hw, hD]
    field_simp
    linear_combination 2 * r * v * (1 - t) ^ 2 * hσ
  · show (halfMap c r σ v₁ (v, t) - c) 1 = (discMap c r _ σ _ - c) 1
    rw [halfMap_one, discMap_one, hcs.1, hcs.2, halfShape, hw, hD]
    field_simp
    ring

/-- The change of coordinates is smooth with positive signed areas. -/
theorem halfShape_det (hv₁ : 0 < v₁) {p : ℝ × ℝ} (ht : p.2 < 1) :
    ContDiffAt ℝ ∞ (halfShape v₁) p ∧
      0 < pairDet (fderiv ℝ (halfShape v₁) p (1, 0)) (fderiv ℝ (halfShape v₁) p (0, 1)) := by
  obtain ⟨v, t⟩ := p
  have hs : ContDiff ℝ ∞ (halfWeight v₁) :=
    contDiff_const.sub (Real.contDiff_smoothStep 0 v₁)
  set μ' := deriv (halfWeight v₁) v with hμ'
  have hμ'0 : μ' ≤ 0 := (antitone_halfWeight hv₁).deriv_nonpos
  have hvμ : 0 ≤ -(μ' * v ^ 3) := by
    rcases lt_or_ge v 0 with hv | hv
    · rw [hμ', (Filter.eventuallyEq_of_mem (Iio_mem_nhds hv) (g := fun _ => (1 : ℝ))
        fun u hu => halfWeight_of_nonpos hv₁ (le_of_lt hu)).deriv_eq, deriv_const]
      simp
    · exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hμ'0 (pow_nonneg hv 3))
  have h1 : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht).ne'
  have hg0 := (halfScale_mem (v₁ := v₁) (v, t)).1
  have hμd : HasFDerivAt (fun q : ℝ × ℝ => halfWeight v₁ q.1)
      (μ' • ContinuousLinearMap.fst ℝ ℝ ℝ) (v, t) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := halfWeight v₁) (f := Prod.fst) (v, t)
      ((hs.differentiable (by simp)) v).hasDerivAt hasFDerivAt_fst
  have hm := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v, t))).fun_mul
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v, t))).const_sub 1)
  have hden : (1 + halfWeight v₁ v * (v * (1 - t)) ^ 2) ≠ 0 := by
    have := (halfWeight_mem (v₁ := v₁) v).1
    positivity
  have hg : HasFDerivAt (halfScale v₁) _ (v, t) :=
    (hasDerivAt_inv hden).comp_hasFDerivAt (v, t) ((hμd.fun_mul (hm.pow 2)).const_add 1)
  have hi := (hasDerivAt_inv h1).comp_hasFDerivAt (v, t)
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v, t))).const_sub 1)
  have hd : HasFDerivAt (halfShape v₁) _ (v, t) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (v, t))).fun_mul hg).prodMk
      (hg.fun_mul hi)
  refine ⟨?_, ?_⟩
  · have k : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 + halfWeight v₁ q.1 * (q.1 * (1 - q.2)) ^ 2 :=
      contDiff_const.add ((hs.comp contDiff_fst).mul
        ((contDiff_fst.mul (contDiff_const.sub contDiff_snd)).pow 2))
    have k' : ContDiffAt ℝ ∞ (halfScale v₁) (v, t) := k.contDiffAt.inv hden
    exact (contDiffAt_fst.mul k').prodMk
      (k'.mul (ContDiffAt.inv (contDiffAt_const.sub contDiffAt_snd) h1))
  · have hden' : 0 < 1 + halfWeight v₁ v * (v * (1 - t)) ^ 2 :=
      lt_of_le_of_ne (by have := (halfWeight_mem (v₁ := v₁) v).1; positivity) hden.symm
    refine lt_of_lt_of_eq (b := ((1 - t) * (1 + halfWeight v₁ v * (v * (1 - t)) ^ 2))⁻¹ ^ 2 *
      (1 - μ' * v ^ 3 * (1 - t) ^ 2 / (1 + halfWeight v₁ v * (v * (1 - t)) ^ 2)))
      (mul_pos (pow_pos (inv_pos.2 (mul_pos (sub_pos.2 ht) hden')) 2) ?_) ?_
    · have : μ' * v ^ 3 * (1 - t) ^ 2 / (1 + halfWeight v₁ v * (v * (1 - t)) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) hden'.le
      linarith
    · rw [hd.fderiv]
      simp [pairDet]
      rw [show halfScale v₁ (v, t) = (1 + halfWeight v₁ v * (v * (1 - t)) ^ 2)⁻¹ from rfl]
      set A := 1 + halfWeight v₁ v * (v * (1 - t)) ^ 2 with hA
      field_simp
      rw [hA]
      ring

/-- The coordinates are smooth and multiply areas by a factor whose sign is that of `σ`. -/
theorem halfMap_area (hr : r ≠ 0) (hv₁ : 0 < v₁) {p : ℝ × ℝ} (ht : p.2 < 1) :
    ContDiffAt ℝ ∞ (halfMap c r σ v₁) p ∧ ∃ m > (0 : ℝ), ∀ u v : ℝ × ℝ,
      area (fderiv ℝ (halfMap c r σ v₁) p u) (fderiv ℝ (halfMap c r σ v₁) p v) =
        σ * m * pairDet u v := by
  obtain ⟨hs, hd⟩ := halfShape_det hv₁ ht
  have h := (hs.differentiableAt (by simp)).hasFDerivAt
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := halfShape v₁ p)).comp p h
  have hb := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := halfShape v₁ p)).comp p h
  have hM : HasFDerivAt (halfMap c r σ v₁) _ p :=
    ((((ha.const_mul (2 * r)).fun_neg).smul_const (dir 0)).const_add c).fun_add
      (((((hb.const_mul 2).const_sub 1)).const_mul (σ * r)).smul_const (dir (Real.pi / 2)))
  refine ⟨?_, 4 * r ^ 2 * pairDet (fderiv ℝ (halfShape v₁) p (1, 0))
    (fderiv ℝ (halfShape v₁) p (0, 1)), mul_pos (by positivity) hd, fun u v => ?_⟩
  · exact (contDiffAt_const.add (((contDiffAt_const.mul
      (contDiffAt_fst.comp p hs)).neg).smul contDiffAt_const)).add
      ((contDiffAt_const.mul (contDiffAt_const.sub
        (contDiffAt_const.mul (contDiffAt_snd.comp p hs)))).smul contDiffAt_const)
  · have := pairDet_map (fderiv ℝ (halfShape v₁) p) u v
    rw [hM.fderiv]
    simp only [area]
    simp
    simp only [pairDet] at this ⊢
    linear_combination 4 * r ^ 2 * σ * this

/-- The coordinates separate points. -/
theorem injOn_halfMap (hr : r ≠ 0) (hσ : σ ≠ 0) (hv₁ : 0 < v₁) :
    InjOn (halfMap c r σ v₁) {p | p.2 < 1} := by
  rintro ⟨v, t⟩ (ht : t < 1) ⟨v', t'⟩ (ht' : t' < 1) e
  have ea : v * halfScale v₁ (v, t) = v' * halfScale v₁ (v', t') := by
    have := congrArg (fun z : Plane => (z - c) 0) e
    simp only [halfMap_zero, halfShape, neg_inj] at this
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hr) this
  have eb : halfScale v₁ (v, t) * (1 - t)⁻¹ = halfScale v₁ (v', t') * (1 - t')⁻¹ := by
    have := congrArg (fun z : Plane => (z - c) 1) e
    simp only [halfMap_one, halfShape] at this
    linarith [mul_left_cancel₀ (mul_ne_zero hσ hr) this]
  have g0 := (halfScale_mem (v₁ := v₁) (v, t)).1
  have g0' := (halfScale_mem (v₁ := v₁) (v', t')).1
  have hm : v * (1 - t) = v' * (1 - t') := by
    have h1 : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht).ne'
    have h2 : (1 : ℝ) - t' ≠ 0 := (sub_pos.2 ht').ne'
    field_simp at eb
    refine mul_right_cancel₀ (mul_ne_zero g0.ne' g0'.ne') ?_
    linear_combination (1 - t) * halfScale v₁ (v', t') * ea - v' * halfScale v₁ (v', t') * eb
  have hg : ∀ {w s w' s' : ℝ}, w * (1 - s) = w' * (1 - s') → w < w' →
      w * halfScale v₁ (w, s) = w' * halfScale v₁ (w', s') → False := by
    intro w s w' s' hm hlt he
    simp only [halfScale, ← hm] at he
    have d1 : 0 < 1 + halfWeight v₁ w * (w * (1 - s)) ^ 2 := by
      have := (halfWeight_mem (v₁ := v₁) w).1
      positivity
    have d2 : 0 < 1 + halfWeight v₁ w' * (w * (1 - s)) ^ 2 := by
      have := (halfWeight_mem (v₁ := v₁) w').1
      positivity
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff d1.ne' d2.ne'] at he
    rcases le_or_gt w' 0 with h0 | h0
    · rw [halfWeight_of_nonpos hv₁ h0, halfWeight_of_nonpos hv₁ (hlt.le.trans h0)] at he
      nlinarith [sq_nonneg (w * (1 - s))]
    rcases le_or_gt w 0 with h1 | h1
    · nlinarith [mul_pos h0 d1, mul_nonpos_of_nonpos_of_nonneg h1 d2.le]
    · nlinarith [mul_le_mul_of_nonneg_right (antitone_halfWeight hv₁ hlt.le)
        (mul_nonneg h1.le (sq_nonneg (w * (1 - s)))), mul_lt_mul_of_pos_right hlt d1]
  have hv : v = v' := by
    rcases lt_trichotomy v v' with h | h | h
    · exact (hg hm h ea).elim
    · exact h
    · exact (hg hm.symm h ea.symm).elim
  subst hv
  rcases eq_or_ne v 0 with rfl | hv
  · simp [halfScale] at eb
    exact Prod.ext rfl (by linarith)
  · exact Prod.ext rfl (by linarith [mul_left_cancel₀ hv hm])

/-- A point with positive coordinates and a small ratio is covered. -/
theorem exists_halfShape_eq (hv₁ : 0 < v₁) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ p : ℝ × ℝ, halfShape v₁ p = (a, b) ∧ p.1 ∈ Icc a (a * (1 + (a / b) ^ 2)) ∧
      (1 - p.2)⁻¹ ∈ Icc b (b * (1 + (a / b) ^ 2)) ∧ (v₁ ≤ p.1 → p.1 = a) := by
  set m := a / b with hm
  have hm0 : 0 ≤ m := div_nonneg ha hb.le
  set ψ : ℝ → ℝ := fun T => T / (1 + halfWeight v₁ (m * T) * m ^ 2) with hψ
  have hden : ∀ T, 1 ≤ 1 + halfWeight v₁ (m * T) * m ^ 2 := fun T =>
    le_add_of_nonneg_right (mul_nonneg (halfWeight_mem _).1 (sq_nonneg _))
  have hc : Continuous ψ := continuous_id.div
    (continuous_const.add (((contDiff_const.sub (Real.contDiff_smoothStep 0 v₁)).continuous.comp
      (continuous_const.mul continuous_id)).mul continuous_const))
    fun T => (zero_lt_one.trans_le (hden T)).ne'
  have hle : b ≤ b * (1 + m ^ 2) := le_mul_of_one_le_right hb.le (by nlinarith)
  obtain ⟨T, hT, hTb⟩ := intermediate_value_Icc hle hc.continuousOn (show b ∈ Icc _ _ from
    ⟨(div_le_iff₀ (zero_lt_one.trans_le (hden b))).2 (le_mul_of_one_le_right hb.le (hden b)),
      by
        rw [hψ, le_div_iff₀ (zero_lt_one.trans_le (hden _))]
        gcongr
        exact mul_le_of_le_one_left (sq_nonneg _) (halfWeight_mem _).2⟩)
  have hT0 : 0 < T := hb.trans_le hT.1
  have hmb : m * b = a := div_mul_cancel₀ a hb.ne'
  refine ⟨(m * T, 1 - T⁻¹), ?_, ⟨hmb.symm.trans_le (mul_le_mul_of_nonneg_left hT.1 hm0), ?_⟩,
    ?_, fun h => ?_⟩
  · have e : halfScale v₁ (m * T, 1 - T⁻¹) = (1 + halfWeight v₁ (m * T) * m ^ 2)⁻¹ := by
      simp [halfScale, hT0.ne']
    have e' : T * (1 + halfWeight v₁ (m * T) * m ^ 2)⁻¹ = b := hTb
    refine Prod.ext ?_ ?_
    · rw [halfShape, e]
      linear_combination m * e' + hmb
    · show halfScale v₁ (m * T, 1 - T⁻¹) * (1 - (1 - T⁻¹))⁻¹ = b
      rw [e, sub_sub_cancel, inv_inv, mul_comm]
      exact e'
  · show m * T ≤ a * (1 + m ^ 2)
    rw [← hmb, mul_assoc]
    exact mul_le_mul_of_nonneg_left hT.2 hm0
  · simpa using hT
  · have e : T = b := by
      rw [← hTb]
      simp only [hψ, halfWeight_of_ge hv₁ h, zero_mul, add_zero, div_one]
    simp [e, hmb]

end DefectTQFT.FRS

end
