/-
The plane stadium followed by an affine change of the two coordinates: the centre line is a flat
curve.
-/
import Canon.Lemmas.Analysis.StadiumReturn

/-!
# The stadium in the coordinates of a strip

A thin closed band drawn in a rectangle is the rectangle composed with the plane stadium
`Real.stadium δ w`.  Where the rectangle is a standard strip up to an affine change
`x ↦ (x - t₀) / c` of its lengthwise coordinate and a sign `ε` of its transverse coordinate, the
thin band is the strip composed with the map

`G r = (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2)`.

This file computes the derivative of `G` along the centre line and shows that `G` is an immersion
there whose centre line is flat: on the half of the period where the centre line runs along the
axis, and on the way back over the middle part `[δ, 1 - δ]` of the axis, the slope of the centre
line of `G` is less than `4` as soon as `16 / (3 * δ ^ 2) * w * |c| < 4`.

## Main results

* `Real.fderiv_stadium_apply_one_zero`: the velocity of the centre line of the stadium.
* `Real.fderiv_stadium_strip_apply`: the derivative of `G` along the centre line.
* `Real.stadium_strip_kinematics`: `G` is differentiable at the points of the centre line, its
  derivative is injective, and its centre line is flat.
-/

open Set

noncomputable section

namespace Real

/-- The derivative of the stadium at a point of its centre line, applied to the direction of the
centre line, is the velocity of the centre line. -/
theorem fderiv_stadium_apply_one_zero {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (σ : ℝ) :
    fderiv ℝ (stadium δ w) (σ, 0) (1, 0) = (deriv (stadiumLam δ) σ, deriv (stadiumHeight w) σ) := by
  have hd : HasFDerivAt (stadium δ w) (fderiv ℝ (stadium δ w) (σ, 0)) (σ, 0) :=
    ((contDiff_stadium hδ hδ' hw).differentiable (by simp) _).hasFDerivAt
  have hγ : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ 0)
  have h := hd.comp_hasDerivAt σ hγ
  have h' : HasDerivAt (stadium δ w ∘ fun r : ℝ => (r, (0 : ℝ)))
      (deriv (stadiumLam δ) σ, deriv (stadiumHeight w) σ) σ := by
    have e : (stadium δ w ∘ fun r : ℝ => (r, (0 : ℝ))) =
        fun r => (stadiumLam δ r, stadiumHeight w r) := by
      funext r
      exact stadium_apply_zero δ w r
    rw [e]
    exact ((contDiff_stadiumLam δ).differentiable (by simp) σ).hasDerivAt.prodMk
      ((contDiff_stadiumHeight w).differentiable (by simp) σ).hasDerivAt
  exact h.unique h'

/-- The stadium in the coordinates of a strip is differentiable, with the derivative of the
stadium in the coordinates of the strip as its derivative. -/
theorem hasFDerivAt_stadium_strip {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (t₀ c ε : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2))
      ((c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (stadium δ w) q)).prod
        (ε • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (stadium δ w) q))) q := by
  have hd : HasFDerivAt (stadium δ w) (fderiv ℝ (stadium δ w) q) q :=
    ((contDiff_stadium hδ hδ' hw).differentiable (by simp) _).hasFDerivAt
  have h1 := ((hd.fst.sub_const t₀).const_mul c⁻¹)
  have h2 := hd.snd.const_mul ε
  have h := h1.prodMk h2
  have e : (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2)) =
      fun r => (c⁻¹ * ((stadium δ w r).1 - t₀), ε * (stadium δ w r).2) := by
    funext r
    rw [div_eq_inv_mul]
  rw [e]
  exact h

/-- The derivative of the stadium in the coordinates of a strip. -/
theorem fderiv_stadium_strip_apply {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (t₀ c ε : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2)) q v =
      ((fderiv ℝ (stadium δ w) q v).1 / c, ε * (fderiv ℝ (stadium δ w) q v).2) := by
  rw [(hasFDerivAt_stadium_strip hδ hδ' hw t₀ c ε q).fderiv]
  simp [div_eq_inv_mul]

/-- **The centre line of the stadium in the coordinates of a strip is flat.**  Let
`G r = (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2)` with `c ≠ 0`, `|ε| = 1` and
`16 / (3 * δ ^ 2) * w * |c| < 4`.  At a point `(σ, 0)` of the centre line where the centre line
of the stadium runs along the axis, or comes back over the middle part `[δ, 1 - δ]` of the axis,
the map `G` is differentiable with injective derivative, and the slope of the velocity of its
centre line is less than `4`. -/
theorem stadium_strip_kinematics {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    {t₀ c ε : ℝ} (hc : c ≠ 0) (hε : |ε| = 1) (hwc : 16 / (3 * δ ^ 2) * w * |c| < 4) {σ : ℝ}
    (hσ : 0 ≤ sin (2 * π * σ) ∨ stadiumLam δ σ ∈ Icc δ (1 - δ)) :
    DifferentiableAt ℝ
        (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2)) (σ, 0) ∧
      Function.Injective (fderiv ℝ
        (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2)) (σ, 0)) ∧
      |(fderiv ℝ (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2))
          (σ, 0) (1, 0)).2| <
        4 * |(fderiv ℝ (fun r : ℝ × ℝ => (((stadium δ w r).1 - t₀) / c, ε * (stadium δ w r).2))
          (σ, 0) (1, 0)).1| := by
  have hε0 : ε ≠ 0 := fun h => by
    rw [h, abs_zero] at hε
    exact zero_ne_one hε
  have hcpos : 0 < |c| := abs_pos.2 hc
  refine ⟨(hasFDerivAt_stadium_strip hδ hδ' hw t₀ c ε (σ, 0)).differentiableAt, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_stadium_strip_apply hδ hδ' hw, Prod.mk_eq_zero] at hv
    have h1 : (fderiv ℝ (stadium δ w) (σ, 0) v).1 = 0 := by
      have := hv.1
      rwa [div_eq_zero_iff, or_iff_left hc] at this
    have h2 : (fderiv ℝ (stadium δ w) (σ, 0) v).2 = 0 := (mul_eq_zero.1 hv.2).resolve_left hε0
    exact (injective_iff_map_eq_zero _).1 (injective_fderiv_stadium hδ hδ' hw σ) v
      (Prod.ext h1 h2)
  · rw [fderiv_stadium_strip_apply hδ hδ' hw, fderiv_stadium_apply_one_zero hδ hδ' hw]
    simp only [abs_mul, abs_div, hε, one_mul]
    rcases le_or_gt 0 (sin (2 * π * σ)) with hs | hs
    · rw [deriv_stadiumHeight_of_sin_nonneg w hs, abs_zero]
      have := deriv_stadiumLam_pos_of_sin_nonneg hδ hδ' hs
      have : 0 < |deriv (stadiumLam δ) σ| := abs_pos.2 this.ne'
      positivity
    · have hl : stadiumLam δ σ ∈ Icc δ (1 - δ) := hσ.resolve_left (not_le.2 hs)
      have hcos := abs_cos_mul_le_of_stadiumLam_mem hδ hδ' hs hl
      have hL := deriv_stadiumLam_le_of_abs_cos_mul_le hδ hδ' hs hcos
      have hLpos : 0 < |deriv (stadiumLam δ) σ| := by
        have : 0 < 3 * π * δ / 4 := by have := pi_pos; positivity
        exact abs_pos.2 (by linarith : deriv (stadiumLam δ) σ < 0).ne
      have hH := abs_deriv_stadiumHeight_le hδ hδ' hs hcos hw
      have hHle := stadiumHeight_le hw.le σ
      have hK : (0 : ℝ) ≤ 16 / (3 * δ ^ 2) := by positivity
      have h1 : |deriv (stadiumHeight w) σ| ≤
          16 / (3 * δ ^ 2) * w * |deriv (stadiumLam δ) σ| :=
        hH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHle hK) hLpos.le)
      have h2 : 16 / (3 * δ ^ 2) * w * |deriv (stadiumLam δ) σ| <
          4 * (|deriv (stadiumLam δ) σ| / |c|) := by
        rw [← mul_div_assoc, lt_div_iff₀ hcpos]
        nlinarith
      exact h1.trans_lt h2

end Real
