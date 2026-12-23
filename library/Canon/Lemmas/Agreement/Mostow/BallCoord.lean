/-
The hyperboloid coordinates of the unit ball.
-/
import Canon.Lemmas.Agreement.Mostow.BallCurvature
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength

/-!
# From the unit ball to the hyperboloid

The map `x ↦ 2 x / (1 - |x|²)` is a bijection from the unit ball to the coordinate space of the
hyperboloid, with inverse `v ↦ v / (1 + √(1 + |v|²))`.

* `RefAgreement.Mostow.metric_fderiv_ballCoord`: it pulls the metric of the hyperboloid back to
  `(2 / (1 - |x|²))² ⟨·, ·⟩`.
* `RefAgreement.Mostow.lorentzProd_ballCoord`: the Lorentz product of two images is
  `1 + 2 |x - y|² / ((1 - |x|²) (1 - |y|²))`.
-/

open Real Metric Set Filter Hyperbolic
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace RefAgreement.Mostow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared norm of the coordinates of a point of the ball. -/
theorem norm_sq_ballCoord (x : E) :
    ‖(2 / (1 - ‖x‖ ^ 2)) • x‖ ^ 2 = (2 / (1 - ‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The last coordinate over a point of the ball. -/
theorem time_ballCoord {x : E} (hx : ‖x‖ < 1) :
    HyperboloidCoord.time ((2 / (1 - ‖x‖ ^ 2)) • x) = (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) := by
  have h := one_sub_norm_sq_pos hx
  rw [HyperboloidCoord.time, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    norm_sq_ballCoord]
  field_simp
  ring

/-- The vector over which a point of the hyperboloid lies is the coordinate vector of a point of
the ball. -/
theorem norm_coordInv_lt_one (v : E) : ‖(1 + HyperboloidCoord.time v)⁻¹ • v‖ < 1 := by
  have ht := HyperboloidCoord.time_pos v
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_one₀ (by linarith)]
  nlinarith [HyperboloidCoord.time_sq v, norm_nonneg v]

/-- The inverse map followed by the coordinates is the identity. -/
theorem ballCoord_coordInv (v : E) :
    (2 / (1 - ‖(1 + HyperboloidCoord.time v)⁻¹ • v‖ ^ 2)) •
      ((1 + HyperboloidCoord.time v)⁻¹ • v) = v := by
  have ht := HyperboloidCoord.time_pos v
  have hs := HyperboloidCoord.time_sq v
  have h : 1 - ‖(1 + HyperboloidCoord.time v)⁻¹ • v‖ ^ 2 =
      2 / (1 + HyperboloidCoord.time v) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linear_combination hs
  rw [h, smul_smul]
  field_simp
  exact one_smul ℝ v

/-- The coordinates followed by the inverse map are the identity. -/
theorem coordInv_ballCoord {x : E} (hx : ‖x‖ < 1) :
    (1 + HyperboloidCoord.time ((2 / (1 - ‖x‖ ^ 2)) • x))⁻¹ • ((2 / (1 - ‖x‖ ^ 2)) • x) = x := by
  have h := one_sub_norm_sq_pos hx
  rw [time_ballCoord hx, smul_smul]
  have h2 : (1 + (1 + ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2))⁻¹ * (2 / (1 - ‖x‖ ^ 2)) = 1 := by
    field_simp
    ring
  rw [h2, one_smul]

/-- The inverse map is smooth. -/
theorem contDiff_coordInv :
    ContDiff ℝ ∞ (fun v : E => (1 + HyperboloidCoord.time v)⁻¹ • v) :=
  ((contDiff_const.add HyperboloidCoord.contDiff_time).inv fun v => by
    have := HyperboloidCoord.time_pos v
    positivity).smul contDiff_id

/-- The coordinates are smooth on the ball. -/
theorem contDiffOn_ballCoord :
    ContDiffOn ℝ ∞ (fun x : E => (2 / (1 - ‖x‖ ^ 2)) • x) (Metric.ball 0 1) := by
  refine ContDiffOn.smul (ContDiffOn.div contDiffOn_const
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn fun x hx => ?_) contDiffOn_id
  exact (one_sub_norm_sq_pos (mem_ball_zero_iff.1 hx)).ne'

/-- **The coordinates pull the metric of the hyperboloid back to the metric of the ball.** -/
theorem metric_fderiv_ballCoord {x : E} (hx : ‖x‖ < 1) (a b : E) :
    HyperboloidCoord.metric ((2 / (1 - ‖x‖ ^ 2)) • x)
      (fderiv ℝ (fun z : E => (2 / (1 - ‖z‖ ^ 2)) • z) x a)
      (fderiv ℝ (fun z : E => (2 / (1 - ‖z‖ ^ 2)) • z) x b) =
      (2 / (1 - ‖x‖ ^ 2)) ^ 2 * ⟪a, b⟫ := by
  have h := one_sub_norm_sq_pos hx
  have hd := (((hasFDerivAt_inv_one_sub_norm_sq hx).const_mul 2).smul
    (hasFDerivAt_id (𝕜 := ℝ) x)).congr_of_eventuallyEq
      (f₁ := fun z : E => (2 / (1 - ‖z‖ ^ 2)) • z)
      (Eventually.of_forall fun z => by simp [div_eq_mul_inv])
  rw [hd.fderiv, HyperboloidCoord.metric_apply, norm_sq_ballCoord]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, id_eq]
  rw [real_inner_comm x a]
  generalize hs : ‖x‖ ^ 2 = s at *
  have hs0 : 0 ≤ s := hs ▸ sq_nonneg _
  have hp : (1 - s) ^ 2 + 2 ^ 2 * s ≠ 0 := by positivity
  field_simp
  ring

/-- The Lorentz product of the coordinates of two points of the ball. -/
theorem lorentzProd_ballCoord {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HyperboloidCoord.time ((2 / (1 - ‖x‖ ^ 2)) • x) *
        HyperboloidCoord.time ((2 / (1 - ‖y‖ ^ 2)) • y) -
      ⟪(2 / (1 - ‖x‖ ^ 2)) • x, (2 / (1 - ‖y‖ ^ 2)) • y⟫ =
      1 + 2 * (‖x - y‖ ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2))) := by
  have h := one_sub_norm_sq_pos hx
  have h' := one_sub_norm_sq_pos hy
  rw [time_ballCoord hx, time_ballCoord hy, inner_smul_left, inner_smul_right,
    norm_sub_sq_real, RCLike.conj_to_real]
  field_simp
  ring

end RefAgreement.Mostow
