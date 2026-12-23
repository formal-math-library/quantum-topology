/-
Space mapped radially onto the plane times the line, the unit ball onto a ball of the gauge.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Gauge

/-!
# The ball of the gauge

`ballMap` is a homeomorphism of space with the plane times the line that carries the ball of
radius `r` onto the ball of gauge radius `r / 2`; it is linear near the axis.
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as the plane times the line, last coordinate last. -/
def axisSplit : E3 ≃L[ℝ] Plane × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (!₂[v 0, v 1], v 2)
      invFun := fun p => !₂[p.1 0, p.1 1, p.2]
      map_add' := fun v w => Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
      map_smul' := fun c v => Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun p => Prod.ext (by ext i; fin_cases i <;> simp) (by simp) }

/-- Splitting off the axis keeps the squared length. -/
theorem sqLen_axisSplit (v : E3) : sqLen (axisSplit v) = ‖v‖ ^ 2 := by
  show ‖(!₂[v 0, v 1] : Plane)‖ ^ 2 + v 2 ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Fin.sum_univ_three]

/-- The norm of a vector is the square root of the squared length of its splitting. -/
theorem norm_eq_sqrt_sqLen (v : E3) : ‖v‖ = √(sqLen (axisSplit v)) := by
  rw [sqLen_axisSplit, Real.sqrt_sq (norm_nonneg v)]

/-- The length is homogeneous for scalars that are not negative. -/
theorem sqrt_sqLen_smul {c : ℝ} (hc : 0 ≤ c) (w : Plane × ℝ) :
    √(sqLen (c • w)) = c * √(sqLen w) := by
  have e : sqLen (c • w) = c ^ 2 * sqLen w := by
    simp only [sqLen, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc,
      smul_eq_mul, mul_pow, mul_add]
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The radial map. -/
def ballMap (v : E3) : Plane × ℝ :=
  (‖v‖ / (2 * gauge (axisSplit v))) • axisSplit v

/-- The inverse radial map. -/
def ballMapInv (w : Plane × ℝ) : E3 :=
  axisSplit.symm ((2 * gauge w / √(sqLen w)) • w)

/-- The gauge of the image of a vector is half of its norm. -/
theorem gauge_ballMap (v : E3) : gauge (ballMap v) = ‖v‖ / 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ballMap]
  have hg : 0 < gauge (axisSplit v) := gauge_pos (by simpa using hv)
  rw [ballMap, gauge_smul (div_nonneg (norm_nonneg v) (by linarith))]
  field_simp

/-- The inverse radial map undoes the radial map. -/
theorem ballMapInv_ballMap (v : E3) : ballMapInv (ballMap v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ballMap, ballMapInv]
  have hg : 0 < gauge (axisSplit v) := gauge_pos (by simpa using hv)
  have hn := norm_pos_iff.2 hv
  rw [ballMapInv, gauge_ballMap, ballMap,
    sqrt_sqLen_smul (div_nonneg (norm_nonneg v) (by linarith)), ← norm_eq_sqrt_sqLen, smul_smul]
  have e : 2 * (‖v‖ / 2) / (‖v‖ / (2 * gauge (axisSplit v)) * ‖v‖) *
      (‖v‖ / (2 * gauge (axisSplit v))) = 1 := by
    field_simp
  rw [e, one_smul, axisSplit.symm_apply_apply]

/-- The radial map undoes its inverse. -/
theorem ballMap_ballMapInv (w : Plane × ℝ) : ballMap (ballMapInv w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [ballMap, ballMapInv]
  have hg := gauge_pos hw
  have hs := Real.sqrt_pos.2 (sqLen_pos hw)
  have hc : 0 ≤ 2 * gauge w / √(sqLen w) := div_nonneg (by linarith) hs.le
  have hA : axisSplit (ballMapInv w) = (2 * gauge w / √(sqLen w)) • w :=
    axisSplit.apply_symm_apply _
  rw [ballMap, norm_eq_sqrt_sqLen, hA, sqrt_sqLen_smul hc, gauge_smul hc, smul_smul]
  have e : 2 * gauge w / √(sqLen w) * √(sqLen w) / (2 * (2 * gauge w / √(sqLen w) * gauge w)) *
      (2 * gauge w / √(sqLen w)) = 1 := by
    field_simp
  rw [e, one_smul]

/-- The radial map is continuous, at the origin too. -/
theorem continuous_ballMap : Continuous ballMap := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · have hb : ∀ u : E3, ‖ballMap u‖ ≤ 2 * ‖axisSplit u‖ := fun u => by
      rcases eq_or_ne u 0 with rfl | hu
      · simp [ballMap]
      have hg : 0 < gauge (axisSplit u) := gauge_pos (by simpa using hu)
      have h₄ : ‖u‖ ≤ 4 * gauge (axisSplit u) := by
        rw [norm_eq_sqrt_sqLen]
        exact sqrt_sqLen_le _
      rw [ballMap, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg u) (by linarith))]
      exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by linarith)]; linarith)
        (norm_nonneg _)
    rw [ContinuousAt, show ballMap 0 = 0 by simp [ballMap]]
    exact squeeze_zero_norm hb
      ((continuous_const.mul axisSplit.continuous.norm).tendsto' _ _ (by simp))
  · exact (continuous_norm.continuousAt.div (continuousAt_const.mul
      (continuous_gauge.comp axisSplit.continuous).continuousAt)
      (mul_ne_zero two_ne_zero (gauge_pos (by simpa using hv)).ne')).smul
      axisSplit.continuous.continuousAt

/-- The inverse radial map is continuous, at the origin too. -/
theorem continuous_ballMapInv : Continuous ballMapInv := by
  refine axisSplit.symm.continuous.comp (continuous_iff_continuousAt.2 fun w => ?_)
  rcases eq_or_ne w 0 with rfl | hw
  · have hb : ∀ u : Plane × ℝ, ‖(2 * gauge u / √(sqLen u)) • u‖ ≤ 2 * ‖u‖ := fun u => by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      have hs := Real.sqrt_pos.2 (sqLen_pos hu)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [gauge_nonneg u]) hs.le)]
      exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hs]; linarith [gauge_le u])
        (norm_nonneg _)
    rw [ContinuousAt, smul_zero]
    exact squeeze_zero_norm hb
      ((continuous_const.mul continuous_norm).tendsto' _ _ (by simp))
  · exact ((continuousAt_const.mul continuous_gauge.continuousAt).div
      (Real.continuous_sqrt.comp ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2) :
        Continuous sqLen)).continuousAt
      (Real.sqrt_pos.2 (sqLen_pos hw)).ne').smul continuousAt_id

/-- The radial homeomorphism. -/
def ballHomeomorph : E3 ≃ₜ Plane × ℝ where
  toFun := ballMap
  invFun := ballMapInv
  left_inv := ballMapInv_ballMap
  right_inv := ballMap_ballMapInv
  continuous_toFun := continuous_ballMap
  continuous_invFun := continuous_ballMapInv

/-- A point of the upper axis. -/
def axisPoint : E3 := axisSplit.symm ((0 : Plane), (1 : ℝ))

/-- Near the axis the radial map is linear. -/
theorem ballMap_eventuallyEq :
    ballMap =ᶠ[𝓝 axisPoint] fun v => (1 / 2 : ℝ) • axisSplit v := by
  have hp : ‖(axisSplit axisPoint).1‖ < |(axisSplit axisPoint).2| := by
    rw [axisPoint, axisSplit.apply_symm_apply]
    simp
  filter_upwards [((isOpen_lt continuous_fst.norm continuous_snd.abs).preimage
    axisSplit.continuous).mem_nhds hp] with v hv
  have hv' : ‖(axisSplit v).1‖ < |(axisSplit v).2| := hv
  have hn : ‖v‖ ≠ 0 := fun e => by
    rw [norm_eq_zero.1 e, map_zero] at hv'
    simp at hv'
  rw [ballMap, gauge_of_steep hv'.le, ← norm_eq_sqrt_sqLen,
    div_mul_cancel_right₀ hn, one_div]

end Canon.BoundaryJoin

end
