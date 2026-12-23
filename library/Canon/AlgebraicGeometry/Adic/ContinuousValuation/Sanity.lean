import Canon.AlgebraicGeometry.Adic.TateDisc.GaussMul
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.PowerSeries.GaussNorm

/-!
# Tests for the values at the Gauss points of a disc

Over a complete nonarchimedean field the values are multiplicative, at the centre `0` they are the
values of Mathlib's Gauss norm, and over an algebraically closed field they are the suprema over
the points of the disc. Over `ℚ₂` they are not.
-/

noncomputable section

namespace ComplementaryLemmas.GaussPointSanity

open scoped NNReal

section

variable {L : Type*} [NormedField L]

/-- The value at a Gauss point, in the notation of `ComplementaryLemmas.GaussNorm`. -/
theorem gaussPoint_eq_value (x : L) (r : ℝ≥0) (f : PowerSeries L) :
    PowerSeries.gaussPoint x r f = GaussNorm.value x r f := by
  simp only [PowerSeries.gaussPoint, GaussNorm.value, GaussNorm.coeff_expansion]

/-- At the centre `0` the value is the Gauss norm of Mathlib. -/
theorem coe_gaussPoint_zero (r : ℝ≥0) (f : PowerSeries L) :
    (PowerSeries.gaussPoint 0 r f : ℝ) = f.gaussNorm (NormedField.toAbsoluteValue L) r := by
  rw [PowerSeries.gaussNorm_eq, PowerSeries.gaussPoint, NNReal.coe_iSup]
  refine congrArg iSup (funext fun n => ?_)
  rw [tsum_eq_single n fun m hm => ?_]
  · rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    rfl
  · rcases hm.lt_or_gt with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt h), mul_zero]

variable [IsUltrametricDist L] [CompleteSpace L]

/-- The value at a Gauss point is multiplicative on the series that converge on the closed unit
disc. -/
theorem gaussPoint_mul {x : L} (hx : ‖x‖ ≤ 1) {r : ℝ≥0} (hr : r ≤ 1) {f g : PowerSeries L}
    (hf : f.IsRestricted 1) (hg : g.IsRestricted 1) :
    PowerSeries.gaussPoint x r (f * g) =
      PowerSeries.gaussPoint x r f * PowerSeries.gaussPoint x r g := by
  simp only [gaussPoint_eq_value]
  exact GaussNorm.value_mul one_pos hf hg hx hr

/-- If the values of `L` are dense, as those of an algebraically closed field are, then the value of
`f` at the Gauss point of `D(x, r)` is the supremum of `|f(y)|` over the points `y` of this disc. -/
theorem gaussPoint_eq_iSup (hL : ∀ a b : ℝ, 0 < a → a < b → ∃ z : L, a < ‖z‖ ∧ ‖z‖ < b) {x : L}
    (hx : ‖x‖ ≤ 1) {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : PowerSeries L}
    (hf : f.IsRestricted 1) :
    PowerSeries.gaussPoint x r f =
      ⨆ y : Metric.closedBall x (r : ℝ), ‖∑' n, PowerSeries.coeff n f * (y : L) ^ n‖₊ := by
  rw [gaussPoint_eq_value]
  exact (GaussNorm.iSup_nnnorm_eval_eq_value hL one_pos hf hx hr1 hr0).symm

end

/-- Over `ℚ₂` the value of `T (T - 1)` at the Gauss point `0_1` is the product of the values of
`T` and `T - 1`, although `|y (y - 1)| < 1` at every point `y` of the unit disc of `ℚ₂`. -/
theorem gaussPoint_padic_mul :
    PowerSeries.gaussPoint (0 : ℚ_[2]) 1 (PowerSeries.X * (PowerSeries.X - 1)) =
      PowerSeries.gaussPoint (0 : ℚ_[2]) 1 PowerSeries.X *
        PowerSeries.gaussPoint (0 : ℚ_[2]) 1 (PowerSeries.X - 1) := by
  have hX : PowerSeries.IsRestricted 1 (PowerSeries.X : PowerSeries ℚ_[2]) :=
    PowerSeries.isRestricted_monomial _ 1 1
  refine gaussPoint_mul (by rw [norm_zero]; exact zero_le_one) le_rfl hX ?_
  rw [sub_eq_add_neg]
  exact PowerSeries.isRestricted.add _ hX
    (PowerSeries.isRestricted.neg _ (PowerSeries.isRestricted_one _))

/-- At the Gauss point of the disc `D(1, 1/2)` over `ℚ₂` the value of `T - 1` is the radius. -/
theorem gaussPoint_padic_radius :
    PowerSeries.gaussPoint (1 : ℚ_[2]) 2⁻¹ (PowerSeries.X - 1) = 2⁻¹ := by
  have h := TateDisc.gp_X_sub_C (1 : ℚ_[2]) 2⁻¹ 1
  rwa [TateDisc.gp, map_sub, TateDisc.toPowerSeries_X, TateDisc.toPowerSeries_C, map_one, sub_self,
    nnnorm_zero, max_eq_left zero_le, ← gaussPoint_eq_value] at h

end ComplementaryLemmas.GaussPointSanity
