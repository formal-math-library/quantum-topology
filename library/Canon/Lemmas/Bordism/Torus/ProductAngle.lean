/-
The angle chart of the torus around the point with all angles zero.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The angle chart of a torus

The unit circle is the set of `p : ℝ × ℝ` with `p.1 ^ 2 + p.2 ^ 2 = 1`, the torus its power.  The
height `∑ (1 - p i).1` is `0` only at the base point, and below `1` the global smooth map
`circleChart` turns it into the squared length: `∑ (circleChart (p i)) ^ 2 = height p`.  The
global smooth covector field `circleSpeed` trivialises the tangent lines of the circle and is the
derivative of the chart where the first coordinate is positive.

## Main results

* `HigherBord.Torus.sum_sq_torusChart`: the height in the chart.
* `HigherBord.Torus.circleSpeed_injOn`: the trivialisation of the tangent lines.
* `HigherBord.Torus.fderiv_circleChart`: it is the derivative of the chart.
* `HigherBord.Torus.exists_tangent_height_ne`: the heights in `(0, 2)` are regular.
-/

noncomputable section

open scoped ContDiff

namespace HigherBord.Torus

/-- A smooth function of the first coordinate that is `1` from `0` on and `0` up to `-1/2`. -/
def cosineCutoff (c : ℝ) : ℝ := Real.smoothTransition (2 * c + 1)

/-- The cutoff is smooth. -/
theorem contDiff_cosineCutoff : ContDiff ℝ ∞ cosineCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.const_smul (2 : ℝ)).add contDiff_const)

/-- The cutoff is `1` at non-negative numbers. -/
theorem cosineCutoff_of_nonneg {c : ℝ} (hc : 0 ≤ c) : cosineCutoff c = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The radicand of the chart is positive. -/
theorem one_add_cosineCutoff_mul_pos (c : ℝ) : 0 < 1 + cosineCutoff c * c := by
  have h0 := Real.smoothTransition.nonneg (2 * c + 1)
  have h1 := Real.smoothTransition.le_one (2 * c + 1)
  rcases le_or_gt 0 c with hc | hc
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h0 hc)
  · rcases le_or_gt c (-1 / 2) with h2 | h2
    · rw [show cosineCutoff c = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    · unfold cosineCutoff
      nlinarith

/-- The chart of the circle around `(1, 0)`: `sin θ / √(1 + cos θ) = √2 sin (θ / 2)` there. -/
def circleChart (p : ℝ × ℝ) : ℝ :=
  cosineCutoff p.1 * p.2 / √(1 + cosineCutoff p.1 * p.1)

/-- The chart of the circle is smooth on the plane. -/
theorem contDiff_circleChart : ContDiff ℝ ∞ circleChart := by
  have hχ : ContDiff ℝ ∞ fun p : ℝ × ℝ => cosineCutoff p.1 :=
    contDiff_cosineCutoff.comp contDiff_fst
  exact (hχ.mul contDiff_snd).div
    ((contDiff_const.add (hχ.mul contDiff_fst)).sqrt
      fun p => (one_add_cosineCutoff_mul_pos p.1).ne')
    fun p => Real.sqrt_ne_zero'.2 (one_add_cosineCutoff_mul_pos p.1)

/-- On the right half of the circle the square of the chart is `1 - p.1`. -/
theorem circleChart_sq {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) (h : 0 ≤ p.1) :
    circleChart p ^ 2 = 1 - p.1 := by
  rw [circleChart, cosineCutoff_of_nonneg h, one_mul, one_mul, div_pow,
    Real.sq_sqrt (by linarith), div_eq_iff (by linarith : (1 : ℝ) + p.1 ≠ 0)]
  nlinarith

/-- The parametrisation of the circle near `(1, 0)` that is inverse to the chart; outside
`[-1, 1]` it is only a smooth extension. -/
def circleParam (y : ℝ) : ℝ × ℝ :=
  (1 - y ^ 2, y * √(2 - y ^ 2 * (1 - Real.smoothTransition (y ^ 2 - 1))))

/-- The radicand of the parametrisation is positive. -/
theorem two_sub_pos (y : ℝ) : 0 < 2 - y ^ 2 * (1 - Real.smoothTransition (y ^ 2 - 1)) := by
  have h0 := Real.smoothTransition.nonneg (y ^ 2 - 1)
  have h1 := Real.smoothTransition.le_one (y ^ 2 - 1)
  rcases lt_or_ge (y ^ 2) 2 with hy | hy
  · nlinarith [sq_nonneg y]
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

/-- The parametrisation is smooth on the line. -/
theorem contDiff_circleParam : ContDiff ℝ ∞ circleParam := by
  have h : ContDiff ℝ ∞ fun y : ℝ => y ^ 2 := contDiff_id.pow 2
  exact (contDiff_const.sub h).prodMk (contDiff_id.mul
    ((contDiff_const.sub (h.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (h.sub contDiff_const))))).sqrt
        fun y => (two_sub_pos y).ne'))

/-- The value of the parametrisation on `[-1, 1]`. -/
theorem circleParam_of_sq_le_one {y : ℝ} (hy : y ^ 2 ≤ 1) :
    circleParam y = (1 - y ^ 2, y * √(2 - y ^ 2)) := by
  rw [circleParam, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- The parametrisation lands in the circle. -/
theorem circleParam_mem {y : ℝ} (hy : y ^ 2 ≤ 1) :
    (circleParam y).1 ^ 2 + (circleParam y).2 ^ 2 = 1 := by
  rw [circleParam_of_sq_le_one hy]
  show (1 - y ^ 2) ^ 2 + (y * √(2 - y ^ 2)) ^ 2 = 1
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-- The chart inverts the parametrisation. -/
theorem circleChart_circleParam {y : ℝ} (hy : y ^ 2 ≤ 1) : circleChart (circleParam y) = y := by
  rw [circleParam_of_sq_le_one hy, circleChart,
    cosineCutoff_of_nonneg (show (0 : ℝ) ≤ 1 - y ^ 2 by linarith), one_mul, one_mul,
    show (1 : ℝ) + (1 - y ^ 2) = 2 - y ^ 2 by ring,
    mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.2 (by linarith))]

/-- The parametrisation inverts the chart on the right half of the circle. -/
theorem circleParam_circleChart {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) (h : 0 ≤ p.1) :
    circleParam (circleChart p) = p := by
  have hs := circleChart_sq hp h
  rw [circleParam_of_sq_le_one (by linarith)]
  refine Prod.ext (show 1 - circleChart p ^ 2 = p.1 by linarith) ?_
  show circleChart p * √(2 - circleChart p ^ 2) = p.2
  rw [hs, circleChart, cosineCutoff_of_nonneg h, one_mul, one_mul,
    show (2 : ℝ) - (1 - p.1) = 1 + p.1 by ring,
    div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 (by linarith))]

/-- The positive speed of the chart with respect to the angle, extended to the plane. -/
def chartSpeed (c : ℝ) : ℝ :=
  cosineCutoff c * (√(1 + cosineCutoff c * c) / 2) + (1 - cosineCutoff c)

/-- The speed is smooth. -/
theorem contDiff_chartSpeed : ContDiff ℝ ∞ chartSpeed :=
  (contDiff_cosineCutoff.mul (((contDiff_const.add (contDiff_cosineCutoff.mul contDiff_id)).sqrt
    fun c => (one_add_cosineCutoff_mul_pos c).ne').div_const 2)).add
      (contDiff_const.sub contDiff_cosineCutoff)

/-- The speed is positive. -/
theorem chartSpeed_pos (c : ℝ) : 0 < chartSpeed c := by
  have h0 : 0 ≤ cosineCutoff c := Real.smoothTransition.nonneg _
  have h1 : cosineCutoff c ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 < √(1 + cosineCutoff c * c) / 2 :=
    div_pos (Real.sqrt_pos.2 (one_add_cosineCutoff_mul_pos c)) two_pos
  rcases h1.eq_or_lt with h | h
  · rw [chartSpeed, h, one_mul, sub_self, add_zero]
    rwa [h] at h2
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 h2.le) (sub_pos.2 h)

/-- The trivialisation of the tangent lines of the circle: the angular velocity times the speed
of the chart. -/
def circleSpeed (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  chartSpeed p.1 • (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The trivialisation in coordinates. -/
theorem circleSpeed_apply (p v : ℝ × ℝ) :
    circleSpeed p v = chartSpeed p.1 * (p.1 * v.2 - p.2 * v.1) := by
  simp [circleSpeed]

/-- The trivialisation depends smoothly on the point. -/
theorem contDiff_circleSpeed : ContDiff ℝ ∞ circleSpeed :=
  (contDiff_chartSpeed.comp contDiff_fst).smul
    ((contDiff_fst.smul contDiff_const).sub (contDiff_snd.smul contDiff_const))

/-- A tangent vector of the circle with value `0` is `0`. -/
theorem circleSpeed_injOn {p v : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1)
    (hv : p.1 * v.1 + p.2 * v.2 = 0) (h : circleSpeed p v = 0) : v = 0 := by
  rw [circleSpeed_apply, mul_eq_zero, or_iff_right (chartSpeed_pos p.1).ne'] at h
  refine Prod.ext ?_ ?_
  · show v.1 = 0
    linear_combination p.1 * hv - p.2 * h - v.1 * hp
  · show v.2 = 0
    linear_combination p.2 * hv + p.1 * h - v.2 * hp

/-- Where the first coordinate is positive the trivialisation is the derivative of the chart on
tangent vectors. -/
theorem fderiv_circleChart {p v : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1)
    (hv : p.1 * v.1 + p.2 * v.2 = 0) (h : 0 < p.1) :
    fderiv ℝ circleChart p v = circleSpeed p v := by
  have hev : circleChart =ᶠ[nhds p] fun q => q.2 * (√(1 + q.1))⁻¹ := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with q hq
    rw [circleChart, cosineCutoff_of_nonneg hq.le, one_mul, one_mul, div_eq_mul_inv]
  have hpos : (0 : ℝ) < 1 + p.1 := by linarith
  have hsne : √(1 + p.1) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
  have hd : HasFDerivAt (fun q : ℝ × ℝ => q.2 * (√(1 + q.1))⁻¹)
      (p.2 • (-(√(1 + p.1) ^ 2)⁻¹ • ((1 / (2 * √(1 + p.1))) • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (√(1 + p.1))⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd).mul
      ((hasDerivAt_inv hsne).comp_hasFDerivAt p ((hasFDerivAt_fst.const_add 1).sqrt hpos.ne'))
  rw [hev.fderiv_eq, hd.fderiv, circleSpeed_apply, chartSpeed, cosineCutoff_of_nonneg h.le]
  simp only [one_mul, sub_self, add_zero, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have hs : √(1 + p.1) ^ 2 = 1 + p.1 := Real.sq_sqrt hpos.le
  generalize hr : √(1 + p.1) = r at hs hsne
  field_simp
  linear_combination p.2 * (p.1 + 2) * hv - v.2 * (p.1 + 2) * hp +
    (2 * v.2 - (r ^ 2 + 1 + p.1) * (p.1 * v.2 - p.2 * v.1)) * hs

section Pi

variable {m : ℕ}

/-- The height of a point of the torus. -/
def torusHeight (p : Fin m → ℝ × ℝ) : ℝ := ∑ i, (1 - (p i).1)

/-- The chart of the torus. -/
def torusChart (p : Fin m → ℝ × ℝ) (i : Fin m) : ℝ := circleChart (p i)

/-- The parametrisation of the torus near the base point. -/
def torusParam (y : Fin m → ℝ) (i : Fin m) : ℝ × ℝ := circleParam (y i)

/-- The height is smooth. -/
theorem contDiff_torusHeight : ContDiff ℝ ∞ (torusHeight (m := m)) :=
  ContDiff.sum fun i _ => contDiff_const.sub (contDiff_fst.comp (contDiff_apply ℝ (ℝ × ℝ) i))

/-- Below height `1` every first coordinate is positive. -/
theorem fst_pos_of_height_lt_one {p : Fin m → ℝ × ℝ}
    (hp : ∀ i, (p i).1 ^ 2 + (p i).2 ^ 2 = 1) (h : torusHeight p < 1) (i : Fin m) :
    0 < (p i).1 := by
  have hle : 1 - (p i).1 ≤ torusHeight p :=
    Finset.single_le_sum (f := fun i => 1 - (p i).1)
      (fun j _ => sub_nonneg.2 (by nlinarith [hp j, sq_nonneg (p j).2])) (Finset.mem_univ i)
  linarith

/-- Below height `1` the squared length in the chart is the height. -/
theorem sum_sq_torusChart {p : Fin m → ℝ × ℝ} (hp : ∀ i, (p i).1 ^ 2 + (p i).2 ^ 2 = 1)
    (h : torusHeight p < 1) : ∑ i, torusChart p i ^ 2 = torusHeight p :=
  Finset.sum_congr rfl fun i _ => circleChart_sq (hp i) (fst_pos_of_height_lt_one hp h i).le

/-- A coordinate of a vector of squared length at most `1`. -/
theorem sq_le_one_of_sum_sq_le_one {y : Fin m → ℝ} (hy : ∑ i, y i ^ 2 ≤ 1) (i : Fin m) :
    y i ^ 2 ≤ 1 :=
  (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)).trans hy

/-- The height of a parametrised point is the squared length. -/
theorem torusHeight_torusParam (y : Fin m → ℝ) : torusHeight (torusParam y) = ∑ i, y i ^ 2 :=
  Finset.sum_congr rfl fun i _ => show 1 - (1 - y i ^ 2) = y i ^ 2 by ring

/-- The heights strictly between `0` and `2` are regular on the torus. -/
theorem exists_tangent_height_ne {p : Fin m → ℝ × ℝ}
    (hp : ∀ i, (p i).1 ^ 2 + (p i).2 ^ 2 = 1) (h0 : 0 < torusHeight p) (h2 : torusHeight p < 2) :
    ∃ v : Fin m → ℝ × ℝ, (∀ i, (p i).1 * (v i).1 + (p i).2 * (v i).2 = 0) ∧
      fderiv ℝ torusHeight p v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, (p i).2 ≠ 0 := by
    by_contra hne
    push Not at hne
    have hval : ∀ i, 1 - (p i).1 = 0 ∨ 1 - (p i).1 = 2 := fun i => by
      have h1 : (p i).1 ^ 2 = 1 := by simpa [hne i] using hp i
      rcases sq_eq_one_iff.1 h1 with h | h <;> [left; right] <;> rw [h] <;> norm_num
    rcases em (∃ i, 1 - (p i).1 = 2) with ⟨i, hi⟩ | hall
    · have := Finset.single_le_sum (f := fun i => 1 - (p i).1)
        (fun j _ => by rcases hval j with h | h <;> rw [h]; norm_num) (Finset.mem_univ i)
      rw [hi] at this
      exact h2.not_ge this
    · push Not at hall
      exact h0.ne' (Finset.sum_eq_zero fun i _ => (hval i).resolve_right (hall i))
  refine ⟨Pi.single i (-(p i).2, (p i).1), fun j => ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · simp only [Pi.single_eq_same]
      ring
    · simp [hji]
  · have hd : HasFDerivAt (torusHeight (m := m))
        (∑ j, -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.proj (φ := fun _ : Fin m => ℝ × ℝ) j))) p :=
      HasFDerivAt.fun_sum fun j _ =>
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.proj (φ := fun _ : Fin m => ℝ × ℝ) j)).hasFDerivAt).const_sub 1
    rw [hd.fderiv, sum_apply, Finset.sum_eq_single i]
    · simpa using hi
    · intro j _ hji
      simp [hji]
    · simp

end Pi

end HigherBord.Torus
