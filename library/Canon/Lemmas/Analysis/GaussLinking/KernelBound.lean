/-
Bounds for the determinant and the scalar product in the maximum norm of `ℝ × ℝ × ℝ`.
-/
import Canon.Lemmas.Analysis.GaussLinking.PlaneIntegral

/-!
# Bounds in the maximum norm

The kernel `det (a, b, d) / |d|³` of the Gauss linking integral is written with the determinant
and the Euclidean scalar product of `ℝ × ℝ × ℝ`, while the norm of this product space is the
maximum norm. These are the comparisons between the two.

## Main results

* `GaussLinking.abs_det3_le`, `GaussLinking.abs_dot3_le`: bounds in the maximum norm.
* `GaussLinking.norm_le_sqrt_dot3`: the maximum norm is at most the Euclidean length.
-/

open MeasureTheory Set Filter Topology Real

namespace GaussLinking

/-! ### Elementary bounds in the maximum norm -/

/-- Each coordinate of a vector of `ℝ × ℝ × ℝ` is bounded by its (maximum) norm. -/
theorem abs_coord_le (a : ℝ × ℝ × ℝ) : |a.1| ≤ ‖a‖ ∧ |a.2.1| ≤ ‖a‖ ∧ |a.2.2| ≤ ‖a‖ := by
  obtain ⟨a1, a2, a3⟩ := a
  simp only [Prod.norm_mk, Real.norm_eq_abs]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The determinant of three vectors is bounded by six times the product of their norms. -/
theorem abs_det3_le (a b c : ℝ × ℝ × ℝ) : |det3 a b c| ≤ 6 * ‖a‖ * ‖b‖ * ‖c‖ := by
  obtain ⟨ha1, ha2, ha3⟩ := abs_coord_le a
  obtain ⟨hb1, hb2, hb3⟩ := abs_coord_le b
  obtain ⟨hc1, hc2, hc3⟩ := abs_coord_le c
  have hA := norm_nonneg a
  have hB := norm_nonneg b
  have hC := norm_nonneg c
  have key : ∀ x y z : ℝ, |x| ≤ ‖a‖ → |y| ≤ ‖b‖ → |z| ≤ ‖c‖ → |x * (y * z)| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
    intro x y z hx hy hz
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) hB) (by positivity) hA
  unfold det3
  have e : a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1)
      + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1) =
      a.1 * (b.2.1 * c.2.2) - a.1 * (b.2.2 * c.2.1) - a.2.1 * (b.1 * c.2.2)
        + a.2.1 * (b.2.2 * c.1) + a.2.2 * (b.1 * c.2.1) - a.2.2 * (b.2.1 * c.1) := by ring
  rw [e]
  have t1 := key _ _ _ ha1 hb2 hc3
  have t2 := key _ _ _ ha1 hb3 hc2
  have t3 := key _ _ _ ha2 hb1 hc3
  have t4 := key _ _ _ ha2 hb3 hc1
  have t5 := key _ _ _ ha3 hb1 hc2
  have t6 := key _ _ _ ha3 hb2 hc1
  rw [abs_le] at t1 t2 t3 t4 t5 t6 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

/-- The scalar product of two vectors is bounded by three times the product of their norms. -/
theorem abs_dot3_le (a b : ℝ × ℝ × ℝ) : |dot3 a b| ≤ 3 * ‖a‖ * ‖b‖ := by
  obtain ⟨ha1, ha2, ha3⟩ := abs_coord_le a
  obtain ⟨hb1, hb2, hb3⟩ := abs_coord_le b
  have hA := norm_nonneg a
  have hB := norm_nonneg b
  have key : ∀ x y : ℝ, |x| ≤ ‖a‖ → |y| ≤ ‖b‖ → |x * y| ≤ ‖a‖ * ‖b‖ := by
    intro x y hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hA
  unfold dot3
  have t1 := key _ _ ha1 hb1
  have t2 := key _ _ ha2 hb2
  have t3 := key _ _ ha3 hb3
  rw [abs_le] at t1 t2 t3 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- The maximum norm of a vector is at most its Euclidean length. -/
theorem norm_le_sqrt_dot3 (a : ℝ × ℝ × ℝ) : ‖a‖ ≤ Real.sqrt (dot3 a a) := by
  apply Real.le_sqrt_of_sq_le
  obtain ⟨a1, a2, a3⟩ := a
  simp only [Prod.norm_mk, Real.norm_eq_abs, dot3]
  rcases max_cases |a1| (max |a2| |a3|) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, sq_abs]; nlinarith [sq_nonneg a2, sq_nonneg a3]
  · rw [h]
    rcases max_cases |a2| |a3| with ⟨h', _⟩ | ⟨h', _⟩
    · rw [h', sq_abs]; nlinarith [sq_nonneg a1, sq_nonneg a3]
    · rw [h', sq_abs]; nlinarith [sq_nonneg a1, sq_nonneg a2]

end GaussLinking
