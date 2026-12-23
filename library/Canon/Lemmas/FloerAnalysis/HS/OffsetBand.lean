/-
A round band in which the translates cross the circle away from its top.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundBand

/-!
# A band about a round circle, off centre

About a round circle with centre `k` and radius `R` take polar coordinates about the inner point
`k - a` of the axis and the height `y` given by `|z - k|² - R² = 2 δ ρ y` for the distance `ρ`
from that point.  Then the circle with centre `k + η` through the two points of the first over
`k - a` is the graph of `(η / δ) cos θ`: translates crossing a circle near an end of its
diameter are waves.

## Main results

* `FloerAnalysis.HS.isBand_offsetBand`: under a disc they are band coordinates.
* `FloerAnalysis.HS.range_offsetBand_cos`: the translates as graphs.
-/

noncomputable section

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.HS

/-- The band about the image of the circle in the coordinates about `k - a`. -/
def offsetBand {S : Type*} (ψ : ℂ → S) (k R δ a : ℝ) (p : ℝ × ℝ) : S :=
  ψ (roundPoint (k - a) (Real.sqrt (R ^ 2 - a ^ 2)) δ
    (p.1, heightClamp p.2 + a / δ * Real.cos p.1))

variable {k R δ a : ℝ}

/-- The point of the axis is inside the circle. -/
theorem sqrt_sq_sub_sq_pos (ha : |a| < R) : 0 < Real.sqrt (R ^ 2 - a ^ 2) := by
  refine Real.sqrt_pos.2 ?_
  nlinarith [abs_nonneg a, sq_abs a]

/-- The form of the circle at a point of the coordinates. -/
theorem roundForm_offsetPoint (ha : |a| < R) (hδ : δ ≠ 0) (θ y : ℝ) :
    roundForm (k - R) (k + R) (roundPoint (k - a) (Real.sqrt (R ^ 2 - a ^ 2)) δ
      (θ, y + a / δ * Real.cos θ)) =
        2 * roundRadius (Real.sqrt (R ^ 2 - a ^ 2)) δ (y + a / δ * Real.cos θ) * (δ * y) := by
  rw [roundForm_roundPoint]
  have h := roundRadius_sq (Real.sqrt (R ^ 2 - a ^ 2)) δ (y + a / δ * Real.cos θ)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ R ^ 2 - a ^ 2 by nlinarith [abs_nonneg a, sq_abs a])
  have he : δ * (a / δ * Real.cos θ) = a * Real.cos θ := by field_simp
  set ρ := roundRadius (Real.sqrt (R ^ 2 - a ^ 2)) δ (y + a / δ * Real.cos θ)
  linear_combination h + hs + 2 * ρ * he

/-- The distance from the centre of the circle differs from the radius by two units of height at
most. -/
theorem abs_norm_offsetPoint_sub_le (ha : |a| < R) (hδ : 0 < δ) (θ y : ℝ) :
    |‖roundPoint (k - a) (Real.sqrt (R ^ 2 - a ^ 2)) δ (θ, y + a / δ * Real.cos θ) - (k : ℂ)‖ -
      R| ≤ 2 * δ * |y| := by
  set z := roundPoint (k - a) (Real.sqrt (R ^ 2 - a ^ 2)) δ (θ, y + a / δ * Real.cos θ) with hz
  have hR : 0 < R := (abs_nonneg a).trans_lt ha
  have hR' := sqrt_sq_sub_sq_pos ha
  set ρ := roundRadius (Real.sqrt (R ^ 2 - a ^ 2)) δ (y + a / δ * Real.cos θ)
  have hρ : 0 < ρ := roundRadius_pos hR' _
  have hform : (‖z - (k : ℂ)‖ - R) * (‖z - (k : ℂ)‖ + R) = 2 * ρ * (δ * y) := by
    rw [← roundForm_offsetPoint (k := k) ha hδ.ne' θ y, ← hz, roundForm_eq_norm,
      show (k - R + (k + R)) / 2 = k by ring, show (k + R - (k - R)) / 2 = R by ring]
    ring
  have hle : ρ ≤ ‖z - (k : ℂ)‖ + R := by
    have h := norm_sub_le_norm_sub_add_norm_sub z (k : ℂ) ((k - a : ℝ) : ℂ)
    rw [hz, norm_roundPoint_sub hR', ← hz, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show k - (k - a) = a by ring] at h
    linarith
  have hpos : 0 < ‖z - (k : ℂ)‖ + R := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  calc |‖z - (k : ℂ)‖ - R| * (‖z - (k : ℂ)‖ + R) = |2 * ρ * (δ * y)| := by
        rw [← hform, abs_mul, abs_of_pos hpos]
    _ = 2 * δ * |y| * ρ := by
        rw [abs_mul, abs_mul δ, abs_of_pos (mul_pos two_pos hρ), abs_of_pos hδ]
        ring
    _ ≤ 2 * δ * |y| * (‖z - (k : ℂ)‖ + R) := mul_le_mul_of_nonneg_left hle (by positivity)

/-- **The band.**  When the points of heights at most two lie in the disc, the coordinates
composed with it are band coordinates. -/
theorem isBand_offsetBand {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) (ha : |a| < R)
    (hδ : 0 < δ) (hO : ∀ θ y, |y| ≤ 2 →
      roundPoint (k - a) (Real.sqrt (R ^ 2 - a ^ 2)) δ (θ, y + a / δ * Real.cos θ) ∈ O) :
    Isotopy.IsBand (offsetBand ψ k R δ a) :=
  isBand_roundPoint_add h (sqrt_sq_sub_sq_pos ha) hδ (g := fun θ => a / δ * Real.cos θ)
    (contDiff_const.mul Real.contDiff_cos) (fun θ => by simp) hO

/-- **Translates are waves.**  The circle with centre `k + η δ` through the two points of the
circle over `k - a` is the graph of `η cos θ`. -/
theorem range_offsetBand_cos {S : Type*} (ψ : ℂ → S) (ha : |a| < R) (hδ : 0 < δ) {η : ℝ}
    (hη : |η| ≤ 1) :
    range (fun θ => offsetBand ψ k R δ a (θ, η * Real.cos θ)) = ψ '' roundCircle
      (k + η * δ - Real.sqrt (R ^ 2 + 2 * a * (η * δ) + (η * δ) ^ 2))
      (k + η * δ + Real.sqrt (R ^ 2 + 2 * a * (η * δ) + (η * δ) ^ 2)) := by
  have h := range_roundPoint_cos (k := k - a) (sqrt_sq_sub_sq_pos ha) hδ (η := a + η * δ)
  rw [Real.sq_sqrt (by nlinarith [abs_nonneg a, sq_abs a]),
    show R ^ 2 - a ^ 2 + (a + η * δ) ^ 2 = R ^ 2 + 2 * a * (η * δ) + (η * δ) ^ 2 by ring,
    show k - a + (a + η * δ) = k + η * δ by ring] at h
  rw [← h, ← range_comp]
  congr 1
  funext θ
  have hc : |η * Real.cos θ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg η) (Real.abs_cos_le_one θ)).trans hη
  simp only [offsetBand, comp_apply, heightClamp_of_abs_le hc]
  congr 3
  field_simp
  ring

end FloerAnalysis.HS
