/-
Circles run round the boundaries of squares.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopySets
import Mathlib.Analysis.Complex.Circle

/-!
# Square circles

The radial map carries the circle onto the boundary of the square of radius `r` for the norm
`max |re| |im|`.  Holes, bands and meridians of the copies are such squares.

## Main definitions

* `DiscEmbedding.squareCircle`: the circle as the boundary of a square.
-/

open Complex

namespace DiscEmbedding

theorem squareNorm_smul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : squareNorm (r • z) = r * squareNorm z := by
  simp [squareNorm, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg, hr]

theorem squareNorm_pos {z : ℂ} (hz : z ≠ 0) : 0 < squareNorm z := by
  by_contra h
  simp only [squareNorm, not_lt, max_le_iff, abs_nonpos_iff] at h
  exact hz (Complex.ext h.1 h.2)

/-- **The boundary of the square of radius `r`**, read radially from the unit circle. -/
noncomputable def squareCircle (r : ℝ) : C(Circle, ℂ) where
  toFun z := (r / squareNorm z) • (z : ℂ)
  continuous_toFun := by
    refine (continuous_const.div ?_ fun z => (squareNorm_pos z.coe_ne_zero).ne').smul
      continuous_subtype_val
    exact (continuous_abs.comp (Complex.continuous_re.comp continuous_subtype_val)).max
      (continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val))

theorem squareNorm_squareCircle {r : ℝ} (hr : 0 ≤ r) (z : Circle) :
    squareNorm (squareCircle r z) = r := by
  have h := squareNorm_pos z.coe_ne_zero
  change squareNorm ((r / squareNorm z) • (z : ℂ)) = r
  rw [squareNorm_smul (div_nonneg hr h.le), div_mul_cancel₀ _ h.ne']

end DiscEmbedding
