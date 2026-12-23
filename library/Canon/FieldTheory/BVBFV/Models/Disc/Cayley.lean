/-
The complex coordinate of the disc and the gap of two points in the charts.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Model
import Canon.Lemmas.FieldTheory.BVBFV.Disc.PlaneKernel

/-!
# The coordinate and the gap in a chart

In a chart with complex coordinate `a` the point of the disc is `± (1 - conj a) / (1 + conj a)`, and
the gap of two points `a`, `b` is a positive multiple of
`± (conj a - conj b) (conj a + b) / (1 + conj a) ^ 2`.

## Main results

* `BVBFV.ClosedDisc.gap_cayley`: the gap.
* `BVBFV.ClosedDisc.hasFDerivAt_cayley`: the differential of the coordinate.
-/

open Complex
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BVBFV.ClosedDisc

theorem contDiffAt_cayley (s : ℂ) {a : ℂ} (ha : 1 + conj a ≠ 0) :
    ContDiffAt ℝ ∞ (cayley s) a := by
  have h : ContDiff ℝ ∞ fun a : ℂ => conj a := conjCLE.contDiff
  rw [show cayley s = fun a => s * ((1 - conj a) * (1 + conj a)⁻¹) from
    funext fun a => by rw [cayley, div_eq_mul_inv]]
  exact contDiffAt_const.mul ((contDiff_const.sub h).contDiffAt.mul
    ((contDiff_const.add h).contDiffAt.inv ha))

/-- The coordinate of the disc is antiholomorphic in that of a chart. -/
theorem hasFDerivAt_cayley (s : ℂ) {a : ℂ} (ha : 1 + conj a ≠ 0) :
    HasFDerivAt (cayley s) ((-2 * s / (1 + conj a) ^ 2) • (conjCLE : ℂ →L[ℝ] ℂ)) a := by
  have h : HasDerivAt (fun w : ℂ => s * ((1 - w) / (1 + w))) (-2 * s / (1 + conj a) ^ 2)
      (conj a) := by
    refine ((((hasDerivAt_id _).const_sub 1).div ((hasDerivAt_id _).const_add 1) ha).const_mul
      s).congr_deriv ?_
    field_simp
    ring
  refine ((h.hasFDerivAt.restrictScalars ℝ).comp a conjCLE.hasFDerivAt).congr_fderiv ?_
  ext v
  exact mul_comm _ _

/-- The gap of two points of the disc in terms of their coordinates in a chart. -/
theorem gap_cayley {s a b : ℂ} (hs : s * s = 1) (hs' : conj s = s) (h1 : 1 + conj a ≠ 0)
    (h2 : 1 + conj b ≠ 0) :
    gap (cayley s a, cayley s b) = ((4 / normSq (1 + b) : ℝ) : ℂ) *
      (s * (conj a - conj b) * (conj a + b) / (1 + conj a) ^ 2) := by
  have h3 : 1 + b ≠ 0 := fun h => h2 (by simpa using congrArg conj h)
  have h4 : ((normSq (1 + b) : ℝ) : ℂ) = (1 + b) * (1 + conj b) := by
    rw [normSq_eq_conj_mul_self, map_add, map_one]
    ring
  have h5 : conj (cayley s b) = s * ((1 - b) / (1 + b)) := by
    simp [cayley, hs']
  show (cayley s b - cayley s a) * (1 - cayley s a * conj (cayley s b)) = _
  rw [h5, ofReal_div, h4, cayley, cayley]
  push_cast
  field_simp
  linear_combination (-(s * (conj a - conj b) * 2 * (1 - conj a) * (1 - b))) * hs

end BVBFV.ClosedDisc
