import Canon.RepresentationTheory.CompactLie.Orthogonal
import Mathlib.Analysis.Complex.Circle

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace HT.Witnesses.RepresentationTheory.CompactLie.Orthogonal

/-- Instance: the circle group `SO(2) ≅ U(1)`, a compact Lie group, rotating the Euclidean plane
`ℂ ≅ ℝ²` by multiplication, `z • w = z w`; a faithful two-dimensional orthogonal representation.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
def circleRotation : OrthogonalRepresentation Circle ℂ where
  toRepresentation := Representation.ofDistribMulAction ℝ Circle ℂ
  inner_map g v w := by
    simp only [Representation.ofDistribMulAction_apply_apply, Circle.smul_def, smul_eq_mul,
      Complex.inner, map_mul]
    have h : (g : ℂ) * conj (g : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    calc ((g : ℂ) * w * (conj (g : ℂ) * conj v)).re
        = ((g : ℂ) * conj (g : ℂ) * (w * conj v)).re := by ring_nf
      _ = (w * conj v).re := by rw [h, one_mul]
  continuous_apply v := by
    simp only [Representation.ofDistribMulAction_apply_apply, Circle.smul_def, smul_eq_mul]
    exact continuous_subtype_val.mul continuous_const

/-- The rotation representation acts by complex multiplication. -/
theorem circleRotation_apply (g : Circle) (w : ℂ) :
    circleRotation.toRepresentation g w = (g : ℂ) * w := rfl

/-- The rotation representation is non-trivial: the quarter turn `exp(iπ/2)` sends `1` to `i`. -/
theorem circleRotation_quarter_turn :
    circleRotation.toRepresentation (Circle.exp (Real.pi / 2)) 1 = Complex.I := by
  rw [circleRotation_apply, mul_one, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

end HT.Witnesses.RepresentationTheory.CompactLie.Orthogonal
