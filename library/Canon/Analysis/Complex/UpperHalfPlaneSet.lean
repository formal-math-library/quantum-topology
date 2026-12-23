/-
The upper half-plane: an open subset of `ℂ` with its complex structure, together with the action
of `SL(2, ℤ)` on it by fractional linear transformations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The upper half-plane with the action of `SL(2, ℤ)`

## Main definitions

* `Complex.upperHalfPlane`: the upper half-plane, the open subset of `ℂ` of the complex numbers
  of strictly positive imaginary part, together with the action of `SL(2, ℤ)` on it by the
  fractional linear transformations `z ↦ (a z + b) / (c z + d)`, each of which is an analytic
  map. An open subset of `ℂ` is a complex manifold: its one chart is the inclusion into `ℂ`.
-/

open scoped MatrixGroups Manifold ContDiff

namespace Complex

/-- The open subset of `ℂ` of those complex numbers whose imaginary part is strictly positive. -/
def upperHalfPlaneSet : TopologicalSpace.Opens ℂ where
  carrier := {z | 0 < z.im}
  is_open' := isOpen_lt continuous_const continuous_im

namespace upperHalfPlaneSet

/-- The entries of a matrix of `SL(2, ℤ)` with rows `(a, b)` and `(c, d)` satisfy
`a d - b c = 1`. -/
theorem entries_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

/-- For integers `a, b, c, d` with `a d - b c = 1` and a point `z` of the upper half-plane,
`c z + d ≠ 0`. -/
theorem linearFraction_denom_ne_zero {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : (c : ℂ) * z + d ≠ 0 := by
  have hy : 0 < z.im := hz
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im, add_re,
    mul_re, sub_zero, zero_re] at him hre
  have hc : (c : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with hc | hc
    · exact hc
    · exact absurd hc hy.ne'
  have hd : (d : ℝ) = 0 := by simpa [hc] using hre
  have hc' : c = 0 := by exact_mod_cast hc
  have hd' : d = 0 := by exact_mod_cast hd
  rw [hc', hd'] at h
  simp at h

/-- For integers `a, b, c, d` with `a d - b c = 1` and a point `z` of the upper half-plane, the
quotient `(a z + b) / (c z + d)` lies in the upper half-plane: its imaginary part is
`Im z / |c z + d|²`. -/
theorem linearFraction_mem {a b c d : ℤ} (h : a * d - b * c = 1) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ((a : ℂ) * z + b) / ((c : ℂ) * z + d) ∈ upperHalfPlaneSet := by
  have hq : 0 < normSq ((c : ℂ) * z + d) :=
    normSq_pos.mpr (linearFraction_denom_ne_zero h hz)
  have h' : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h
  have key : (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im = z.im / normSq ((c : ℂ) * z + d) := by
    have e : (a : ℝ) * ((c : ℝ) * z.re + d) - c * ((a : ℝ) * z.re + b) = 1 := by
      rw [← h']
      ring
    rw [div_im]
    simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, add_re, mul_re,
      sub_zero]
    field_simp
    rw [e, mul_one]
  have hy : 0 < z.im := hz
  change 0 < (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im
  rw [key]
  exact div_pos hy hq

/-- Fractional linear transformations compose as their matrices multiply, where the denominator
of the inner one does not vanish. -/
theorem linearFraction_comp (a b c d a' b' c' d' z : ℂ) (h : c' * z + d' ≠ 0) :
    (a * ((a' * z + b') / (c' * z + d')) + b) / (c * ((a' * z + b') / (c' * z + d')) + d) =
      ((a * a' + b * c') * z + (a * b' + b * d')) /
        ((c * a' + d * c') * z + (c * b' + d * d')) := by
  rw [mul_div_assoc', mul_div_assoc', div_add' _ _ _ h, div_add' _ _ _ h,
    div_div_div_cancel_right₀ h]
  congr 1 <;> ring

/-- For integers `a, b, c, d` with `a d - b c = 1`, the map `z ↦ (a z + b) / (c z + d)` of the
upper half-plane to itself is analytic for the complex structure of this open subset of `ℂ`. -/
theorem contMDiff_linearFraction {a b c d : ℤ} (h : a * d - b * c = 1) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : upperHalfPlaneSet =>
      (⟨((a : ℂ) * z + b) / ((c : ℂ) * z + d), linearFraction_mem h z.2⟩ : upperHalfPlaneSet)) := by
  have hg : ContDiffOn ℂ ω (fun w : ℂ => ((a : ℂ) * w + b) / ((c : ℂ) * w + d))
      upperHalfPlaneSet :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun w hw => linearFraction_denom_ne_zero h hw
  have hc := hg.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun z => z.2
  exact fun z => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ z).mp (hc z)

end upperHalfPlaneSet

/-- The upper half-plane `H` with the action of the group `SL₂(ℤ)`. Here `H` is the set of the
complex numbers `z` with `Im z > 0`, taken as an open subset of `ℂ`, so that it carries the
complex structure that an open subset of `ℂ` inherits. The group of the integer `2 × 2` matrices
of determinant `1` acts on it by fractional linear transformations: the matrix `γ` with rows
`(a, b)` and `(c, d)` sends the point `z` of `H` to `(a z + b) / (c z + d)`, which is again a
point of `H`, and `z ↦ γ z` is analytic. The definition is the open subset together with the
action and the proof that every matrix acts by an analytic map.

See more: darmon-diamond-taylor-flt p.22
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.6.
See more: Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §3.1; Booher, Viewing modular forms
as automorphic representations
See more: zagier-elliptic-modular-forms-123 p.3 -/
noncomputable def upperHalfPlane :
    (H : TopologicalSpace.Opens ℂ) × {_action : MulAction SL(2, ℤ) H //
      ∀ γ : SL(2, ℤ), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun z : H => γ • z} :=
  ⟨upperHalfPlaneSet,
    { smul := fun γ z =>
        ⟨((γ 0 0 : ℤ) * (z : ℂ) + (γ 0 1 : ℤ)) / ((γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ)),
          upperHalfPlaneSet.linearFraction_mem (upperHalfPlaneSet.entries_det γ) z.2⟩
      one_smul := fun z => Subtype.ext (by
        change (((1 : SL(2, ℤ)) 0 0 : ℤ) * (z : ℂ) + ((1 : SL(2, ℤ)) 0 1 : ℤ)) /
          (((1 : SL(2, ℤ)) 1 0 : ℤ) * (z : ℂ) + ((1 : SL(2, ℤ)) 1 1 : ℤ)) = z
        simp)
      mul_smul := fun γ δ z => Subtype.ext (by
        change (((γ * δ) 0 0 : ℤ) * (z : ℂ) + ((γ * δ) 0 1 : ℤ)) /
            (((γ * δ) 1 0 : ℤ) * (z : ℂ) + ((γ * δ) 1 1 : ℤ)) =
          ((γ 0 0 : ℤ) * (((δ 0 0 : ℤ) * (z : ℂ) + (δ 0 1 : ℤ)) /
                ((δ 1 0 : ℤ) * (z : ℂ) + (δ 1 1 : ℤ))) + (γ 0 1 : ℤ)) /
            ((γ 1 0 : ℤ) * (((δ 0 0 : ℤ) * (z : ℂ) + (δ 0 1 : ℤ)) /
                ((δ 1 0 : ℤ) * (z : ℂ) + (δ 1 1 : ℤ))) + (γ 1 1 : ℤ))
        rw [upperHalfPlaneSet.linearFraction_comp _ _ _ _ _ _ _ _ _
          (upperHalfPlaneSet.linearFraction_denom_ne_zero (upperHalfPlaneSet.entries_det δ) z.2)]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        push_cast
        rfl) },
    fun γ => upperHalfPlaneSet.contMDiff_linearFraction (upperHalfPlaneSet.entries_det γ)⟩

/-- The action of `SL(2, ℤ)` on the points of the upper half-plane. -/
noncomputable instance upperHalfPlane.instMulAction : MulAction SL(2, ℤ) upperHalfPlane.1 :=
  upperHalfPlane.2.1

end Complex
