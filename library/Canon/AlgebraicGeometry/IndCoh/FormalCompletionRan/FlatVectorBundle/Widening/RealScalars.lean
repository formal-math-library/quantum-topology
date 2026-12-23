import Canon.AlgebraicGeometry.IndCoh.FormalCompletionRan.FlatVectorBundle
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace FlatVectorBundleRealScalars

/-- A point of the unit circle other than `1` and `-1` has non-zero imaginary part.

See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem circle_im_ne_zero {z : Circle} (h1 : (z : ℂ) ≠ 1) (h2 : (z : ℂ) ≠ -1) :
    (z : ℂ).im ≠ 0 := by
  intro h
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero, mul_self_eq_one_iff] at hn
  rcases hn with hn | hn
  · exact h1 (Complex.ext (by simpa using hn) (by simpa using h))
  · exact h2 (Complex.ext (by simpa using hn) (by simpa using h))

/-- A non-zero real number divided by its absolute value squares to `1`.

See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem div_abs_mul_self {a : ℝ} (ha : a ≠ 0) : a / |a| * (a / |a|) = 1 := by
  rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 ha)]

/-- The flat Möbius bundle on the unit circle, a real line bundle. The circle is covered by two
arcs, the complement of `1` and the complement of `-1`; their overlap has two components, the
upper and the lower half circle, and the transition function between the two arcs is `1` on the
upper half and `-1` on the lower half. The scalars are real, which the print (a complex bundle,
transition functions in `GL_n(ℂ)`) excludes.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
def mobiusCircle : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet i := {z : Circle | (z : ℂ) ≠ if i then -1 else 1}
  isOpen_baseSet _ := isOpen_ne_fun continuous_subtype_val continuous_const
  indexAt z := decide ((z : ℂ) = 1)
  mem_baseSet_at z := by
    by_cases h : (z : ℂ) = 1
    · simp only [Set.mem_ofPred_eq, h, decide_true, if_true]
      norm_num
    · simp [h]
  coordChange i j z :=
    (if i = j then 1 else (z : ℂ).im / |(z : ℂ).im|) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    by_cases hij : i = j
    · simp only [hij, if_true]
      exact continuousOn_const
    · simp only [hij, if_false]
      have hc : Continuous fun z : Circle => (z : ℂ).im :=
        Complex.continuous_im.comp continuous_subtype_val
      refine (hc.continuousOn.div hc.abs.continuousOn fun x hx => ?_).smul continuousOn_const
      refine abs_ne_zero.2 (circle_im_ne_zero ?_ ?_) <;>
          cases i <;> cases j <;> simp_all
  coordChange_comp i j k x hx v := by
    have hx' : i ≠ j → (x : ℂ).im ≠ 0 := fun hij =>
      circle_im_ne_zero (by cases i <;> cases j <;> simp_all)
        (by cases i <;> cases j <;> simp_all)
    cases i <;> cases j <;> cases k <;> simp <;>
      rw [← mul_assoc, div_abs_mul_self (hx' (by decide)), one_mul]

/-- The transition functions of the flat Möbius bundle.

See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem mobiusCircle_coordChange (i j : Bool) (z : Circle) :
    mobiusCircle.coordChange i j z =
      (if i = j then 1 else (z : ℂ).im / |(z : ℂ).im|) • ContinuousLinearMap.id ℝ ℝ :=
  rfl

/-- A point where two different charts of the flat Möbius bundle overlap has non-zero
imaginary part.

See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem mobiusCircle_im_ne_zero {i j : Bool} (hij : i ≠ j) {z : Circle}
    (hz : z ∈ mobiusCircle.baseSet i ∩ mobiusCircle.baseSet j) : (z : ℂ).im ≠ 0 := by
  change (z : ℂ) ≠ (if i then -1 else 1) ∧ (z : ℂ) ≠ (if j then -1 else 1) at hz
  exact circle_im_ne_zero (by cases i <;> cases j <;> simp_all)
    (by cases i <;> cases j <;> simp_all)

/-- The first fact: the module's declaration holds of the real Möbius bundle, which the print
excludes. Its transition functions are locally constant on every overlap.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem mobiusCircle_isFlat : mobiusCircle.IsFlat := by
  intro i j
  by_cases hij : i = j
  · refine IsLocallyConstant.of_constant _ fun x y => ?_
    simp [mobiusCircle_coordChange, hij]
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hc : Continuous fun y : ↥(mobiusCircle.baseSet i ∩ mobiusCircle.baseSet j) =>
        ((y : Circle) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_subtype_val)
    rcases (mobiusCircle_im_ne_zero hij x.2).lt_or_gt with h | h
    · refine ⟨{y | ((y : Circle) : ℂ).im < 0}, isOpen_lt hc continuous_const, h, fun y hy => ?_⟩
      have hy' : ((y : Circle) : ℂ).im < 0 := hy
      simp only [mobiusCircle_coordChange, hij, if_false]
      rw [abs_of_neg hy', abs_of_neg h, div_neg, div_neg, div_self hy'.ne, div_self h.ne]
    · refine ⟨{y | 0 < ((y : Circle) : ℂ).im}, isOpen_lt continuous_const hc, h, fun y hy => ?_⟩
      have hy' : 0 < ((y : Circle) : ℂ).im := hy
      simp only [mobiusCircle_coordChange, hij, if_false]
      rw [abs_of_pos hy', abs_of_pos h, div_self hy'.ne', div_self h.ne']

/-- The witness is not degenerate: the transition function between the two charts is `1` at
`i` and `-1` at `-i`; the statement says only that the two values differ.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem mobiusCircle_coordChange_I_ne_neg_I :
    mobiusCircle.coordChange false true (Circle.exp (Real.pi / 2)) ≠
      mobiusCircle.coordChange false true (Circle.exp (-(Real.pi / 2))) := by
  have him : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  intro e
  have e' := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) e
  simp only [mobiusCircle_coordChange, him, Real.sin_neg, Real.sin_pi_div_two] at e'
  norm_num at e'

/-- The second fact, on the scalars of the instance: the field `ℝ` of the Möbius bundle is not
`ℂ`, the field of the print's `GL_n(ℂ)`; there is no ring isomorphism between them, since `ℂ`
has a square root of `-1` and `ℝ` has none.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem not_nonempty_real_ringEquiv_complex : ¬ Nonempty (ℝ ≃+* ℂ) := by
  rintro ⟨e⟩
  have h : e.symm Complex.I * e.symm Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (e.symm Complex.I)]

/-- The second fact, on the fibre of the instance: the fibre `ℝ` of the Möbius bundle bears no
complex structure, that is, no real-linear map `J` with `J ∘ J = -1`; so the Möbius bundle is
not a complex vector bundle, as the print asks, seen with its real scalars.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem not_exists_complexStructure_real :
    ¬ ∃ J : ℝ →L[ℝ] ℝ, J.comp J = -ContinuousLinearMap.id ℝ ℝ := by
  rintro ⟨J, hJ⟩
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hJ
  have hlin : J (J 1) = J 1 * J 1 := by
    rw [← smul_eq_mul, ← J.map_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, hlin] at h1
  nlinarith [mul_self_nonneg (J 1)]

/-- The printed case given back: the trivial complex line bundle over the real line (scalars
`ℂ`, fibre `ℂ`, base a real manifold) is flat. This instance is degenerate: its one transition
function is the identity.
See more: Frenkel, Langlands correspondence for loop groups, §1.2.2, pdf p. 25.
Catalogue: rt-def-flat-vector-bundle. -/
theorem trivialComplexLine_isFlat :
    (trivialVectorBundleCore (R := ℂ) (B := ℝ) (F := ℂ) Unit).IsFlat :=
  fun _ _ => IsLocallyConstant.const _

end FlatVectorBundleRealScalars
