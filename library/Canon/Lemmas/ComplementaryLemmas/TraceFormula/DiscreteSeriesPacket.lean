import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The discrete series of `SL(2, ℝ)` on the compact tori

The packet of the representation of `SL(2, ℝ)` of dimension `k - 1` consists of the discrete series
`D_k⁺` and `D_k⁻`.  On the regular elements of the compact maximal tori, the conjugates of `SO(2)`,
their characters add up to minus the character of that representation.

## Main statements

* `ComplementaryLemmas.DiscreteSeries.sum_character`: the sum of the two characters.
* `ComplementaryLemmas.DiscreteSeries.isEllipticIn_torus`: the tori are compact.
* `ComplementaryLemmas.DiscreteSeries.mem_closure`: the regular elements are dense in them.
-/

open Filter MatrixGroups Topology

noncomputable section

namespace ComplementaryLemmas.DiscreteSeries

/-- The trace of a matrix of `SL(2, ℝ)`. -/
def tr (γ : SL(2, ℝ)) : ℝ := γ 0 0 + γ 1 1

/-- The angle `θ` of an elliptic element of `SL(2, ℝ)`, which is conjugate to the rotation by
`θ`. -/
def angle (γ : SL(2, ℝ)) : ℝ := SignType.sign (γ 1 0) * Real.arccos (tr γ / 2)

/-- The characters of the discrete series `D_k⁺` (`true`) and `D_k⁻` (`false`) at the regular
elliptic elements. -/
def character (k : ℕ) (b : Bool) (γ : SL(2, ℝ)) : ℂ :=
  (if b then -Complex.exp (Complex.I * ((k - 1) * angle γ))
    else Complex.exp (-(Complex.I * ((k - 1) * angle γ)))) /
      (Complex.exp (Complex.I * angle γ) - Complex.exp (-(Complex.I * angle γ)))

/-- An element with lower left entry `0` is not elliptic. -/
theorem apply_ne_zero {γ : SL(2, ℝ)} (h : tr γ ^ 2 < 4) : γ 1 0 ≠ 0 := fun h0 => by
  have hd := γ.det_coe
  rw [Matrix.det_fin_two, h0, mul_zero, sub_zero] at hd
  rw [tr] at h
  nlinarith [sq_nonneg (γ 0 0 - γ 1 1)]

/-- **The characters of the packet** add up to minus the character of the representation of
dimension `k - 1`, a Chebyshev polynomial in the trace. -/
theorem sum_character (k : ℕ) {γ : SL(2, ℝ)} (h : tr γ ^ 2 < 4) :
    ∑ b, character k b γ = -(Polynomial.Chebyshev.S ℂ (k - 2)).eval (tr γ : ℂ) := by
  have h1 : |tr γ| < 2 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
  rw [abs_lt] at h1
  have hcos : Real.cos (angle γ) = tr γ / 2 := by
    rcases lt_or_gt_of_ne (apply_ne_zero h) with h0 | h0
    · rw [angle, sign_neg h0]
      simp [Real.cos_arccos (by linarith : -1 ≤ tr γ / 2) (by linarith)]
    · rw [angle, sign_pos h0]
      simp [Real.cos_arccos (by linarith : -1 ≤ tr γ / 2) (by linarith)]
  have hsin : Complex.sin (angle γ) ≠ 0 := fun h0 => by
    have h2 := Real.cos_sq_add_sin_sq (angle γ)
    rw [show Real.sin (angle γ) = 0 by exact_mod_cast h0, hcos] at h2
    nlinarith
  have htr : (tr γ : ℂ) = 2 * Complex.cos (angle γ) := by
    rw [← Complex.ofReal_cos, hcos]
    push_cast
    ring
  have hS := Polynomial.Chebyshev.S_two_mul_complex_cos (angle γ) (k - 2)
  have he (x : ℂ) : Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x)) =
      2 * Complex.sin x * Complex.I := by
    rw [Complex.two_sin, mul_assoc, Complex.I_mul_I, neg_mul, mul_comm Complex.I x]
    ring
  have h2 : ((k : ℤ) - 2 : ℤ) + 1 = (k - 1 : ℂ) := by
    push_cast
    ring
  rw [h2] at hS
  simp only [character, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← add_div]
  rw [neg_add_eq_sub, ← neg_sub, he, he, htr, ← hS]
  field_simp

/-- Rotations, as a homomorphism from the unit circle. -/
def rotation : Circle →* SL(2, ℝ) where
  toFun z := ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    rw [Matrix.det_fin_two_of]
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := Subtype.ext <| by
    change _ = !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re] *
      !![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Rotations depend continuously on the point of the circle. -/
theorem continuous_rotation : Continuous rotation := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The conjugate by `g` of the torus `SO(2)`. -/
def torus (g : SL(2, ℝ)) : Subgroup SL(2, ℝ) :=
  ((MulAut.conj g).toMonoidHom.comp rotation).range

/-- The tori are compact. -/
theorem isEllipticIn_torus (g : SL(2, ℝ)) : (torus g).IsEllipticIn ⊤ ⊥ := by
  refine ⟨le_top, bot_le, ?_⟩
  have h : IsCompact (torus g : Set SL(2, ℝ)) := by
    rw [torus, MonoidHom.coe_range]
    refine isCompact_range ?_
    change Continuous fun z => g * rotation z * g⁻¹
    exact (continuous_const.mul continuous_rotation).mul continuous_const
  have := isCompact_iff_compactSpace.1 h
  exact Quotient.compactSpace

/-- The trace of an element of a torus. -/
theorem tr_conj (g : SL(2, ℝ)) (z : Circle) : tr (g * rotation z * g⁻¹) = 2 * (z : ℂ).re := by
  have h (γ : SL(2, ℝ)) : tr γ = (γ : Matrix (Fin 2) (Fin 2) ℝ).trace :=
    (Matrix.trace_fin_two _).symm
  rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, ← h, tr, two_mul]
  rfl

/-- The regular elements are dense in the tori. -/
theorem mem_closure {g γ : SL(2, ℝ)} (hγ : γ ∈ torus g) :
    γ ∈ closure ((torus g : Set SL(2, ℝ)) ∩ {γ | tr γ ^ 2 < 4}) := by
  obtain ⟨z, rfl⟩ := hγ
  have hc : Continuous fun θ : ℝ => g * rotation (Circle.exp θ) * g⁻¹ := by
    have := continuous_rotation
    fun_prop
  have hd : Dense {θ : ℝ | Real.sin θ = 0}ᶜ := by
    refine ((Set.countable_range fun n : ℤ => n * Real.pi).mono fun θ hθ => ?_).dense_compl ℝ
    exact Real.sin_eq_zero_iff.1 hθ
  have hz := image_closure_subset_closure_image hc ⟨(z : ℂ).arg, hd _, rfl⟩
  simp only [Circle.exp_arg] at hz
  refine closure_mono ?_ hz
  rintro _ ⟨θ, hθ, rfl⟩
  refine ⟨⟨Circle.exp θ, rfl⟩, ?_⟩
  have h1 : (Circle.exp θ : ℂ).re = Real.cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [Set.mem_ofPred_eq, tr_conj, h1]
  have h2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hθ
  nlinarith [Real.cos_sq_add_sin_sq θ]

end ComplementaryLemmas.DiscreteSeries
