/-
The component of a section in the first half of a graded operator.
-/
import Canon.Lemmas.Analysis.HeatTrace.RegularEigenbasis
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Components in the first half

For a graded operator the component of an element in the first half has, against an eigenvector
of the square there, the coordinates given by the real product with the eigenvector and with its
multiple by `i`.  A curve whose real coordinates are differentiable thus gives a curve in the
first half solving the heat equation up to the component of the residual.
-/

open scoped InnerProductSpace

noncomputable section

namespace HeatTrace

namespace IsGradedOperator

variable {P M S : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {D : P →ₗ[ℂ] M} {D' : M →ₗ[ℂ] P} {T : Module.End ℝ S} {iP : P →ₗ[ℝ] S} {iM : M →ₗ[ℝ] S}

/-- The component in the first half. -/
def plusPart (h : IsGradedOperator D D' T iP iM) (s : S) : P := (h.exists_eq_add s).choose

variable (h : IsGradedOperator D D' T iP iM)

/-- An element is the sum of its component in the first half and one in the second. -/
theorem exists_eq_plusPart_add (s : S) : ∃ b, s = iP (h.plusPart s) + iM b :=
  (h.exists_eq_add s).choose_spec

/-- The real products with the first half only see the component there. -/
theorem inner_plusPart (a : P) (s : S) : ⟪iP a, s⟫_ℝ = (⟪a, h.plusPart s⟫_ℂ).re := by
  obtain ⟨b, hb⟩ := h.exists_eq_plusPart_add s
  conv_lhs => rw [hb]
  rw [inner_add_right, h.inner_eq_zero, add_zero, h.inner_plus]

/-- The complex coordinate of the component in the first half. -/
theorem inner_plusPart_eq (a : P) (s : S) :
    ⟪a, h.plusPart s⟫_ℂ = (⟪iP a, s⟫_ℝ : ℂ) + Complex.I * ⟪iP (Complex.I • a), s⟫_ℝ := by
  rw [h.inner_plusPart, h.inner_plusPart, inner_smul_left]
  refine Complex.ext ?_ ?_ <;> simp [Complex.mul_re, Complex.mul_im]

/-- Taking the component in the first half does not increase the norm. -/
theorem norm_plusPart_le (s : S) : ‖h.plusPart s‖ ≤ ‖s‖ := by
  obtain ⟨b, hb⟩ := h.exists_eq_plusPart_add s
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← h.norm_plus (h.plusPart s)]
  conv_rhs => rw [hb, norm_add_sq_real, h.inner_eq_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The squared norm of the component is the product of its image with the element. -/
theorem norm_plusPart_sq (s : S) : ‖h.plusPart s‖ ^ 2 = ⟪iP (h.plusPart s), s⟫_ℝ := by
  rw [h.inner_plusPart, ← h.inner_plus, real_inner_self_eq_norm_sq, h.norm_plus]

include h

/-- The operator is symmetric. -/
theorem inner_map (x y : S) : ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  obtain ⟨a, b, rfl⟩ := h.exists_eq_add x
  obtain ⟨c, d, rfl⟩ := h.exists_eq_add y
  have hz : ∀ (p : P) (m : M), ⟪iM m, iP p⟫_ℝ = 0 := fun p m => by
    rw [real_inner_comm]; exact h.inner_eq_zero p m
  simp only [map_add, h.map_plus, h.map_minus, inner_add_left, inner_add_right, h.inner_eq_zero,
    hz, h.inner_plus, h.inner_minus, h.adjoint, h.swap.adjoint, zero_add, add_zero]

/-- The square on the image of an eigenvector. -/
theorem map_map_plus {a : P} {l : ℝ} (ha : D' (D a) = (l : ℂ) • a) :
    T (T (iP a)) = l • iP a := by
  rw [h.map_plus, h.map_minus, ha, Complex.coe_smul, map_smul]

/-- **Curves solving the heat equation up to a residual.**  If the real coordinates of the curve
`u` have derivative those of `w`, the coordinates of its component in the first half along an
eigenvector solve the heat equation with residual the component of `w + T (T u)`. -/
theorem hasDerivAt_coordinate {a : P} {l : ℝ} (ha : D' (D a) = (l : ℂ) • a) {u : ℝ → S} {w : S}
    {t : ℝ} (hu : ∀ s, HasDerivAt (fun r => ⟪s, u r⟫_ℝ) ⟪s, w⟫_ℝ t) :
    HasDerivAt (fun r => ⟪a, h.plusPart (u r)⟫_ℂ)
      (⟪a, h.plusPart (w + T (T (u t)))⟫_ℂ - (l : ℂ) * ⟪a, h.plusPart (u t)⟫_ℂ) t := by
  have hI : D' (D (Complex.I • a)) = (l : ℂ) • (Complex.I • a) := by
    rw [map_smul, map_smul, ha, smul_comm]
  have key : ∀ {b : P}, D' (D b) = (l : ℂ) • b →
      ⟪iP b, T (T (u t))⟫_ℝ = l * ⟪iP b, u t⟫_ℝ := fun {b} hb => by
    rw [← h.inner_map, ← h.inner_map, h.map_map_plus hb, real_inner_smul_left]
  simp only [h.inner_plusPart_eq]
  refine (((hu (iP a)).ofReal_comp).add
    (((hu (iP (Complex.I • a))).ofReal_comp).const_mul Complex.I)).congr_deriv ?_
  rw [inner_add_right, inner_add_right, key ha, key hI]
  push_cast
  ring

end IsGradedOperator

end HeatTrace
