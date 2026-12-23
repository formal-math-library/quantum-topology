/-
Scalars of the relation between the renormalised invariant at `r = 2` and the Conway function.
-/
import Canon.CGP.ModifiedDim
import Canon.Lemmas.CGP.QPowTwo
import Canon.Lemmas.CGP.Sweep.Linking

/-!
# Scalars at `r = 2`

The modified dimension, the variables of the potential function and the framing scalar of a
closed sweep, in the form in which the relation between the renormalised invariant at `r = 2`
and the Conway potential function states them.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CGP

/-- The modified dimension at `r = 2` in terms of the variable `t = i ^ (1 - α)`:
`d(α) = -2 i / (t - t⁻¹)`. -/
theorem modifiedDim_two_eq_div_qPow (α : ℂ) :
    modifiedDim 2 α = -2 * Complex.I / (qPow 2 (1 - α) - (qPow 2 (1 - α))⁻¹) := by
  have h1 : qBrace 2 ((1 : ℕ) : ℂ) = 2 * Complex.I := by
    rw [Nat.cast_one, qBrace, qPow_neg_eq_inv, qPow_two_one_eq_I, Complex.inv_I]
    ring
  have h2 : qBrace 2 (α + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) =
      qPow 2 (1 - α) - (qPow 2 (1 - α))⁻¹ := by
    have e1 : α + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) = -(1 - α) + 2 := by
      push_cast
      ring
    have e2 : -(-(1 - α) + 2) = 1 - α + -2 := by ring
    rw [qBrace, e1, e2, QPow.add, QPow.add, QPow.neg 2 2, qPow_two_two_eq_neg_one,
      QPow.neg 2 (1 - α)]
    ring
  rw [modifiedDim]
  simp only [Nat.add_one_sub_one, Finset.Icc_self, Finset.prod_singleton, pow_one]
  rw [h1, h2]
  ring

/-- A complex number that is not an odd integer is not an integer or is an even integer. -/
theorem not_int_or_even_of_ne_odd {β : ℂ} (h : ∀ n : ℤ, β ≠ 2 * n + 1) :
    (∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * (2 : ℕ) := by
  by_cases hβ : ∃ n : ℤ, β = n
  · obtain ⟨n, rfl⟩ := hβ
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine Or.inr ⟨m, ?_⟩
      push_cast
      ring
    · exact absurd (by push_cast; ring) (h m)
  · exact Or.inl fun n hn => hβ ⟨n, hn⟩

end CGP

namespace RibbonDiagramB

section Variable

variable {C : Type u} (A : C → ℂ)

/-- The variable `i ^ (1 - A V)` of a colour is not `1` or `-1` when `A V` is not an odd
integer. -/
theorem potentialVariable_sub_inv_ne_zero (V : C) (h : ∀ n : ℤ, A V ≠ 2 * n + 1) :
    (potentialVariable A V : ℂ) - ((potentialVariable A V)⁻¹ : ℂˣ) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  intro h0
  have h1 : CGP.qPow 2 (1 - A V + (1 - A V)) = 1 := by
    have hq := CGP.QPow.ne_zero 2 (1 - A V)
    have h2 : CGP.qPow 2 (1 - A V) - (CGP.qPow 2 (1 - A V))⁻¹ = 0 := by
      rwa [Units.val_inv_eq_inv_val] at h0
    rw [CGP.QPow.add]
    field_simp at h2
    linear_combination h2
  rw [CGP.qPow_eq_exp, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  refine h (-n) ?_
  have h3 : (Real.pi : ℂ) * Complex.I * (1 - A V + (1 - A V)) =
      Real.pi * Complex.I * (4 * n) := by
    rw [div_eq_iff (by norm_num)] at hn
    rw [hn]
    push_cast
    ring
  have h4 := mul_left_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) h3
  push_cast
  linear_combination (-1 / 2 : ℂ) * h4

/-- The variable of a colour as an exponential. -/
theorem potentialVariable_eq_exp (V : C) :
    potentialVariable A V =
      Units.mk0 (Complex.exp (Real.pi * Complex.I * (1 - A V) / 2)) (Complex.exp_ne_zero _) := by
  refine Units.ext ?_
  change CGP.qPow 2 (1 - A V) = Complex.exp (Real.pi * Complex.I * (1 - A V) / 2)
  rw [CGP.qPow_eq_exp, Nat.cast_ofNat]

/-- The framing scalar of a sweep followed by another one. -/
theorem Sweep.framing_append {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r'') : (S.append S').framing A = S.framing A * S'.framing A := by
  induction S with
  | nil r => exact (one_mul _).symm
  | cons s S ih =>
    change s.framing A * (S.append S').framing A = s.framing A * S.framing A * S'.framing A
    rw [ih, mul_assoc]

end Variable

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The framing scalar of a closed sweep as the exponential of the linking matrix of the link
diagram that it draws, for a function `α` on the components with `A (c a) = α a`. -/
theorem Sweep.framing_eq_exp_linking (S : Sweep C [] []) {D : Diagram.PD}
    {o : D.Orientation} {c : D.Component → C} (h : S.diagram.linkCode = some ⟨D, o, c⟩)
    (A : C → ℂ) (α : D.Component → ℂ) (hA : ∀ a, A (c a) = α a) :
    S.framing A = Complex.exp (Real.pi * Complex.I / 2 *
      ∑ a : D.Component, ∑ a' : D.Component,
        (α a * α a' - 1) / 2 * (D.linkingMatrix o a a' : ℂ)) := by
  rw [S.framing_eq_qPow_linking h A, CGP.qPow_eq_exp, Nat.cast_ofNat]
  simp only [hA]
  congr 1
  ring

end RibbonDiagramB
