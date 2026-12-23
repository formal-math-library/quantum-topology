/-
The exchanges of the Ising and Fibonacci theories are unitary.
-/
import Canon.Lemmas.Anyon.Fibonacci
import Canon.Lemmas.Anyon.Ising.Hexagon

/-!
# Unitary exchanges

In a theory without multiplicities the exchange of `a` and `b` on the fusion space of `a b → c`
is a scalar. It is a unitary map onto the fusion space of `b a → c` when `b` and `a` fuse to
`c` as well and the scalar has absolute value `1`. This is checked for the R-symbols of the
Ising anyons with phases `θ`, `α`, `κ` and of the Fibonacci anyons.
-/

namespace Anyon

open Complex

namespace Ising

/-- The Ising R-symbols with phases `θ`, `α`, `κ` are unitary. -/
theorem kitaevR_unitary {θ α κ : ℂ} (hθ : ‖θ‖ = 1) (hα : ‖α‖ = 1) (hκ : ‖κ‖ = 1)
    (a b c : Ising) (h : fusion a b c) : fusion b a c ∧ ‖kitaevR θ α κ a b c‖ = 1 := by
  cases a <;> cases b <;> cases c <;> simp [fusion] at h ⊢ <;> simp [kitaevR, hθ, hα, hκ]

/-- A complex number `θ` with `θ² = κ (1 + iα)/√2` for signs `α`, `κ` is a phase. -/
theorem norm_eq_one_of_sq_eq_mul {θ α κ : ℂ} (hα : α ^ 2 = 1) (hκ : κ ^ 2 = 1)
    (hθ : θ ^ 2 = κ * (1 + I * α) / ((√2 : ℝ) : ℂ)) : ‖θ‖ = 1 := by
  have hκn : ‖κ‖ = 1 := by
    have h : ‖κ‖ ^ 2 = 1 := by rw [← norm_pow, hκ, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hn : ‖1 + I * α‖ = √2 := by
    have hα' : α = 1 ∨ α = -1 := by
      have h : (α - 1) * (α + 1) = 0 := by linear_combination hα
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    have h2 : ‖1 + I * α‖ ^ 2 = 2 := by
      rcases hα' with rfl | rfl
      · rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      · rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
    rw [← Real.sqrt_sq (norm_nonneg (1 + I * α)), h2]
  have h : ‖θ‖ ^ 2 = 1 := by
    rw [← norm_pow, hθ, norm_div, norm_mul, hκn, hn, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_mul,
      div_self (Real.sqrt_ne_zero'.2 (by norm_num))]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

end Ising

/-- The R-symbols of the Fibonacci anyons are unitary. -/
theorem fibR_unitary (a b c : Bool) (h : fibN a b c) : fibN b a c ∧ ‖fibR a b c‖ = 1 := by
  have e1 : ‖cexp (-(4 * (Real.pi : ℂ) * I / 5))‖ = 1 := by
    rw [show -(4 * (Real.pi : ℂ) * I / 5) = ((-(4 * Real.pi / 5) : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have e2 : ‖cexp (3 * (Real.pi : ℂ) * I / 5)‖ = 1 := by
    rw [show 3 * (Real.pi : ℂ) * I / 5 = ((3 * Real.pi / 5 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  cases a <;> cases b <;> cases c <;> simp [fibN] at h ⊢ <;> simp [fibR, fibN, e1, e2]

end Anyon
