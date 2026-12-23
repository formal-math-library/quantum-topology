import Canon.AlgebraicTopology.TQFT.LandauGinzburg

noncomputable section

namespace LandauGinzburgWidening.JacobianIdeal

open MvPolynomial

/-- The saddle `X₀X₁` with variables indexed by `ℕ` and coefficients in `ZMod 2`: an instance
with infinitely many variables over a ring of characteristic two.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
def saddleNat : MvPolynomial ℕ (ZMod 2) := X 0 * X 1

/-- The Jacobian ideal of the saddle lies in the kernel of evaluation at any point whose first
two coordinates vanish.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem jacobianIdeal_saddleNat_le (p : ℕ → ZMod 2) (h0 : p 0 = 0) (h1 : p 1 = 0) :
    jacobianIdeal saddleNat ≤ RingHom.ker (eval p) :=
  Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    simp only [saddleNat, pderiv_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp [h0, h1])

/-- `X₁ = ∂₀(X₀X₁)` lies in the Jacobian ideal of the saddle over `ZMod 2` in `ℕ` variables.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem X_one_mem_jacobianIdeal_saddleNat : X 1 ∈ jacobianIdeal saddleNat :=
  Ideal.subset_span ⟨0, show pderiv 0 saddleNat = X 1 by
    rw [saddleNat, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (show (1 : ℕ) ≠ 0 by decide),
      one_mul, mul_zero, add_zero]⟩

/-- `X₀ = ∂₁(X₀X₁)` lies in the Jacobian ideal of the saddle over `ZMod 2` in `ℕ` variables.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem X_zero_mem_jacobianIdeal_saddleNat : X 0 ∈ jacobianIdeal saddleNat :=
  Ideal.subset_span ⟨1, show pderiv 1 saddleNat = X 0 by
    rw [saddleNat, pderiv_mul, pderiv_X_self, pderiv_X_of_ne (show (0 : ℕ) ≠ 1 by decide),
      zero_mul, zero_add, mul_one]⟩

/-- The Jacobian ring of the saddle over `ZMod 2` in `ℕ` variables is not the zero ring.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem jacobianRing_saddleNat_one_ne_zero : (1 : JacobianRing saddleNat) ≠ 0 := by
  rw [← map_one (Ideal.Quotient.mk (jacobianIdeal saddleNat)), Ne,
    Ideal.Quotient.eq_zero_iff_mem]
  intro h
  simpa using jacobianIdeal_saddleNat_le 0 rfl rfl h

/-- The free variable `X₂` does not lie in the Jacobian ideal of the saddle over `ZMod 2` in `ℕ`
variables: the partial derivatives involve `X₀` and `X₁` alone.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem X_two_not_mem_jacobianIdeal_saddleNat : X 2 ∉ jacobianIdeal saddleNat := fun h => by
  have := jacobianIdeal_saddleNat_le (Pi.single 2 1) (by simp) (by simp) h
  simp at this

/-- In characteristic two the Jacobian ideal of `X₀²` (variables indexed by `ℕ`) is `⊥`: all
partial derivatives of `X₀²` vanish. Over `ℂ` it is `(X₀)` (a remark, not proved here).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem jacobianIdeal_X_zero_sq_zmod_two :
    jacobianIdeal (X 0 ^ 2 : MvPolynomial ℕ (ZMod 2)) = ⊥ := by
  rw [jacobianIdeal, Ideal.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  show pderiv i (X 0 ^ 2 : MvPolynomial ℕ (ZMod 2)) = 0
  rw [pderiv_pow, ← map_natCast (C : ZMod 2 →+* MvPolynomial ℕ (ZMod 2)), ZMod.natCast_self,
    map_zero, zero_mul, zero_mul]

/-- The dropped finiteness: the index type `ℕ` of the variables is not finite.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem not_finite_nat : ¬ Finite ℕ :=
  not_finite_iff_infinite.mpr inferInstance

/-- The dropped coefficient field: `ZMod 2` is not of characteristic zero.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := fun h => by
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
    rw [CharP.cast_eq_zero (ZMod 2) 2, Nat.cast_zero]
  exact absurd (Nat.cast_injective h2) (by decide)

/-- The two facts at one instance: the Jacobian ideal of the saddle over `ZMod 2` in
`ℕ` variables leaves `X₂` out, while the index type is infinite and the coefficient ring is not
of characteristic zero.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem widening :
    X 2 ∉ jacobianIdeal saddleNat ∧ ¬ Finite ℕ ∧ ¬ CharZero (ZMod 2) :=
  ⟨X_two_not_mem_jacobianIdeal_saddleNat, not_finite_nat, not_charZero_zmod_two⟩

/-- The page's case, for comparison: over `ℂ` in two variables, `X₀ = ∂₁(X₀X₁)` lies in the Jacobian
ideal
of the saddle `X₀X₁`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §5, eq. (5.1), p. 37.
Catalogue: qt-def-landau-ginzburg-model. -/
theorem X_zero_mem_jacobianIdeal_saddle_complex :
    X 0 ∈ jacobianIdeal (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) :=
  Ideal.subset_span ⟨1, show pderiv 1 (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) = X 0 by
    rw [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      zero_mul, zero_add, mul_one]⟩

end LandauGinzburgWidening.JacobianIdeal

end
