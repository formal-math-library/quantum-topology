/-
The knot operators on the field of rational functions and on symmetric polynomials.
-/
import Canon.DAHA.GenusTwo.Operators
import Canon.Lemmas.DAHA.GenusTwo.QSerre
import Canon.Lemmas.GenusTwoDAHA.KnotOperator
import Canon.Lemmas.GenusTwoDAHA.PieriBasis

/-!
# Knot operators on rational functions

The operators of `Canon.DAHA.GenusTwo.Operators` are four-term operators of the abstract kind, so
they are diagonal on the eigenfamily; the symmetric polynomials are the algebra of the three
`X k + (X k)⁻¹`, which that family spans. Hence the six operators preserve them.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

/-- An algebra homomorphism out of the rational functions is determined by the variables. -/
theorem ratFun_algEquiv_ext {f g : RatFun K ≃ₐ[K] RatFun K} (h : ∀ i, f (X i) = g (X i)) :
    f = g := by
  have key : (f.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K))) =
      g.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K)) :=
    MvPolynomial.algHom_ext fun i => by simpa [X] using h i
  refine AlgEquiv.ext fun v => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 3) K) v
  have ha := DFunLike.congr_fun key a
  have hb := DFunLike.congr_fun key b
  simp at ha hb
  rw [map_div₀, map_div₀, ha, hb]

/-- Shifts compose by adding their exponents. -/
theorem qShift_trans (s : Kˣ) (e f : Fin 3 → ℤ) :
    (qShift s f).trans (qShift s e) = qShift s (e + f) := by
  refine ratFun_algEquiv_ext fun i => ?_
  simp [AlgEquiv.trans_apply, qShift_X, zpow_add₀ s.ne_zero]
  ring

/-- The inverse of a shift negates its exponents. -/
theorem qShift_symm (s : Kˣ) (e : Fin 3 → ℤ) : (qShift s e).symm = qShift s (-e) := by
  refine ratFun_algEquiv_ext fun i => ?_
  rw [AlgEquiv.symm_apply_eq, qShift_X, map_mul, AlgEquiv.commutes, qShift_X, ← mul_assoc,
    ← map_mul, ← zpow_add₀ s.ne_zero]
  simp

/-- No variable squares to one. -/
theorem X_sq_ne_one (k : Fin 3) : (X k : RatFun K) ^ 2 ≠ 1 := by
  intro h
  rw [X, ← map_pow, ← (algebraMap (MvPolynomial (Fin 3) K) (RatFun K)).map_one] at h
  have := congrArg (MvPolynomial.coeff 0) (IsFractionRing.injective _ (RatFun K) h)
  simp [sq, MvPolynomial.coeff_X_mul'] at this

/-- The sum `X k + (X k)⁻¹` of a variable and its inverse. -/
def symVar (k : Fin 3) : RatFun K := X k + (X k)⁻¹

/-- The operator of an `A` loop is the abstract four-term operator. -/
theorem knotOperator_A_eq (u w : Kˣ) (k : Fin 3) :
    knotOperator u w (.A k) =
      fourTermOperator (algebraMap K (RatFun K) ((w : K) ^ 2)) (X k) (X (k + 1)) (X (k + 2))
        (qShift (u ^ 2) (Pi.single (k + 1) 1)) (qShift (u ^ 2) (Pi.single (k + 2) 1)) := by
  set U := algebraMap K (RatFun K) ((w : K) ^ 2)
  have hc : ∀ a b : ℤ, a = 1 ∨ a = -1 → b = 1 ∨ b = -1 → shiftCoefficient w k a b =
      knotCoeff U (X k) (X (k + 1) ^ a) (X (k + 2) ^ b) := by
    intro a b ha hb
    have e₁ : (X (k + 1) : RatFun K)⁻¹ - X (k + 1) = -(X (k + 1) - (X (k + 1))⁻¹) := by ring
    have e₂ : (X (k + 2) : RatFun K)⁻¹ - X (k + 2) = -(X (k + 2) - (X (k + 2))⁻¹) := by ring
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [shiftCoefficient, knotCoeff, U, zpow_one, zpow_neg_one, inv_inv, e₁, e₂] <;>
      simp only [Int.cast_one, Int.cast_neg, mul_neg, neg_mul, div_neg, neg_div,
        one_mul, mul_one, neg_neg] <;>
      ring
  refine LinearMap.ext fun f => ?_
  simp only [knotOperator, fourTermOperator_apply, LinearMap.coe_sum, Finset.sum_apply,
    Module.End.mul_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', AlgEquiv.toLinearMap_apply,
    ← AlgEquiv.trans_apply, qShift_symm, qShift_trans]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    hc 1 1 (.inl rfl) (.inl rfl), hc 1 (-1) (.inl rfl) (.inr rfl),
    hc (-1) 1 (.inr rfl) (.inl rfl), hc (-1) (-1) (.inr rfl) (.inr rfl)]
  simp only [zpow_one, zpow_neg_one, Pi.single_neg]
  abel

/-- The operator of an `A` loop satisfies the abstract hypotheses. -/
theorem isKnotOperator_A (u w : Kˣ) (k : Fin 3) :
    IsKnotOperator ((u : K) ^ 2) ((w : K) ^ 2) (symVar k) (symVar (k + 1)) (symVar (k + 2))
      (knotOperator u w (.A k)) := by
  rw [knotOperator_A_eq]
  have h₁₂ : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have h₀₁ : k ≠ k + 1 := by fin_cases k <;> decide
  have h₀₂ : k ≠ k + 2 := by fin_cases k <;> decide
  refine isKnotOperator_fourTermOperator (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ w.ne_zero)
    (X_ne_zero _) (X_ne_zero _) (X_ne_zero _) (X_sq_ne_one _) (X_sq_ne_one _) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [qShift_X, h₁₂, h₁₂.symm, h₀₁, h₀₂]

end GenusTwoDAHA
