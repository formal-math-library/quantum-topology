import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The scaling action on complex polynomials

The group `ℂˣ` acts on `ℂ[X]` by `g • P = P(gX)`. Its invariants are the constants. The complex line
of `X` is stable, while a real line is stable only if it consists of constants.
-/

open Polynomial

namespace ComplementaryLemmas

/-- The group `ℂˣ` under a new name, for its action on `ℂ[X]` by `g • P = P(gX)`. -/
def Scaling : Type := ℂˣ

namespace Scaling

instance : Group Scaling := inferInstanceAs (Group ℂˣ)

/-- The complex number underlying an element of the scaling group. -/
def val : Scaling →* ℂ := Units.coeHom ℂ

theorem exists_val_eq {z : ℂ} (hz : z ≠ 0) : ∃ g : Scaling, val g = z := ⟨Units.mk0 z hz, rfl⟩

/-- `g ∈ ℂˣ` acts on `ℂ[X]` by `P ↦ P(gX)`. -/
noncomputable instance : MulSemiringAction Scaling ℂ[X] where
  smul g P := P.comp (C (val g) * X)
  one_smul P := by
    change P.comp (C (val 1) * X) = P
    rw [map_one, C_1, one_mul, comp_X]
  mul_smul g h P := by
    change P.comp (C (val (g * h)) * X) = (P.comp (C (val h) * X)).comp (C (val g) * X)
    rw [comp_assoc, mul_comp, C_comp, X_comp, map_mul, C_mul, ← mul_assoc, mul_comm (C (val h))]
  smul_zero _ := zero_comp
  smul_add _ _ _ := add_comp
  smul_one _ := one_comp
  smul_mul _ _ _ := mul_comp _ _ _

/-- Scaling multiplies the `n`-th coefficient by the `n`-th power. -/
theorem coeff_scale (g : Scaling) (P : ℂ[X]) (n : ℕ) :
    (g • P).coeff n = P.coeff n * val g ^ n := comp_C_mul_X_coeff

/-- The value of `P(gX)` at `z` is `P(gz)`. -/
theorem eval_scale (g : Scaling) (P : ℂ[X]) (z : ℂ) : (g • P).eval z = P.eval (val g * z) := by
  change (P.comp (C (val g) * X)).eval z = _
  rw [eval_comp, eval_mul, eval_C, eval_X]

instance : SMulCommClass Scaling ℝ ℂ[X] where
  smul_comm g r P := by
    ext n
    rw [coeff_scale, coeff_smul, coeff_smul, coeff_scale, smul_mul_assoc]

/-- A polynomial that spans a stable line over `ℝ` is constant. -/
theorem eq_C_of_smul_mem_line {P : ℂ[X]} (h : ∀ g : Scaling, ∃ c : ℝ, g • P = c • P) :
    P = C (P.coeff 0) := by
  ext n
  rw [coeff_C]
  split_ifs with hn
  · rw [hn]
  by_contra hP
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  obtain ⟨g, hg⟩ := exists_val_eq (Complex.exp_ne_zero (Real.pi / 2 * Complex.I / n))
  obtain ⟨c, hc⟩ := h g
  have h1 := congrArg (coeff · n) hc
  simp only [coeff_scale, hg, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn',
    Complex.exp_pi_div_two_mul_I, coeff_smul, Complex.real_smul] at h1
  rw [mul_comm, mul_left_inj' hP] at h1
  simpa using congrArg Complex.im h1

/-- Two polynomials that change alike under scaling are proportional: an invariant rational function
is constant. -/
theorem exists_eq_C_mul {P Q : ℂ[X]} (hP : P ≠ 0) (h : ∀ g : Scaling, g • P * Q = P * g • Q) :
    ∃ c : ℂ, Q = C c * P := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (P * X).roots.toFinset
  rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hP X_ne_zero), IsRoot, eval_mul, eval_X,
    mul_eq_zero, not_or] at hz
  refine ⟨Q.eval z / P.eval z, eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y hy => ?_)⟩
  obtain ⟨g, hg⟩ := exists_val_eq (div_ne_zero hy hz.2)
  have h1 := congrArg (eval z) (h g)
  rw [eval_mul, eval_mul, eval_scale, eval_scale, hg, div_mul_cancel₀ _ hz.2] at h1
  rw [Set.mem_ofPred_eq, eval_mul, eval_C, div_mul_eq_mul_div, eq_div_iff hz.1, mul_comm, ← h1,
    mul_comm]

end Scaling

end ComplementaryLemmas
