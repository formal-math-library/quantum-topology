/-
The pairing of polynomials by differentiation, and its semi-invariance for powers of the
determinant.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The Fischer pairing

For a finite index type, `(p, q) ↦ ∑ m, m! pₘ qₘ` pairs polynomials so that multiplication by
a variable is adjoint to differentiation by it.  For matrix variables the substitutions
`x ↦ x N` and `x ↦ x Nᵗ` are adjoint, so pairing with a power of the generic determinant is
semi-invariant with that power of the determinant as weight.

## Main results

* `MvPolynomial.fischerPairing_X_mul`: differentiation is adjoint to multiplication.
* `Matrix.fischerPairing_rightSubst`: substitutions are adjoint to their transposes.
* `Matrix.fischerPairing_rightSubst_genDet_pow`: semi-invariance.
* `Matrix.fischerPairing_genDet_pow_self_ne_zero`: in characteristic zero a power of the
  determinant pairs nontrivially with itself.
* `Matrix.exists_fischerPairing_genDet_mul`: multiplying by the determinant rescales the
  functional of one power to that of the next.
-/

noncomputable section

open scoped Matrix
open Nat (factorial)

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {R : Type*} [CommRing R]

/-- The product of the factorials of the exponents of a monomial. -/
def multiFactorial (m : σ →₀ ℕ) : ℕ := ∏ i, factorial (m i)

/-- The pairing `∑ m, m! pₘ qₘ` of two polynomials. -/
def fischerPairing : MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] R :=
  (basisMonomials σ R).constr R fun m ↦ (multiFactorial m : R) • lcoeff R m

/-- The pairing with a monomial reads off a coefficient. -/
theorem fischerPairing_monomial (m : σ →₀ ℕ) (a : R) (q : MvPolynomial σ R) :
    fischerPairing (monomial m a) q = a * ((multiFactorial m : R) * coeff m q) := by
  have h : monomial m a = a • basisMonomials σ R m := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h, map_smul, LinearMap.smul_apply, fischerPairing, Module.Basis.constr_basis]
  simp [lcoeff_apply]

/-- The pairing with one reads off the constant coefficient. -/
theorem fischerPairing_one (q : MvPolynomial σ R) : fischerPairing 1 q = coeff 0 q := by
  rw [one_def, fischerPairing_monomial]
  simp [multiFactorial]

/-- Raising one exponent multiplies the factorial by the new exponent. -/
theorem multiFactorial_add_single (m : σ →₀ ℕ) (i : σ) :
    multiFactorial (m + Finsupp.single i 1) = (m i + 1) * multiFactorial m := by
  classical
  have h : ∀ j, ((m + Finsupp.single i 1 : σ →₀ ℕ)) j = Function.update (⇑m) i (m i + 1) j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simp only [multiFactorial, h]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ factorial (m j)) (Finset.mem_univ i)]
  simp only [Function.update_self, Nat.factorial_succ, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Differentiation is adjoint to multiplication by the variable. -/
theorem fischerPairing_X_mul (i : σ) (p q : MvPolynomial σ R) :
    fischerPairing (X i * p) q = fischerPairing p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [mul_comm, X, monomial_mul, mul_one, fischerPairing_monomial, fischerPairing_monomial,
      multiFactorial_add_single, coeff_pderiv]
    push_cast
    ring
  | add p p' hp hp' => simp only [mul_add, map_add, LinearMap.add_apply, hp, hp']

/-- The pairing as a sum over the support of the first polynomial. -/
theorem fischerPairing_eq_sum (p q : MvPolynomial σ R) :
    fischerPairing p q = ∑ m ∈ p.support, coeff m p * ((multiFactorial m : R) * coeff m q) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ fischerPairing_monomial _ _ _

/-- The pairing commutes with change of coefficients. -/
theorem fischerPairing_map {S : Type*} [CommRing S] (f : R →+* S) (p q : MvPolynomial σ R) :
    fischerPairing (map f p) (map f q) = f (fischerPairing p q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => simp [map_monomial, fischerPairing_monomial, coeff_map]
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']

/-- Multiplication by any polynomial has an adjoint. -/
theorem exists_adjoint_mul (p : MvPolynomial σ R) :
    ∃ T : MvPolynomial σ R → MvPolynomial σ R,
      ∀ a q, fischerPairing (p * a) q = fischerPairing a (T q) := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨fun q ↦ r • q, fun a q ↦ by simp [C_mul']⟩
  | add p p' hp hp' =>
    obtain ⟨T, hT⟩ := hp
    obtain ⟨T', hT'⟩ := hp'
    exact ⟨fun q ↦ T q + T' q, fun a q ↦ by simp [add_mul, hT, hT']⟩
  | mul_X p i hp =>
    obtain ⟨T, hT⟩ := hp
    exact ⟨fun q ↦ pderiv i (T q), fun a q ↦ by rw [mul_assoc, hT, fischerPairing_X_mul]⟩

end MvPolynomial

namespace Matrix

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The substitution `x ↦ x N` in polynomials in the entries of a matrix. -/
def rightSubst (N : Matrix n n R) : MvPolynomial (n × n) R →ₐ[R] MvPolynomial (n × n) R :=
  aeval fun p ↦ ∑ l, X (p.1, l) * MvPolynomial.C (N l p.2)

omit [DecidableEq n] in
/-- The substitution at a variable. -/
@[simp]
theorem rightSubst_X (N : Matrix n n R) (a b : n) :
    rightSubst N (X (a, b)) = ∑ l, X (a, l) * MvPolynomial.C (N l b) :=
  aeval_X _ _

variable (n R) in
/-- The determinant of the generic matrix. -/
def genDet : MvPolynomial (n × n) R := (mvPolynomialX n n R).det

/-- The substitution multiplies the generic determinant by the determinant. -/
theorem rightSubst_genDet (N : Matrix n n R) :
    rightSubst N (genDet n R) = genDet n R * MvPolynomial.C N.det := by
  rw [genDet, AlgHom.map_det,
    show MvPolynomial.C N.det = (N.map (MvPolynomial.C : R →+* MvPolynomial (n × n) R)).det
      from RingHom.map_det _ _, ← det_mul]
  congr 1
  ext i j
  simp [mul_apply]

/-- Change of coefficients preserves the generic determinant. -/
theorem map_genDet {S : Type*} [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (genDet n R) = genDet n S := by
  rw [genDet, RingHom.map_det]
  congr 1
  ext i j
  simp

omit [DecidableEq n] in
/-- The substitution preserves the constant coefficient. -/
theorem coeff_zero_rightSubst (N : Matrix n n R) (q : MvPolynomial (n × n) R) :
    coeff 0 (rightSubst N q) = coeff 0 q := by
  rw [← constantCoeff_eq]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => obtain ⟨a, b⟩ := i; simp [hp]

/-- The chain rule for a substitution. -/
theorem pderiv_rightSubst (N : Matrix n n R) (a b : n) (q : MvPolynomial (n × n) R) :
    pderiv (a, b) (rightSubst N q) = rightSubst N (∑ l, N b l • pderiv (a, l) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p p' hp hp' => simp only [map_add, hp, hp', smul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨c, d⟩ := i
    have hX : pderiv (a, b) (rightSubst N (X (c, d))) =
        rightSubst N (∑ l, N b l • pderiv (a, l) (X (c, d))) := by
      rcases eq_or_ne c a with rfl | hca
      · simp [pderiv_X, Pi.single_apply, mul_comm, MvPolynomial.smul_eq_C_mul]
      · simp [pderiv_X, hca]
    rw [map_mul, pderiv_mul, hp, hX, ← map_mul, ← map_mul, ← map_add]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, pderiv_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_add, smul_mul_assoc, mul_smul_comm]

/-- The substitutions by a matrix and by its transpose are adjoint. -/
theorem fischerPairing_rightSubst (N : Matrix n n R) (p q : MvPolynomial (n × n) R) :
    fischerPairing (rightSubst N p) q = fischerPairing p (rightSubst Nᵀ q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, fischerPairing_one, fischerPairing_one,
      coeff_zero_rightSubst]
  | add p p' hp hp' => simp only [map_add, LinearMap.add_apply, hp, hp']
  | mul_X p i hp =>
    obtain ⟨a, b⟩ := i
    have h : fischerPairing (rightSubst N (p * X (a, b))) q =
        fischerPairing (rightSubst N p) (∑ l, N l b • pderiv (a, l) q) := by
      rw [map_mul, rightSubst_X, Finset.mul_sum, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show rightSubst N p * (X (a, l) * MvPolynomial.C (N l b)) =
          N l b • (X (a, l) * rightSubst N p) by rw [MvPolynomial.smul_eq_C_mul]; ring,
        map_smul, LinearMap.smul_apply, fischerPairing_X_mul, map_smul]
    rw [h, hp, mul_comm p, fischerPairing_X_mul, pderiv_rightSubst]
    rfl

/-- Pairing with a power of the determinant is semi-invariant. -/
theorem fischerPairing_rightSubst_genDet_pow (N : Matrix n n R) (r : ℕ)
    (p : MvPolynomial (n × n) R) :
    fischerPairing (rightSubst N p) (genDet n R ^ r) =
      N.det ^ r * fischerPairing p (genDet n R ^ r) := by
  rw [fischerPairing_rightSubst, map_pow, rightSubst_genDet, mul_pow, ← map_pow,
    mul_comm (genDet n R ^ r), C_mul', map_smul, det_transpose, smul_eq_mul]

variable (n) in
/-- In characteristic zero a power of the determinant pairs nontrivially with itself. -/
theorem fischerPairing_genDet_pow_self_ne_zero (k : Type*) [Field k] [CharZero k] (r : ℕ) :
    fischerPairing (genDet n k ^ r) (genDet n k ^ r) ≠ 0 := by
  have h : (0 : ℚ) < fischerPairing (genDet n ℚ ^ r) (genDet n ℚ ^ r) := by
    set D := genDet n ℚ ^ r
    have hD : D ≠ 0 := pow_ne_zero _ (det_mvPolynomialX_ne_zero _ _)
    rw [fischerPairing_eq_sum]
    refine Finset.sum_pos (fun m hm ↦ ?_) (support_nonempty.mpr hD)
    have hw : 0 < (multiFactorial m : ℚ) := by
      exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (m i)
    have : coeff m D * ((multiFactorial m : ℚ) * coeff m D) =
        multiFactorial m * (coeff m D * coeff m D) := by ring
    rw [this]
    exact mul_pos hw (mul_self_pos.mpr (mem_support_iff.mp hm))
  rw [← map_genDet (algebraMap ℚ k), ← map_pow, fischerPairing_map]
  exact (map_ne_zero _).mpr h.ne'

variable (n) in
/-- Multiplication by the determinant carries the functional of a power of the determinant to
a multiple of that of the power before. -/
theorem exists_fischerPairing_genDet_mul (k : Type*) [Field k] [CharZero k] (r : ℕ) :
    ∃ c : k, ∀ a : MvPolynomial (n × n) k,
      fischerPairing (genDet n k * a) (genDet n k ^ (r + 1)) =
        c * fischerPairing a (genDet n k ^ r) := by
  obtain ⟨T, hT⟩ := exists_adjoint_mul (genDet n k)
  set q := T (genDet n k ^ (r + 1))
  let S := MvPolynomial (n × n) k
  let U : Matrix n n S := mvPolynomialX n n k
  have hS : ∀ a : MvPolynomial (n × n) S,
      fischerPairing a (MvPolynomial.map (algebraMap k S) q) =
        fischerPairing (genDet n S * a) (genDet n S ^ (r + 1)) := by
    intro a
    induction a using MvPolynomial.induction_on' with
    | monomial m b =>
      have hm : monomial m b =
          b • MvPolynomial.map (algebraMap k S) (monomial m (1 : k)) := by
        simp [map_monomial, smul_monomial]
      rw [hm, map_smul, LinearMap.smul_apply, mul_smul_comm, map_smul, LinearMap.smul_apply,
        fischerPairing_map, ← hT, ← map_genDet (algebraMap k S), ← map_pow, ← map_mul,
        fischerPairing_map]
    | add a a' ha ha' => simp only [mul_add, map_add, LinearMap.add_apply, ha, ha']
  have hUt : U.det ≠ 0 := det_mvPolynomialX_ne_zero _ _
  have key : rightSubst Uᵀ (MvPolynomial.map (algebraMap k S) q) =
      U.det ^ r • MvPolynomial.map (algebraMap k S) q := by
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    have hpair : ∀ b : MvPolynomial (n × n) S,
        fischerPairing (monomial m 1) b = (multiFactorial m : S) * coeff m b := fun b ↦ by
      rw [fischerPairing_monomial, one_mul]
    have hw : ((multiFactorial m : ℕ) : S) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (m i)).ne'
    refine mul_left_cancel₀ hw ?_
    rw [← hpair, ← hpair, ← fischerPairing_rightSubst, map_smul, hS, hS, smul_eq_mul]
    refine mul_left_cancel₀ hUt ?_
    have hsub : rightSubst U (genDet n S * monomial m 1) =
        U.det • (genDet n S * rightSubst U (monomial m 1)) := by
      rw [map_mul, rightSubst_genDet, MvPolynomial.smul_eq_C_mul]
      ring
    calc U.det * fischerPairing (genDet n S * rightSubst U (monomial m 1)) (genDet n S ^ (r + 1))
        = fischerPairing (rightSubst U (genDet n S * monomial m 1)) (genDet n S ^ (r + 1)) := by
          rw [hsub, map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = _ := by rw [fischerPairing_rightSubst_genDet_pow, pow_succ]; ring
  refine ⟨MvPolynomial.eval (fun p ↦ (1 : Matrix n n k) p.1 p.2) q, fun a ↦ ?_⟩
  rw [hT]
  have hq : q = MvPolynomial.eval (fun p ↦ (1 : Matrix n n k) p.1 p.2) q • genDet n k ^ r := by
    -- read the identity at the identity matrix
    have h := congrArg (MvPolynomial.eval fun p ↦ (1 : Matrix n n S) p.1 p.2) key
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] at h
    have hl : MvPolynomial.eval (fun p ↦ (1 : Matrix n n S) p.1 p.2)
        (rightSubst Uᵀ (MvPolynomial.map (algebraMap k S) q)) =
          aeval (fun p : n × n ↦ Uᵀ p.1 p.2) q := by
      rw [rightSubst, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
      rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
      congr 2
      funext p
      simp [Matrix.one_apply, transpose_apply]
    have hr : MvPolynomial.eval (fun p ↦ (1 : Matrix n n S) p.1 p.2)
        (MvPolynomial.map (algebraMap k S) q) =
          algebraMap k S (MvPolynomial.eval (fun p ↦ (1 : Matrix n n k) p.1 p.2) q) := by
      rw [eval_map, ← aeval_def, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
        ← aeval_algebraMap_apply]
      congr 2
      funext p
      simp [Matrix.one_apply, apply_ite (algebraMap k S)]
    rw [hl, hr] at h
    have h' := congrArg (aeval fun p : n × n ↦ (X (p.2, p.1) : S)) h
    have hid : aeval (fun p : n × n ↦ (X (p.2, p.1) : S))
        (aeval (fun p : n × n ↦ Uᵀ p.1 p.2) q) = q := by
      rw [← AlgHom.comp_apply, comp_aeval]
      conv_rhs => rw [← aeval_X_left_apply q]
      congr 2
      funext p
      simp [U]
    have hdet : aeval (fun p : n × n ↦ (X (p.2, p.1) : S)) U.det = genDet n k := by
      rw [AlgHom.map_det, genDet, ← det_transpose (mvPolynomialX n n k)]
      congr 1
      ext i j
      simp [U]
    rw [hid, map_mul, map_pow, hdet, AlgHom.commutes, algebraMap_eq, mul_comm, ← smul_eq_C_mul]
      at h'
    exact h'
  exact ((congrArg (fischerPairing a) hq).trans (map_smul _ _ _))

end Matrix
