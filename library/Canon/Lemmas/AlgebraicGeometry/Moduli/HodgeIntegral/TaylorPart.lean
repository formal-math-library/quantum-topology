/-
Hodge integrals of exponentials of Chern characters as Taylor parts.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeNumber
import Canon.Lemmas.Combinatorics.OddTaylor

/-!
# Exponentials of Chern characters

A sequence of polynomials `E M` in the variables `X p`, standing for `ch_{2p+1}`, is exponential
along weights `w` when `E 0 = 1` and `M E M = ∑ p, w p X p E (M - 1 - 2 p)`: it is the sequence of
the parts of `exp (∑ w p / (2 p + 1) u^(2 p + 1) X p)`.  A linear form given on the monomials takes
the value `taylorPart w M` on `E M`.  The classes `λ_j` are exponential along `(2 p + 1)!`.

## Main definitions

* `GromovWitten.IsExponentialSequence`, `GromovWitten.evalMonomials`.

## Main results

* `GromovWitten.IsExponentialSequence.evalMonomials_eq`: the value is the Taylor part.
* `GromovWitten.IsExponentialSequence.mul`: products add the weights.
* `GromovWitten.IsExponentialSequence.scale`: scaling the variable scales the weights.
* `GromovWitten.hodgeNumber_X`: the integral of `λ_j` is a Taylor part.
-/

noncomputable section

open Finset MvPolynomial SplitProduct
open scoped Nat

namespace GromovWitten

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The sequence `E` is that of the parts of the exponential along the weights `w`. -/
structure IsExponentialSequence (w : ℕ → A) (E : ℕ → MvPolynomial ℕ A) : Prop where
  /-- The part of degree zero is one. -/
  zero : E 0 = 1
  /-- The recursion in the degree. -/
  recursion : ∀ M : ℕ, (M : MvPolynomial ℕ A) * E M =
    ∑ p ∈ range ((M + 1) / 2), C (w p) * (X p * E (M - 1 - 2 * p))

/-- The linear form with the values `f` on the monomials. -/
def evalMonomials (f : Multiset ℕ → A) : MvPolynomial ℕ A →ₗ[A] A :=
  (basisMonomials ℕ A).constr A fun s => f (Finsupp.toMultiset s)

omit [Algebra ℚ A] in
theorem evalMonomials_monomial (f : Multiset ℕ → A) (s : ℕ →₀ ℕ) (x : A) :
    evalMonomials f (monomial s x) = x * f (Finsupp.toMultiset s) := by
  have h : monomial s x = x • basisMonomials ℕ A s := by simp [smul_monomial]
  rw [h, map_smul, evalMonomials, Module.Basis.constr_basis, smul_eq_mul]

omit [Algebra ℚ A] in
theorem evalMonomials_one (f : Multiset ℕ → A) : evalMonomials f 1 = f 0 := by
  rw [← C_1, C_apply, evalMonomials_monomial, one_mul, Finsupp.toMultiset_zero]

omit [Algebra ℚ A] in
/-- A variable inserts its index. -/
theorem evalMonomials_X_mul (f : Multiset ℕ → A) (p : ℕ) (P : MvPolynomial ℕ A) :
    evalMonomials f (X p * P) = evalMonomials (fun c => f (p ::ₘ c)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s x =>
    rw [X, monomial_mul, evalMonomials_monomial, evalMonomials_monomial, one_mul, map_add,
      Finsupp.toMultiset_single, one_nsmul, Multiset.singleton_add]
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ]

omit [Algebra ℚ A] in
theorem evalMonomials_C_mul (f : Multiset ℕ → A) (x : A) (P : MvPolynomial ℕ A) :
    evalMonomials f (C x * P) = x * evalMonomials f P := by
  rw [C_mul', map_smul, smul_eq_mul]

/-- A linear form takes the Taylor parts as values on an exponential sequence. -/
theorem IsExponentialSequence.evalMonomials_eq {w : ℕ → A} {E : ℕ → MvPolynomial ℕ A}
    (h : IsExponentialSequence w E) (M : ℕ) (f : Multiset ℕ → A) :
    evalMonomials f (E M) = taylorPart w M f := by
  induction M using Nat.strong_induction_on generalizing f with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · rw [h.zero, evalMonomials_one, taylorPart_zero]
    refine eq_of_natCast_mul_eq hM ?_
    have e := congrArg (evalMonomials f) (h.recursion M)
    rw [← map_natCast (C (σ := ℕ) (R := A)) M, evalMonomials_C_mul, map_sum] at e
    rw [e, natCast_mul_taylorPart]
    refine sum_congr rfl fun p hp => ?_
    rw [evalMonomials_C_mul, evalMonomials_X_mul, ih _ (by omega)]

omit [Algebra ℚ A] in
/-- Scaling the variable of an exponential sequence scales the weights. -/
theorem IsExponentialSequence.scale {w : ℕ → A} {E : ℕ → MvPolynomial ℕ A}
    (h : IsExponentialSequence w E) (x : A) :
    IsExponentialSequence (fun p => x ^ (2 * p + 1) * w p) fun j => C (x ^ j) * E j where
  zero := by simp [h.zero]
  recursion M := by
    rw [mul_left_comm, h.recursion, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨j, hj⟩ : ∃ j, M = 2 * p + 1 + j :=
      Nat.exists_eq_add_of_le (by have := Finset.mem_range.1 hp; omega)
    rw [hj, show 2 * p + 1 + j - 1 - 2 * p = j by omega, pow_add, map_mul, map_mul]
    ring

omit [Algebra ℚ A] in
/-- The product of exponential sequences is exponential along the sum of the weights. -/
theorem IsExponentialSequence.mul {w w' : ℕ → A} {E E' : ℕ → MvPolynomial ℕ A}
    (h : IsExponentialSequence w E) (h' : IsExponentialSequence w' E') :
    IsExponentialSequence (fun p => w p + w' p)
      fun M => ∑ i ∈ range (M + 1), E i * E' (M - i) where
  zero := by simp [h.zero, h'.zero]
  recursion M := by
    rw [natCast_mul_sum_mul (w := fun p => C (w p)) (w' := fun p => C (w' p))
      (x' := fun p i => X p * E i) (y' := fun p i => X p * E' i) h.recursion h'.recursion]
    refine sum_congr rfl fun p _ => ?_
    rw [map_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

/-- The Chern classes of the Hodge bundle are exponential along `(2 p + 1)!`. -/
theorem isExponentialSequence_chernClassPolynomial :
    IsExponentialSequence (fun p => (((2 * p + 1)! : ℕ) : A))
      fun j => MvPolynomial.map (algebraMap ℚ A) (chernClassPolynomial j) where
  zero := by rw [chernClassPolynomial, map_one]
  recursion M := by
    cases M with
    | zero => simp
    | succ j =>
      have e : ((j + 1 : ℕ) : MvPolynomial ℕ A) * C (algebraMap ℚ A (1 / (j + 1 : ℚ))) = 1 := by
        rw [← map_natCast (C (σ := ℕ) (R := A)), ← map_mul, ← map_natCast (algebraMap ℚ A),
          ← map_mul, Nat.cast_add_one, mul_one_div_cancel (Nat.cast_add_one_ne_zero j), map_one,
          map_one]
      rw [chernClassPolynomial, map_mul, MvPolynomial.map_C, ← mul_assoc, e, one_mul, map_sum,
        Fin.sum_univ_eq_sum_range fun i => MvPolynomial.map (algebraMap ℚ A)
          (C (((2 * i + 1)! : ℕ) : ℚ) * X i * chernClassPolynomial (j - 2 * i)),
        show (j + 1 + 1) / 2 = j / 2 + 1 by omega]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, MvPolynomial.map_C, map_X, map_natCast, Nat.add_sub_cancel, mul_assoc]

/-- The Hodge integral is the linear form of `hodgeCharNumber` after substitution. -/
theorem hodgeNumber_eq_evalMonomials (g : ℕ) (d : Multiset ℕ) (P : MvPolynomial ℕ A) :
    hodgeNumber g d P = evalMonomials (fun c => algebraMap ℚ A (hodgeCharNumber g c d))
      (eval₂ C (fun j => MvPolynomial.map (algebraMap ℚ A) (chernClassPolynomial j)) P) := by
  rw [← hodgeNumberLinear_apply, hodgeNumberLinear, LinearMap.comp_apply]
  rfl

/-- The integral of `λ_j` is a Taylor part of the integrals of Chern characters. -/
theorem hodgeNumber_X (g : ℕ) (d : Multiset ℕ) (j : ℕ) :
    hodgeNumber g d (X j : MvPolynomial ℕ A) =
      taylorPart (fun p => (((2 * p + 1)! : ℕ) : A)) j
        fun c => algebraMap ℚ A (hodgeCharNumber g c d) := by
  rw [hodgeNumber_eq_evalMonomials, eval₂_X,
    isExponentialSequence_chernClassPolynomial.evalMonomials_eq]

end GromovWitten
