/-
The logarithm of an endomorphism that is locally unipotent at a vector.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The logarithm of a locally unipotent endomorphism

For an endomorphism `C` of a vector space over a field of characteristic zero with `C ^ n x = 0`,
the series `log (1 + C) x = ∑ (-1) ^ m / (m + 1) • C ^ (m + 1) x` is finite. For every linear
functional `φ` the function `t ↦ φ ((1 + C) ^ t x)` on the natural numbers is a polynomial, and
`φ (log (1 + C) x)` is its derivative at zero; this determines the logarithm and gives its
behaviour on products.

## Main definitions

* `Module.End.logOneAdd C x`: the value at `x` of `log (1 + C)`.

## Main results

* `Module.End.logOneAdd_bilin`: the Leibniz rule.
-/

open Polynomial Finset

noncomputable section

namespace Module.End

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- The sum `∑ (-1) ^ m / (m + 1) • C ^ (m + 1) x` over natural numbers `m`, which is
`log (1 + C) x` when only finitely many terms are non-zero. -/
def logOneAdd (C : Module.End k M) (x : M) : M :=
  ∑ᶠ m : ℕ, ((-1 : k) ^ m / (m + 1)) • (C ^ (m + 1)) x

/-- Powers beyond a vanishing one vanish. -/
theorem pow_apply_eq_zero_of_le {C : Module.End k M} {x : M} {n m : ℕ} (h : (C ^ n) x = 0)
    (hm : n ≤ m) : (C ^ m) x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, pow_add, Module.End.mul_apply, h, map_zero]

/-- The series as a finite sum. -/
theorem logOneAdd_eq_sum {C : Module.End k M} {x : M} {n : ℕ} (h : (C ^ n) x = 0) :
    logOneAdd C x = ∑ m ∈ range n, ((-1 : k) ^ m / (m + 1)) • (C ^ (m + 1)) x := by
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  simp only [coe_range, Set.mem_Iio]
  by_contra hlt
  exact hm (by simp [pow_apply_eq_zero_of_le h (Nat.le_succ_of_le (not_lt.1 hlt))])

/-- The series is additive where it is finite. -/
theorem logOneAdd_add {C : Module.End k M} {x y : M} {n m : ℕ} (hx : (C ^ n) x = 0)
    (hy : (C ^ m) y = 0) : logOneAdd C (x + y) = logOneAdd C x + logOneAdd C y := by
  have h1 := pow_apply_eq_zero_of_le hx (le_max_left n m)
  have h2 := pow_apply_eq_zero_of_le hy (le_max_right n m)
  rw [logOneAdd_eq_sum h1, logOneAdd_eq_sum h2,
    logOneAdd_eq_sum (C := C) (x := x + y) (n := max n m) (by rw [map_add, h1, h2, add_zero]),
    ← sum_add_distrib]
  simp only [map_add, smul_add]

/-- The series commutes with scalars. -/
theorem logOneAdd_smul (C : Module.End k M) (c : k) (x : M) :
    logOneAdd C (c • x) = c • logOneAdd C x := by
  rw [logOneAdd, logOneAdd, smul_finsum]
  simp only [map_smul, smul_comm c]

/-- The binomial polynomial `t ↦ t.choose m`. -/
def choosePoly (k : Type*) [Field k] (m : ℕ) : k[X] :=
  ((m.factorial : k))⁻¹ • descPochhammer k m

section CharZero

variable [CharZero k]

/-- The binomial polynomial takes the binomial coefficients as values. -/
theorem choosePoly_eval (m t : ℕ) : (choosePoly k m).eval (t : k) = (t.choose m : k) := by
  rw [choosePoly, eval_smul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), one_mul]

/-- The value at zero of a binomial polynomial. -/
theorem choosePoly_eval_zero (m : ℕ) : (choosePoly k m).eval 0 = if m = 0 then 1 else 0 := by
  have h := choosePoly_eval (k := k) m 0
  rw [Nat.cast_zero] at h
  rw [h]
  rcases m with _ | m <;> simp

/-- The derivative at zero of a binomial polynomial. -/
theorem derivative_choosePoly_succ_eval_zero (m : ℕ) :
    (derivative (choosePoly k (m + 1))).eval 0 = (-1) ^ m / (m + 1) := by
  have h : (descPochhammer k m).eval (-1) = (-1) ^ m * m.factorial := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_eval, ih, Nat.factorial_succ, pow_succ]
      push_cast
      ring
  rw [choosePoly, derivative_smul, eval_smul, descPochhammer_succ_left, derivative_mul,
    derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero, eval_comp, eval_sub,
    eval_X, eval_one, zero_sub, h, Nat.factorial_succ, smul_eq_mul]
  push_cast
  have h1 : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have h2 : (m : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp

omit [CharZero k] in
/-- The derivative at zero of a binomial polynomial in degree zero. -/
theorem derivative_choosePoly_zero : derivative (choosePoly k 0) = 0 := by
  simp [choosePoly]

omit [CharZero k] in
/-- A power of `1 + C` at a vector is a binomial sum. -/
theorem one_add_pow_apply {C : Module.End k M} {x : M} {n : ℕ} (h : (C ^ n) x = 0) (t : ℕ) :
    ((1 + C) ^ t) x = ∑ a ∈ range n, (t.choose a : k) • (C ^ a) x := by
  rw [add_comm, (Commute.one_right C).add_pow, LinearMap.sum_apply]
  have e1 : ∀ a ∈ range (t + 1), ((C ^ a * 1 ^ (t - a) * (t.choose a : Module.End k M))) x =
      (t.choose a : k) • (C ^ a) x := fun a _ => by
    rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul,
      Nat.cast_smul_eq_nsmul k]
  rw [sum_congr rfl e1]
  rcases le_total (t + 1) n with hle | hle
  · refine sum_subset (range_mono hle) fun a _ ha => ?_
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.1 (mt mem_range.2 ha))), Nat.cast_zero,
      zero_smul]
  · refine (sum_subset (range_mono hle) fun a _ ha => ?_).symm
    rw [pow_apply_eq_zero_of_le h (not_lt.1 (mt mem_range.2 ha)), smul_zero]

/-- The logarithm at `x`, read in a functional, is the derivative at zero of the polynomial that
interpolates `t ↦ φ ((1 + C) ^ t x)`. -/
theorem apply_logOneAdd_eq_derivative {C : Module.End k M} {x : M} {n : ℕ} (h : (C ^ n) x = 0)
    (φ : M →ₗ[k] k) (q : k[X]) (hq : ∀ t : ℕ, q.eval (t : k) = φ (((1 + C) ^ t) x)) :
    φ (logOneAdd C x) = (derivative q).eval 0 := by
  have hq' : q = ∑ a ∈ range (n + 1), φ ((C ^ a) x) • choosePoly k a := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (Nat.cast_injective (R := k))).mono ?_)
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [hq, one_add_pow_apply (pow_apply_eq_zero_of_le h (Nat.le_succ n)), map_sum,
      eval_finsetSum]
    exact sum_congr rfl fun a _ => by
      rw [map_smul, eval_smul, choosePoly_eval, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hq', derivative_sum, eval_finsetSum, logOneAdd_eq_sum h, map_sum, sum_range_succ' _ n,
    derivative_smul, derivative_choosePoly_zero, smul_zero, eval_zero, add_zero]
  exact sum_congr rfl fun a _ => by
    rw [map_smul, derivative_smul, eval_smul, derivative_choosePoly_succ_eval_zero, smul_eq_mul,
      smul_eq_mul, mul_comm]

/-- **The Leibniz rule.** If a linear map carries the powers of `1 + C` at `z` to a bilinear
expression in the powers of `1 + D` at `x` and of `1 + E` at `y`, then it carries the logarithm of
`1 + C` at `z` to the corresponding Leibniz sum. -/
theorem logOneAdd_bilin {N P Q : Type*} [AddCommGroup N] [Module k N] [AddCommGroup P]
    [Module k P] [AddCommGroup Q] [Module k Q] {C : Module.End k M} {D : Module.End k N}
    {E : Module.End k P} {z : M} {x : N} {y : P} {l m n : ℕ} (hz : (C ^ l) z = 0)
    (hx : (D ^ m) x = 0) (hy : (E ^ n) y = 0) (f : M →ₗ[k] Q) (β : N →ₗ[k] P →ₗ[k] Q)
    (h : ∀ t : ℕ, f (((1 + C) ^ t) z) = β (((1 + D) ^ t) x) (((1 + E) ^ t) y)) :
    f (logOneAdd C z) = β (logOneAdd D x) y + β x (logOneAdd E y) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  let cD : ℕ → k := fun a => (derivative (choosePoly k a)).eval 0
  let q : k[X] := ∑ a ∈ range (m + 1), ∑ b ∈ range (n + 1),
    φ (β ((D ^ a) x) ((E ^ b) y)) • (choosePoly k a * choosePoly k b)
  have hq : ∀ t : ℕ, q.eval (t : k) = (φ ∘ₗ f) (((1 + C) ^ t) z) := by
    intro t
    rw [LinearMap.comp_apply, h, one_add_pow_apply (pow_apply_eq_zero_of_le hx (Nat.le_succ m)),
      one_add_pow_apply (pow_apply_eq_zero_of_le hy (Nat.le_succ n))]
    simp only [q, eval_finsetSum, eval_smul, eval_mul, choosePoly_eval, smul_eq_mul, map_sum,
      LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring
  have hD := logOneAdd_eq_sum (k := k) hx
  have hE := logOneAdd_eq_sum (k := k) hy
  refine (apply_logOneAdd_eq_derivative hz (φ ∘ₗ f) q hq).trans ?_
  simp only [q, derivative_sum, eval_finsetSum, derivative_smul, eval_smul, derivative_mul,
    eval_add, eval_mul, choosePoly_eval_zero, smul_eq_mul, mul_add, sum_add_distrib, map_add]
  congr 1
  · rw [hD, map_sum, LinearMap.sum_apply, map_sum, sum_range_succ' _ m, derivative_choosePoly_zero]
    simp only [eval_zero, zero_mul, mul_zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp), derivative_choosePoly_succ_eval_zero]
    simp [mul_comm]
  · rw [hE, map_sum, map_sum, sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp),
      sum_range_succ' _ n, derivative_choosePoly_zero]
    simp only [eval_zero, mul_zero, add_zero]
    refine sum_congr rfl fun b _ => ?_
    rw [derivative_choosePoly_succ_eval_zero]
    simp [mul_comm]

end CharZero

end Module.End
