/-
Tests for the logarithmic derivative of a unit by differential operators.
-/
import Canon.ClassicalLanglands.LogDerivative
import Canon.Lemmas.ClassicalLanglands.LogDerivative
import Canon.Lemmas.SatakeTheory.CohomologyNotions.LogDerivativeUnique
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Tests for logarithmic derivatives

* On vector fields it is the closed one-form `g⁻¹ dg`, in every characteristic, and in a field
  with a derivation it is Mathlib's logarithmic derivative.
* It turns products of units into sums, and is linear over the differential operators on those
  that kill `1`; on an algebra with coordinates these operators admit no other such extension.
* Where `g` is the exponential of `a` the value at `P` is `P a - a * P 1`.
* On the multiplicative group `T` has the value `1` along `T d/dT` and `-T⁻²` along the square of
  `d/dT`.
-/

namespace ClassicalLanglands.LogDerivativeTests

open DerivedGeometry

section VectorFields

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A derivation as a differential operator. -/
def ofDerivation (v : Derivation k A A) : differentialOperators k A :=
  ⟨v.toLinearMap, 1, Derivation.isDifferentialOperatorLE_one v⟩

/-- On a derivation the value is `v g / g`, in every characteristic. -/
theorem logDerivative_derivation (g : Aˣ) (v : Derivation k A A) :
    logDerivative g (ofDerivation v) = ↑g⁻¹ * v g := by
  rw [logDerivative_apply, Module.End.logOneAdd_eq_sum (n := 2)
    (conjugationDefect_pow_eq_zero (P := (ofDerivation v).1) g
      (Derivation.isDifferentialOperatorLE_one v))]
  simp [Finset.sum_range_succ, conjugationDefect_apply, ofDerivation, pow_succ,
    Derivation.leibniz, mul_add, ← mul_assoc]

/-- On vector fields it is the one-form `g⁻¹ dg`. -/
theorem logDerivative_eq_liftKaehlerDifferential (g : Aˣ) (v : Derivation k A A) :
    logDerivative g (ofDerivation v) =
      v.liftKaehlerDifferential ((↑g⁻¹ : A) • KaehlerDifferential.D k A g) := by
  rw [logDerivative_derivation, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

/-- This one-form is closed. -/
theorem logDerivative_lie (g : Aˣ) (v w : Derivation k A A) :
    logDerivative g (ofDerivation ⁅v, w⁆) =
      v (logDerivative g (ofDerivation w)) - w (logDerivative g (ofDerivation v)) := by
  simp only [logDerivative_derivation, Derivation.leibniz,
    Derivation.leibniz_of_mul_eq_one _ g.inv_mul, Derivation.commutator_apply, smul_eq_mul]
  ring

/-- In a field with a derivation it is Mathlib's logarithmic derivative. -/
theorem logDerivative_eq_logDeriv {K : Type*} [Field K] [Algebra k K] (v : Derivation k K K)
    (g : Kˣ) :
    letI : Differential K := ⟨v.restrictScalars ℤ⟩
    logDerivative g (ofDerivation v) = Differential.logDeriv (g : K) := by
  rw [logDerivative_derivation, Units.val_inv_eq_inv_val, mul_comm, ← div_eq_mul_inv]
  rfl

/-- The identity operator gives zero. -/
theorem logDerivative_apply_one (g : Aˣ) : logDerivative g (1 : differentialOperators k A) = 0 := by
  simpa using logDerivative_mulOperator (k := k) g (1 : A)

/-- A derivation that is not zero on a unit gives a non-zero value. -/
theorem logDerivative_ne_zero (g : Aˣ) (v : Derivation k A A) (hv : v g ≠ 0) :
    logDerivative g (ofDerivation v) ≠ 0 := by
  rw [logDerivative_derivation]
  exact fun h => hv (by simpa [← mul_assoc] using congrArg ((g : A) * ·) h)

end VectorFields

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The value at a product of units is the sum of the values. -/
theorem logDerivative_mul_units (g h : Aˣ) (P : differentialOperators k A) :
    logDerivative (g * h) P = logDerivative g P + logDerivative h P :=
  logDerivative_mul g h P

/-- The unit one has logarithmic derivative zero. -/
theorem logDerivative_one (P : differentialOperators k A) : logDerivative (1 : Aˣ) P = 0 := by
  simpa using logDerivative_mul (1 : Aˣ) 1 P

/-- On the operators that kill `1` the value commutes with composition on the left. -/
theorem logDerivative_comp (g : Aˣ) (Q P : differentialOperators k A)
    (hP : (P : Module.End k A) 1 = 0) :
    logDerivative g (Q * P) = (Q : Module.End k A) (logDerivative g P) :=
  logDerivative_mul_of_apply_one_eq_zero g Q P hP

/-- On the square of a derivation the value is `v (v g / g)`. -/
theorem logDerivative_derivation_sq (g : Aˣ) (v : Derivation k A A) :
    logDerivative g (ofDerivation v * ofDerivation v) = v (↑g⁻¹ * v g) := by
  rw [logDerivative_mul_of_apply_one_eq_zero g _ _ v.map_one_eq_zero, logDerivative_derivation]
  rfl

/-- On an algebra with coordinates it is the only extension of `g⁻¹ dg` from vector fields to the
operators that kill `1` which is additive and linear over differential operators. -/
theorem eq_logDerivative_of_linear {n : ℕ} (c : CoordinateSystem k A (Fin n)) (g : Aˣ)
    (φ : differentialOperators k A → A)
    (hadd : ∀ P Q : differentialOperators k A, P.1 1 = 0 → Q.1 1 = 0 → φ (P + Q) = φ P + φ Q)
    (hmul : ∀ Q P : differentialOperators k A, P.1 1 = 0 → φ (Q * P) = Q.1 (φ P))
    (hder : ∀ v : Derivation k A A, φ (ofDerivation v) = ↑g⁻¹ * v g)
    {P : differentialOperators k A} (hP : P.1 1 = 0) : φ P = logDerivative g P :=
  SatakeTheory.eq_logDerivative c g φ hadd hmul
    (fun Q hQ => hder (Derivation.mk' Q.1 fun a b => hQ a b)) hP

section Exponential

open Finset Polynomial

/-- A power of an exponential. -/
theorem exp_pow [Module ℚ A] {a : A} (ha : IsNilpotent a) (t : ℕ) :
    IsNilpotent.exp a ^ t = IsNilpotent.exp ((t : A) * a) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, ← IsNilpotent.exp_add_of_commute (Commute.all _ _)
      ((Commute.all _ _).isNilpotent_mul_left ha) ha]
    push_cast
    ring_nf

/-- The exponential of a multiple of `a` as a polynomial in the factor. -/
theorem exp_mul_eq_sum [Module ℚ A] {a : A} {n : ℕ} (ha : a ^ n = 0) (t : k) :
    IsNilpotent.exp (algebraMap k A t * a) =
      ∑ i ∈ range n, t ^ i • ((i.factorial : k)⁻¹ • a ^ i) := by
  rw [IsNilpotent.exp_eq_sum (k := n) (by rw [mul_pow, ha, mul_zero])]
  refine sum_congr rfl fun i _ => ?_
  have h : ((i.factorial : ℚ)⁻¹ • a ^ i : A) = (i.factorial : k)⁻¹ • a ^ i := by
    rw [← Rat.cast_smul_eq_qsmul k]
    push_cast
    rfl
  rw [mul_pow, ← map_pow, ← Algebra.smul_def, smul_comm, h]

/-- Where the unit has a logarithm `a`, the value at `P` is `P a - a * P 1`. -/
theorem logDerivative_exp [Module ℚ A] (g : Aˣ) {a : A} (ha : IsNilpotent a)
    (hg : (g : A) = IsNilpotent.exp a) (P : differentialOperators k A) :
    logDerivative g P = P.1 a - a * P.1 1 := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hP⟩ := P.2
  have hn' : a ^ (n + 2) = 0 := by rw [pow_add, hn, zero_mul]
  let e : ℕ → A := fun i => (i.factorial : k)⁻¹ • a ^ i
  have hpow : ∀ t : ℕ, (↑(g ^ t) : A) = ∑ i ∈ range (n + 2), (t : k) ^ i • e i := fun t => by
    rw [Units.val_pow_eq_pow_val, hg, exp_pow ⟨n, hn⟩, ← exp_mul_eq_sum hn', map_natCast]
  have hinv : ∀ t : ℕ, (↑(g⁻¹ ^ t) : A) = ∑ i ∈ range (n + 2), (-(t : k)) ^ i • e i := fun t => by
    rw [← exp_mul_eq_sum hn', map_neg, map_natCast, inv_pow]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, hg, exp_pow ⟨n, hn⟩, neg_mul]
    exact IsNilpotent.exp_mul_exp_neg_self ((Commute.all _ _).isNilpotent_mul_left ⟨n, hn⟩)
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
  rw [map_sub, sub_eq_zero]
  let c : ℕ → ℕ → k := fun i j => (-1 : k) ^ i * ψ (e i * P.1 (e j))
  let q : k[X] := ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), monomial (i + j) (c i j)
  refine (Module.End.apply_logOneAdd_eq_derivative (conjugationDefect_pow_eq_zero g hP)
    (ψ ∘ₗ LinearMap.applyₗ 1) q fun t => ?_).trans ?_
  · rw [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, one_add_conjugationDefect_pow_apply,
      mul_one, hpow, hinv, map_sum, sum_mul_sum, map_sum]
    simp only [q, eval_finsetSum, eval_monomial, map_sum, map_smul, smul_mul_smul_comm,
      smul_eq_mul, c]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [neg_pow (t : k)]
    ring
  · have h := coeff_derivative q 0
    rw [coeff_zero_eq_eval_zero] at h
    have h01 : ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (if i + j = 0 + 1 then c i j else 0) =
        c 0 1 + c 1 0 := by
      rw [sum_eq_add 0 1 zero_ne_one (fun i _ hi => sum_eq_zero fun j _ => if_neg (by omega))
        (by simp) (by simp), sum_eq_single 1 (fun j _ hj => if_neg (by omega)) (by simp),
        sum_eq_single 0 (fun j _ hj => if_neg (by omega)) (by simp)]
      simp
    simp only [h, q, finsetSum_coeff, coeff_monomial, h01, c, e]
    simp [sub_eq_add_neg]

end Exponential

section MultiplicativeGroup

open LaurentPolynomial

variable (k)

/-- The linear map `Tⁿ ↦ n Tⁿ` of Laurent polynomials. -/
noncomputable def eulerLinear : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.lsum k (fun n : ℤ => (n : k) • Finsupp.lsingle n) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [CharZero k] in
/-- The value of `T d/dT` on a monomial. -/
theorem eulerLinear_single (n : ℤ) (r : k) :
    eulerLinear k (AddMonoidAlgebra.single n r) = AddMonoidAlgebra.single n ((n : k) * r) := by
  simp [eulerLinear, -single_eq_C_mul_T]

/-- The derivation `T d/dT`. -/
noncomputable def euler : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' (eulerLinear k) fun a b => by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' =>
      simp only [add_mul, map_add, ha, ha', add_smul, smul_add]
      abel
    | single m r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' =>
        simp only [mul_add, map_add, hb, hb', smul_add, add_smul]
        abel
      | single n s =>
        simp only [AddMonoidAlgebra.single_mul_single, eulerLinear_single, smul_eq_mul]
        rw [add_comm n m, ← AddMonoidAlgebra.single_add]
        congr 1
        push_cast
        ring

omit [CharZero k] in
/-- The value of `T d/dT` on a power of `T`. -/
theorem euler_T (n : ℤ) : euler k (T n) = (n : k) • T n := by
  show eulerLinear k (AddMonoidAlgebra.single n 1) = (n : k) • AddMonoidAlgebra.single n 1
  rw [eulerLinear_single, AddMonoidAlgebra.smul_single, smul_eq_mul]

omit [CharZero k] in
/-- On the multiplicative group the unit `T` has logarithmic derivative one along `T d/dT`. -/
theorem logDerivative_euler_T :
    logDerivative (isUnit_T 1).unit (ofDerivation (euler k)) = (1 : k[T;T⁻¹]) := by
  rw [logDerivative_derivation, IsUnit.unit_spec, euler_T, Int.cast_one, one_smul]
  exact (isUnit_T 1).val_inv_mul

/-- Along the square of `d/dT` the unit `T` has the value `-T⁻²`, the second derivative of a
logarithm. -/
theorem logDerivative_sq_T :
    logDerivative (isUnit_T 1).unit (ofDerivation ((T (-1) : k[T;T⁻¹]) • euler k) *
      ofDerivation ((T (-1) : k[T;T⁻¹]) • euler k)) = -T (-2) := by
  have h : (↑((isUnit_T (R := k) 1).unit⁻¹) : k[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; rfl)
  rw [logDerivative_derivation_sq, h, IsUnit.unit_spec]
  simp only [Derivation.smul_apply, smul_eq_mul, euler_T, ← T_add, Int.cast_one, one_smul]
  rw [show (-1 + (-1 + 1) : ℤ) = -1 from rfl, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    mul_neg, ← T_add]
  rfl

end MultiplicativeGroup

end ClassicalLanglands.LogDerivativeTests
