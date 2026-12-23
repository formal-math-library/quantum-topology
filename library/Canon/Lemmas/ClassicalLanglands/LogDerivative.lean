/-
The rules for logarithmic derivatives of units by differential operators.
-/
import Canon.ClassicalLanglands.LogDerivative

/-!
# Rules for logarithmic derivatives

The logarithmic derivative turns products of units into sums, and it commutes with composition
by operators on the left among those operators that kill `1`. These are the cocycle and
linearity properties that make it glue.

## Main results

* `ClassicalLanglands.logDerivative_mul`
* `ClassicalLanglands.logDerivative_mul_of_apply_one_eq_zero`
-/

namespace ClassicalLanglands

open DerivedGeometry

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

omit [CharZero k] in
/-- The conjugate by a power of a unit is a power of one plus the defect. -/
theorem one_add_conjugationDefect_pow_apply (g : Aˣ) (P : Module.End k A) (t : ℕ) (a : A) :
    ((1 + conjugationDefect g) ^ t) P a = ↑(g⁻¹ ^ t) * P (↑(g ^ t) * a) := by
  induction t generalizing P a with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.add_apply, conjugationDefect_apply, ih, ih, pow_succ', pow_succ]
    push_cast
    ring_nf

/-- The value at a product of units is the sum of the values. -/
theorem logDerivative_mul (g h : Aˣ) (P : differentialOperators k A) :
    logDerivative (g * h) P = logDerivative g P + logDerivative h P := by
  obtain ⟨n, hP⟩ := P.2
  have key : ∀ φ : A →ₗ[k] k,
      φ (logDerivative (g * h) P) = φ (logDerivative g P + logDerivative h P) := by
    intro φ
    let C := conjugationDefect (k := k) g
    let D := conjugationDefect (k := k) h
    let ev : Module.End k A →ₗ[k] k := φ ∘ₗ LinearMap.applyₗ 1
    let p : ℕ → ℕ → Polynomial k := fun a b =>
      ev ((C ^ a) ((D ^ b) P.1)) • (Module.End.choosePoly k a * Module.End.choosePoly k b)
    have hD : (D ^ (n + 1)) P.1 = 0 := conjugationDefect_pow_eq_zero h hP
    have hord : ∀ b, IsDifferentialOperatorLE A n ((D ^ b) P.1) := by
      intro b
      induction b with
      | zero => simpa using hP
      | succ b ih =>
        rw [pow_succ', Module.End.mul_apply]
        have e : D ((D ^ b) P.1) = (Algebra.lsmul k k A (↑h⁻¹ : A) : Module.End k A) ∘ₗ
            scalarCommutator ((D ^ b) P.1) (h : A) := by
          ext a
          simp [D, conjugationDefect_apply, mul_sub]
        rw [e]
        refine Nat.zero_add n ▸ (IsDifferentialOperatorLE.lsmul (↑h⁻¹ : A)).comp ?_
        exact ih.succ (h : A)
    have hC : ∀ b, (C ^ (n + 1)) ((D ^ b) P.1) = 0 := fun b =>
      conjugationDefect_pow_eq_zero g (hord b)
    let q : Polynomial k := ∑ b ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1), p a b
    have hcomp : ∀ t : ℕ, ev (((1 + conjugationDefect (g * h)) ^ t) P.1) =
        ev (((1 + C) ^ t) (((1 + D) ^ t) P.1)) := by
      intro t
      simp only [ev, C, D, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        one_add_conjugationDefect_pow_apply]
      congr 1
      rw [mul_inv, mul_pow, mul_pow, Units.val_mul, Units.val_mul]
      ring_nf
    have hq : ∀ t : ℕ, q.eval (t : k) = ev (((1 + conjugationDefect (g * h)) ^ t) P.1) := by
      intro t
      rw [hcomp, Module.End.one_add_pow_apply hD, map_sum, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, Module.End.one_add_pow_apply (hC b), map_sum,
        Polynomial.eval_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [p, Polynomial.eval_smul, Polynomial.eval_mul, Module.End.choosePoly_eval,
        map_smul, smul_eq_mul]
      ring
    have h1 := Module.End.apply_logOneAdd_eq_derivative
      (conjugationDefect_pow_eq_zero (g * h) hP) ev q hq
    refine h1.trans ?_
    have hg : ∀ a, (Polynomial.derivative (Module.End.choosePoly k (a + 1))).eval 0 =
        (-1 : k) ^ a / (a + 1) := Module.End.derivative_choosePoly_succ_eval_zero
    simp only [q, p, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
      Polynomial.derivative_smul, Polynomial.eval_smul, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Module.End.choosePoly_eval_zero, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    rw [logDerivative_apply, logDerivative_apply, map_add]
    congr 1
    · rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp),
        Finset.sum_range_succ' _ n, Module.End.logOneAdd_eq_sum
          (Module.End.pow_apply_eq_zero_of_le (hC 0) le_rfl |> fun e => by simpa using e),
        Module.End.derivative_choosePoly_zero, Finset.sum_range_succ _ n]
      simp only [pow_zero, Module.End.one_apply, hg, Polynomial.eval_zero, mul_zero, 
        add_zero, if_true, mul_one]
      have hlast : (C ^ (n + 1)) P.1 = 0 := conjugationDefect_pow_eq_zero g hP
      simp [ev, C, hlast, LinearMap.sum_apply, mul_comm]
    · have hsum : Module.End.logOneAdd D P.1 = ∑ m ∈ Finset.range n,
          ((-1 : k) ^ m / (m + 1)) • (D ^ (m + 1)) P.1 := by
        rw [Module.End.logOneAdd_eq_sum hD, Finset.sum_range_succ, hD, smul_zero, add_zero]
      rw [Finset.sum_range_succ' _ n, show Module.End.logOneAdd (conjugationDefect h) P.1 = _
        from hsum, Module.End.derivative_choosePoly_zero]
      simp only [Polynomial.eval_zero, mul_zero, Finset.sum_const_zero, add_zero]
      rw [LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [ha]) (by simp)]
      simp [ev, D, hg, mul_comm]
  exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => by
    rw [map_sub, key, sub_self])

/-- For `P 1 = 0` composition with any operator `Q` gives `Q` of the value at `P`. -/
theorem logDerivative_mul_of_apply_one_eq_zero (g : Aˣ) (Q P : differentialOperators k A)
    (hP : (P : Module.End k A) 1 = 0) :
    logDerivative g (Q * P) = (Q : Module.End k A) (logDerivative g P) := by
  obtain ⟨n, hn⟩ := P.2
  obtain ⟨m, hm⟩ := Q.2
  have h := Module.End.logOneAdd_bilin (conjugationDefect_pow_eq_zero g (hm.comp hn))
    (conjugationDefect_pow_eq_zero g hm) (conjugationDefect_pow_eq_zero g hn)
    (LinearMap.applyₗ (1 : A))
    ((LinearMap.id : Module.End k A →ₗ[k] Module.End k A).compl₂ (LinearMap.applyₗ (1 : A)))
    fun t => by
      simp only [LinearMap.applyₗ_apply_apply, LinearMap.compl₂_apply, LinearMap.id_apply,
        one_add_conjugationDefect_pow_apply, LinearMap.comp_apply, mul_one]
      congr 2
      rw [← mul_assoc, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul]
  simpa [LinearMap.compl₂_apply, hP, logDerivative_apply, Module.End.mul_eq_comp] using h

/-- The value at the unit one is zero. -/
theorem logDerivative_one_eq_zero (P : differentialOperators k A) :
    logDerivative (1 : Aˣ) P = 0 := by
  simpa using logDerivative_mul (1 : Aˣ) 1 P

omit [CharZero k] in
/-- Logarithmic derivatives commute with a map of algebras that intertwines two operators. -/
theorem map_logDerivative {B : Type*} [CommRing B] [Algebra k B] (r : A →ₐ[k] B) (g : Aˣ)
    (P : differentialOperators k A) (Q : differentialOperators k B)
    (h : ∀ a, r ((P : Module.End k A) a) = (Q : Module.End k B) (r a)) :
    r (logDerivative g P) = logDerivative (Units.map r g) Q := by
  obtain ⟨m, hP⟩ := P.2
  obtain ⟨n, hQ⟩ := Q.2
  have hpow : ∀ (i : ℕ) (a : A),
      r (((conjugationDefect g ^ i) P.1) a) =
        ((conjugationDefect (Units.map (r : A →* B) g) ^ i) Q.1) (r a) := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      intro a
      have e : r (↑g⁻¹ : A) = (↑(Units.map (r : A →* B) g)⁻¹ : B) := rfl
      simp only [pow_succ', Module.End.mul_apply, conjugationDefect_apply, map_sub, map_mul, ih, e,
        Units.coe_map, MonoidHom.coe_coe]
  simp only [logDerivative_apply]
  rw [Module.End.logOneAdd_eq_sum (Module.End.pow_apply_eq_zero_of_le
      (conjugationDefect_pow_eq_zero g hP) (le_max_left (m + 1) (n + 1))),
    Module.End.logOneAdd_eq_sum (Module.End.pow_apply_eq_zero_of_le
      (conjugationDefect_pow_eq_zero (Units.map (r : A →* B) g) hQ) (le_max_right (m + 1) (n + 1))),
    LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hpow, map_one]

end ClassicalLanglands
