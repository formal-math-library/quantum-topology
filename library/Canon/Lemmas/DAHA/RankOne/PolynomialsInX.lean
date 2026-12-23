/-
Polynomials in the first generator of the crossed product of a quantum torus with its inversion.
-/
import Canon.DAHA.RankOne.CrossedProduct
import Canon.Lemmas.QuantumTorus.OreDomain
import Mathlib.Algebra.Group.UniqueProds.Basic

/-!
# Polynomials in `X` in the crossed product

Moving a polynomial in `X` across an element of the crossed product replaces it by another
polynomial in `X`, obtained by scaling or inverting the variable; over a domain a nonzero
polynomial in `X` is not a zero divisor.

## Main results

* `DAHA.RankOne.evalX_ne_zero`, `DAHA.RankOne.eq_zero_of_mul_evalX_eq_zero`
* `DAHA.RankOne.exists_evalX_mul_eq`: the left Ore condition.
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The quantum torus sits in the crossed product at the neutral element. -/
theorem ofTorus_apply (a : QuantumTorus R q detForm) :
    ofTorus q a = SkewMonoidAlgebra.single 1 a := rfl

/-- The polynomial `f` as an element of the quantum torus. -/
def torusX : R[T;T⁻¹] →ₗ[R] QuantumTorus R q detForm :=
  Finsupp.linearCombination R (fun n : ℤ => QuantumTorus.e q detForm (n, 0)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The power `T n` goes to the monomial of degree `(n, 0)`. -/
theorem torusX_T (n : ℤ) : torusX q (T n : R[T;T⁻¹]) = QuantumTorus.e q detForm (n, 0) := by
  show Finsupp.linearCombination R (fun n : ℤ => QuantumTorus.e q detForm (n, 0))
    (Finsupp.single n 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The power `T n` evaluates to the monomial of degree `(n, 0)` in the crossed product. -/
theorem evalX_T (n : ℤ) :
    evalX q (T n : R[T;T⁻¹]) = ofTorus q (QuantumTorus.e q detForm (n, 0)) := by
  simp only [evalX, AlgHom.comp_apply]
  congr 1
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

/-- Evaluation at `X` factors through the quantum torus. -/
theorem evalX_eq (f : R[T;T⁻¹]) : evalX q f = ofTorus q (torusX q f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, map_smul, evalX_T, torusX_T]

/-- Evaluation at `X` in the quantum torus is injective. -/
theorem injective_torusX : Function.Injective (torusX q) := fun f g h => by
  refine (AddMonoidAlgebra.coeffLinearEquiv R).injective ?_
  exact LinearIndependent.finsuppLinearCombination_injective
    (QuantumTorus.linearIndependent_e.comp (fun n : ℤ => ((n, 0) : ℤ × ℤ))
      fun a b hab => (Prod.ext_iff.1 hab).1) h

/-- Evaluation at `X` in the crossed product is injective. -/
theorem injective_evalX : Function.Injective (evalX q) := fun f g h => by
  rw [evalX_eq, evalX_eq] at h
  refine injective_torusX q ?_
  simpa [ofTorus_apply] using congrArg (fun a : CrossedProduct R q => a.coeff 1) h

/-- A nonzero polynomial in `X` is a nonzero element. -/
theorem evalX_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) : evalX q f ≠ 0 :=
  (map_ne_zero_iff _ (injective_evalX q)).2 hf

/-- Over a domain a nonzero polynomial in `X` is not a right zero divisor. -/
theorem eq_zero_of_mul_evalX_eq_zero [IsDomain R] {f : R[T;T⁻¹]} (hf : f ≠ 0)
    {a : CrossedProduct R q} (h : a * evalX q f = 0) : a = 0 := by
  ext g
  have h1 := congrArg (fun b : CrossedProduct R q => b.coeff g) h
  rw [evalX_eq, ofTorus_apply] at h1
  simp only [SkewMonoidAlgebra.coeff_mul_single_one, SkewMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  have hne : g • torusX q f ≠ 0 := fun e => by
    have := congrArg (fun x => g⁻¹ • x) e
    simp only [inv_smul_smul, smul_zero] at this
    exact hf (injective_torusX q (this.trans (map_zero (torusX q)).symm))
  simpa using (mul_eq_zero.1 h1).resolve_right hne

/-- The scaling `T ↦ c T` of the variable of Laurent polynomials. -/
def scaleVar (c : Rˣ) : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  AddMonoidAlgebra.lift R R[T;T⁻¹] ℤ
    { toFun := fun n => ((c ^ n.toAdd : Rˣ) : R) • T n.toAdd
      map_one' := by simp
      map_mul' := fun m n => by
        rw [toAdd_mul, zpow_add, Units.val_mul, T_add, smul_mul_smul_comm] }

/-- The scaling multiplies `T n` by `c ^ n`. -/
theorem scaleVar_T (c : Rˣ) (n : ℤ) :
    scaleVar c (T n : R[T;T⁻¹]) = ((c ^ n : Rˣ) : R) • T n := by
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul R _)

/-- Scaling by `c⁻¹` undoes scaling by `c`. -/
theorem scaleVar_scaleVar_inv (c : Rˣ) (f : R[T;T⁻¹]) : scaleVar c⁻¹ (scaleVar c f) = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, scaleVar_T, map_smul, scaleVar_T,
      smul_smul (((c ^ n : Rˣ) : R)), ← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow,
      Units.val_one, one_smul]

/-- Scaling the variable keeps a polynomial nonzero. -/
theorem scaleVar_ne_zero (c : Rˣ) {f : R[T;T⁻¹]} (hf : f ≠ 0) : scaleVar c f ≠ 0 :=
  fun h => hf (by rw [← scaleVar_scaleVar_inv c f, h, map_zero])

/-- A generator of the quantum torus carries a polynomial in `X` across by scaling the variable. -/
theorem evalX_scaleVar_mul (v : ℤ × ℤ) (f : R[T;T⁻¹]) :
    evalX q (scaleVar (q ^ (-2 * v.2)) f) * ofTorus q (QuantumTorus.e q detForm v) =
      ofTorus q (QuantumTorus.e q detForm v) * evalX q f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, add_mul, mul_add, hf, hg]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, map_smul, scaleVar_T, map_smul,
      evalX_T, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul,
      QuantumTorus.e_mul_e, QuantumTorus.e_mul_e, map_smul, map_smul, smul_smul,
      add_comm ((n, 0) : ℤ × ℤ) v, ← zpow_mul, smul_smul, smul_smul, mul_assoc a,
      ← Units.val_mul, ← zpow_add,
      show -2 * v.2 * n + detForm ((n, 0) : ℤ × ℤ) v = detForm v ((n, 0) : ℤ × ℤ) from by
        show -2 * v.2 * n + (n * v.2 - 0 * v.1) = v.1 * 0 - v.2 * n
        ring]

/-- The involution carries a polynomial in `X` across by inverting the variable. -/
theorem evalX_invert_mul (g : Multiplicative (ZMod 2)) (hg : g = Multiplicative.ofAdd 1)
    (f : R[T;T⁻¹]) :
    evalX q (invert f) * SkewMonoidAlgebra.single g 1 =
      SkewMonoidAlgebra.single g 1 * evalX q f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp [add_mul, mul_add, hf, hg]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, map_smul, map_smul, invert_T,
      evalX_T, evalX_T, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [ofTorus_apply, ofTorus_apply, SkewMonoidAlgebra.single_mul_single,
      SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, smul_one, mul_one, one_mul]
    congr 1
    subst hg
    rw [show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm ((n, 0) : ℤ × ℤ) =
      QuantumTorus.sigma q detForm (QuantumTorus.e q detForm ((n, 0) : ℤ × ℤ)) from rfl,
      QuantumTorus.sigma_e]
    simp

/-- The elements across which every nonzero polynomial in `X` can be moved to the left. -/
def Movable (a : CrossedProduct R q) : Prop :=
  ∀ f : R[T;T⁻¹], f ≠ 0 → ∃ (g : R[T;T⁻¹]) (b : CrossedProduct R q),
    g ≠ 0 ∧ evalX q g * a = b * evalX q f

/-- Over a domain a sum of movable elements is movable. -/
theorem Movable.add [IsDomain R] {a b : CrossedProduct R q} (ha : Movable q a)
    (hb : Movable q b) : Movable q (a + b) := fun f hf => by
  obtain ⟨g, a', hg, ea⟩ := ha f hf
  obtain ⟨k, b', hk, eb⟩ := hb f hf
  refine ⟨k * g, evalX q k * a' + evalX q g * b', mul_ne_zero hk hg, ?_⟩
  rw [mul_add, add_mul, mul_assoc (evalX q k), mul_assoc (evalX q g), ← ea, ← eb,
    ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm g k]

/-- A product of movable elements is movable. -/
theorem Movable.mul {a b : CrossedProduct R q} (ha : Movable q a) (hb : Movable q b) :
    Movable q (a * b) := fun f hf => by
  obtain ⟨g, b', hg, eb⟩ := hb f hf
  obtain ⟨k, a', hk, ea⟩ := ha g hg
  exact ⟨k, a' * b', hk, by rw [← mul_assoc, ea, mul_assoc, eb, mul_assoc]⟩

/-- The left Ore condition for the nonzero polynomials in `X`. -/
theorem exists_evalX_mul_eq [IsDomain R] (a : CrossedProduct R q) : Movable q a := by
  have h0 : Movable q (0 : CrossedProduct R q) := fun f hf => ⟨f, 0, hf, by simp⟩
  have ht : ∀ x : QuantumTorus R q detForm, Movable q (ofTorus q x) := by
    intro x
    refine Submodule.span_induction ?_ ?_ ?_ ?_
      (QuantumTorus.span_e (q := q) (ω := detForm) ▸ Submodule.mem_top : x ∈ _)
    · rintro _ ⟨v, rfl⟩ f hf
      exact ⟨_, _, scaleVar_ne_zero _ hf, evalX_scaleVar_mul q v f⟩
    · simpa using h0
    · intro x y _ _ hx hy
      simpa using hx.add q hy
    · intro r x _ hx f hf
      obtain ⟨g, b, hg, e⟩ := hx f hf
      exact ⟨g, r • b, hg, by rw [map_smul, mul_smul_comm, smul_mul_assoc, e]⟩
  induction a using SkewMonoidAlgebra.induction_on with
  | zero => exact h0
  | single g x =>
    have e : (SkewMonoidAlgebra.single g x : CrossedProduct R q) =
        ofTorus q x * SkewMonoidAlgebra.single g 1 := by
      simp [ofTorus_apply, SkewMonoidAlgebra.single_mul_single]
    rw [e]
    refine (ht x).mul q ?_
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd with hg | hg
    · intro f hf
      have : g = 1 := hg
      subst this
      exact ⟨f, 1, hf, by rw [← SkewMonoidAlgebra.one_def]; simp⟩
    · intro f hf
      exact ⟨_, _, fun hi => hf (LaurentPolynomial.invert.injective (hi.trans (map_zero _).symm)),
        evalX_invert_mul q g hg f⟩
  | add a b ha hb => exact ha.add q hb

end DAHA.RankOne

end
