/-
The action of the special linear group of rank two on binary cubic forms.
-/
import Canon.Lemmas.ComplementaryLemmas.PolynomialFamily
import Mathlib.Algebra.Lie.Classical
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic

/-!
# Binary cubic forms

The matrix `g` sends the variables `x`, `y` to `a x + c y`, `b x + d y` for `g = (a b; c d)`. So it
acts on the cubic forms, with the basis `x³, x²y, xy², y³`.

## Main definitions

* `ComplementaryLemmas.BinaryCubic.hom`: the action of `SL₂`.
* `ComplementaryLemmas.BinaryCubic.deriv`: the action of the matrices of trace zero, its derivative.

## Main results

* `ComplementaryLemmas.BinaryCubic.exists_conj_hom_upper_eq`: conjugation by the action of the upper
  triangular unipotent matrices is a polynomial family, with the derivative as coefficient one.
* `ComplementaryLemmas.BinaryCubic.not_exists_conj_hom_eq_sum`: in characteristic five it is not given by an
  exponential series.
-/

noncomputable section

namespace ComplementaryLemmas.BinaryCubic

open Matrix

variable {k : Type*} [CommRing k]

/-- The matrix of the substitution `g` on the cubic forms, in the basis `x³, x²y, xy², y³`. -/
def form (g : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 4) (Fin 4) k :=
  !![g 0 0 ^ 3, g 0 0 ^ 2 * g 0 1, g 0 0 * g 0 1 ^ 2, g 0 1 ^ 3;
    3 * g 0 0 ^ 2 * g 1 0, g 0 0 ^ 2 * g 1 1 + 2 * g 0 0 * g 0 1 * g 1 0,
      2 * g 0 0 * g 0 1 * g 1 1 + g 0 1 ^ 2 * g 1 0, 3 * g 0 1 ^ 2 * g 1 1;
    3 * g 0 0 * g 1 0 ^ 2, 2 * g 0 0 * g 1 0 * g 1 1 + g 0 1 * g 1 0 ^ 2,
      g 0 0 * g 1 1 ^ 2 + 2 * g 0 1 * g 1 0 * g 1 1, 3 * g 0 1 * g 1 1 ^ 2;
    g 1 0 ^ 3, g 1 0 ^ 2 * g 1 1, g 1 0 * g 1 1 ^ 2, g 1 1 ^ 3]

/-- The identity acts by the identity. -/
theorem form_one : form (1 : Matrix (Fin 2) (Fin 2) k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form]

/-- The product of two substitutions acts by the product of their actions. -/
theorem form_mul (g h : Matrix (Fin 2) (Fin 2) k) : form (g * h) = form g * form h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

/-- The action of `SL₂` on the binary cubic forms. -/
def hom : SpecialLinearGroup (Fin 2) k →* GL (Fin 4) k :=
  MonoidHom.toHomUnits
    { toFun := fun g => form (g : Matrix (Fin 2) (Fin 2) k)
      map_one' := by rw [SpecialLinearGroup.coe_one, form_one]
      map_mul' := fun g h => by rw [SpecialLinearGroup.coe_mul, form_mul] }

/-- The matrix of the action of an element of `SL₂`. -/
theorem coe_hom (g : SpecialLinearGroup (Fin 2) k) :
    (hom g : Matrix (Fin 4) (Fin 4) k) = form (g : Matrix (Fin 2) (Fin 2) k) :=
  rfl

/-- The derivative at the identity of the action on the cubic forms. -/
def derivMatrix : Matrix (Fin 2) (Fin 2) k →ₗ[k] Matrix (Fin 4) (Fin 4) k where
  toFun x := !![3 * x 0 0, x 0 1, 0, 0;
    3 * x 1 0, 2 * x 0 0 + x 1 1, 2 * x 0 1, 0;
    0, 2 * x 1 0, x 0 0 + 2 * x 1 1, 3 * x 0 1;
    0, 0, x 1 0, 3 * x 1 1]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The derivative respects commutators. -/
theorem derivMatrix_lie (x y : Matrix (Fin 2) (Fin 2) k) :
    derivMatrix (x * y - y * x) = derivMatrix x * derivMatrix y - derivMatrix y * derivMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [derivMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The derivative is equivariant, up to a determinant. -/
theorem det_smul_form_mul_derivMatrix (g x : Matrix (Fin 2) (Fin 2) k) :
    g.det • (form g * derivMatrix x) = derivMatrix (g * x * g.adjugate) * form g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, derivMatrix, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.det_fin_two, Matrix.adjugate_fin_two] <;> ring

/-- The action of `𝔰𝔩₂` on the binary cubic forms, the derivative of that of `SL₂`. -/
def deriv : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Matrix (Fin 4) (Fin 4) k where
  __ := derivMatrix ∘ₗ (LieAlgebra.SpecialLinear.sl (Fin 2) k).toSubmodule.subtype
  map_lie' {x y} := derivMatrix_lie x.1 y.1

/-- The matrix of the action of an element of `𝔰𝔩₂`. -/
theorem deriv_apply (x : LieAlgebra.SpecialLinear.sl (Fin 2) k) :
    deriv x = derivMatrix x.1 :=
  rfl

section Conjugation

open LieAlgebra LieAlgebra.SpecialLinear SpecialLinearGroup

variable (k : Type*) [Field k]

/-- The invertible matrices of size four acting on all matrices by conjugation. -/
def conj : Representation k (GL (Fin 4) k) (Matrix (Fin 4) (Fin 4) k) :=
  (Representation.ofDistribMulAction k (ConjAct (GL (Fin 4) k)) (Matrix (Fin 4) (Fin 4) k)).comp
    ConjAct.toConjAct.toMonoidHom

variable {k}

/-- Conjugation by an invertible matrix. -/
theorem conj_apply (g : GL (Fin 4) k) (x : Matrix (Fin 4) (Fin 4) k) :
    conj k g x = g.val * x * g⁻¹.val :=
  rfl

/-- The unipotent matrices `1 + t Eᵢⱼ` multiply by adding their parameters. -/
theorem transvection_add {i j : Fin 2} (hij : i ≠ j) (s t : k) :
    transvection hij (s + t) = transvection hij s * transvection hij t :=
  Subtype.ext (by
    rw [coe_mul, transvection_coe, transvection_coe, transvection_coe]
    simp [mul_add, add_mul, Matrix.single_add, hij.symm]
    abel)

/-- The inverse of `1 + t Eᵢⱼ` is `1 - t Eᵢⱼ`. -/
theorem transvection_inv {i j : Fin 2} (hij : i ≠ j) (t : k) :
    (transvection hij t)⁻¹ = transvection hij (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← transvection_add, add_neg_cancel, transvection_coeff_zero])

/-- If `g(t) = ∑ tⁿ aₙ` with `a₀ = 1` and `g(t)⁻¹ = g(-t)`, then conjugation by `g(t)` is a polynomial
family with the derivative `ad a₁` at zero. -/
theorem exists_conj_eq (g : k → GL (Fin 4) k) (N : ℕ) (a : ℕ → Matrix (Fin 4) (Fin 4) k)
    (h0 : a 0 = 1) (h : ∀ t, (g t).val = ∑ n ∈ Finset.range (N + 2), t ^ n • a n)
    (hneg : ∀ t, (g t)⁻¹ = g (-t)) :
    ∃ P : Polynomial (Module.End k (Matrix (Fin 4) (Fin 4) k)),
      P.coeff 1 = ad k (Matrix (Fin 4) (Fin 4) k) (a 1) ∧
        ∀ t : k, conj k (g t) = P.sum fun n A => t ^ n • A := by
  obtain ⟨P, hP, hP'⟩ := PolynomialFamily.exists_sum_eq (k := k) (N + 2) a
  obtain ⟨Q, hQ, hQ'⟩ := PolynomialFamily.exists_sum_eq (k := k) (N + 2) fun n => (-1 : k) ^ n • a n
  obtain ⟨R, hR, hR'⟩ := PolynomialFamily.exists_mul_mul_eq (k := k) P Q
    (by rw [hP 0 (by omega), h0]) (by rw [hQ 0 (by omega), h0, pow_zero, one_smul])
  refine ⟨R, LinearMap.ext fun x => ?_, fun t => LinearMap.ext fun x => ?_⟩
  · rw [hR, hP 1 (by omega), hQ 1 (by omega), pow_one, neg_one_smul, mul_neg, ad_apply,
      LieRing.of_associative_ring_bracket, sub_eq_add_neg]
  · rw [hR', conj_apply, hneg, h, h, hP', hQ']
    refine congrArg (_ * x * ·) (Finset.sum_congr rfl fun n _ => ?_)
    rw [smul_smul, ← mul_pow, mul_neg_one]

variable (k) in
/-- The coefficients of the action of `1 + t E₁₂` on the binary cubic forms. -/
def upperCoeff : ℕ → Matrix (Fin 4) (Fin 4) k
  | 0 => 1
  | 1 => deriv (single 0 1 zero_ne_one 1)
  | 2 => !![0, 0, 1, 0; 0, 0, 0, 3; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | _ => 0

variable (k) in
/-- The coefficients of the action of `1 + t E₂₁` on the binary cubic forms. -/
def lowerCoeff : ℕ → Matrix (Fin 4) (Fin 4) k
  | 0 => 1
  | 1 => deriv (single 1 0 one_ne_zero 1)
  | 2 => !![0, 0, 0, 0; 0, 0, 0, 0; 3, 0, 0, 0; 0, 1, 0, 0]
  | 3 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]
  | _ => 0

/-- The action of `1 + t E₁₂` on the binary cubic forms. -/
theorem hom_transvection_upper (t : k) :
    (hom (transvection zero_ne_one t)).val = ∑ n ∈ Finset.range 4, t ^ n • upperCoeff k n := by
  refine Matrix.ext fun i j => ?_
  rw [coe_hom]
  fin_cases i <;> fin_cases j <;>
    simp [form, transvection_coe, Matrix.single, Finset.sum_range_succ, upperCoeff, deriv_apply,
      derivMatrix, mul_comm]

/-- The action of `1 + t E₂₁` on the binary cubic forms. -/
theorem hom_transvection_lower (t : k) :
    (hom (transvection one_ne_zero t)).val = ∑ n ∈ Finset.range 4, t ^ n • lowerCoeff k n := by
  refine Matrix.ext fun i j => ?_
  rw [coe_hom]
  fin_cases i <;> fin_cases j <;>
    simp [form, transvection_coe, Matrix.single, Finset.sum_range_succ, lowerCoeff, deriv_apply,
      derivMatrix, mul_comm]

/-- Conjugation by the action of `1 + t E₁₂` is a polynomial family, with the derivative `ad dϕ(E₁₂)`
at zero. -/
theorem exists_conj_hom_upper_eq : ∃ P : Polynomial (Module.End k (Matrix (Fin 4) (Fin 4) k)),
    P.coeff 1 = ad k (Matrix (Fin 4) (Fin 4) k) (deriv (single 0 1 zero_ne_one 1)) ∧
      ∀ t : k, conj k (hom (transvection zero_ne_one t)) = P.sum fun n A => t ^ n • A :=
  exists_conj_eq (fun t => hom (transvection zero_ne_one t)) 2 (upperCoeff k) rfl
    hom_transvection_upper fun t => by rw [← map_inv, transvection_inv]

/-- Conjugation by the action of `1 + t E₂₁` is a polynomial family, with the derivative `ad dϕ(E₂₁)`
at zero. -/
theorem exists_conj_hom_lower_eq : ∃ P : Polynomial (Module.End k (Matrix (Fin 4) (Fin 4) k)),
    P.coeff 1 = ad k (Matrix (Fin 4) (Fin 4) k) (deriv (single 1 0 one_ne_zero 1)) ∧
      ∀ t : k, conj k (hom (transvection one_ne_zero t)) = P.sum fun n A => t ^ n • A :=
  exists_conj_eq (fun t => hom (transvection one_ne_zero t)) 2 (lowerCoeff k) rfl
    hom_transvection_lower fun t => by rw [← map_inv, transvection_inv]

/-- **In characteristic five, conjugation by the action of `1 + t E₁₂` is no exponential series**
`∑ tⁿ / n! eⁿ`, with however many terms: its coefficient of `t⁶` is not zero. -/
theorem not_exists_conj_hom_eq_sum [Infinite k] [CharP k 5]
    (e : Module.End k (Matrix (Fin 4) (Fin 4) k)) :
    ¬ ∃ N, ∀ t : k, conj k (hom (transvection zero_ne_one t)) =
      ∑ n ∈ Finset.range N, (t ^ n / n.factorial) • e ^ n := by
  rintro ⟨N, hN⟩
  have hsingle (A B : Matrix (Fin 4) (Fin 4) k) :
      (A * Matrix.single 3 0 (1 : k) * B : Matrix (Fin 4) (Fin 4) k) 0 3 = A 0 3 * B 0 3 := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have key : -(Polynomial.X ^ 6 : Polynomial k) = ∑ n ∈ Finset.range N,
      Polynomial.C ((n.factorial : k)⁻¹ * (e ^ n) (Matrix.single 3 0 1) 0 3) * Polynomial.X ^ n := by
    refine Polynomial.funext fun t => ?_
    have h := congrArg (fun f : Module.End k (Matrix (Fin 4) (Fin 4) k) =>
      f (Matrix.single 3 0 1) 0 3) (hN t)
    simp only [LinearMap.sum_apply, Matrix.sum_apply, LinearMap.smul_apply, Matrix.smul_apply,
      conj_apply, ← map_inv, transvection_inv, coe_hom, hsingle] at h
    rw [Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun n _ => ?_))
    · simp [form, transvection_coe]
      ring
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul, div_eq_mul_inv]
      ring
  have h6 := congrArg (fun p : Polynomial k => p.coeff 6) key
  have h0 : ((Nat.factorial 6 : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k 5 _).2 (by decide)
  simp only [Polynomial.coeff_neg, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    h0, _root_.inv_zero, zero_mul, ite_self, neg_eq_zero, one_ne_zero] at h6

end Conjugation

end ComplementaryLemmas.BinaryCubic

end
