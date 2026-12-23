/-
The exponential of a locally nilpotent point derivation as a curve of points.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

/-!
# One-parameter unipotent subgroups

A locally nilpotent derivation `D` of an algebra in characteristic zero exponentiates to the
algebra map `f ↦ ∑ (Dⁿ f / n!) Xⁿ` into polynomials. For the invariant derivation of a point
derivation `ξ` of a Hopf algebra, evaluation at the unit gives a polynomial curve of points
`s ↦ exp (s ξ)`, whose Taylor coefficients are the convolution powers of `ξ`.

## Main results

* `Derivation.expPolynomial`: the exponential of a locally nilpotent derivation.
* `HopfAlgebra.expCurve`: the curve of points, and `HopfAlgebra.coeff_expCurve` its coefficients.
-/

noncomputable section

open Polynomial

namespace Derivation

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A] (D : Derivation k A A)

/-- The Leibniz rule for iterates of a derivation. -/
theorem iterate_apply_mul (n : ℕ) (f g : A) :
    D^[n] (f * g) = ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 • (D^[ij.1] f * D^[ij.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] f * D^[j] g) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_add, Finset.sum_add_distrib, smul_eq_mul, mul_comm (D^[_] g)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_)
    rw [n.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm, mul_comm]

end Derivation

namespace Derivation

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] (D : Derivation k A A)
  (hD : ∀ f, ∃ n, D^[n] f = 0)

open scoped Classical in
/-- The exponential series of a locally nilpotent derivation, at one element. -/
def expSum (f : A) : A[X] :=
  ∑ i ∈ Finset.range (Nat.find (hD f)), monomial i ((i.factorial : k)⁻¹ • D^[i] f)

omit [CharZero k] in
/-- The coefficients of the exponential series. -/
theorem coeff_expSum (f : A) (n : ℕ) :
    (D.expSum hD f).coeff n = (n.factorial : k)⁻¹ • D^[n] f := by
  classical
  simp only [expSum, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [hm, add_comm (Nat.find _), Function.iterate_add_apply, Nat.find_spec (hD f),
      iterate_map_zero, smul_zero]

/-- The exponential of a locally nilpotent derivation, as an algebra map to polynomials. -/
def expPolynomial : A →ₐ[k] A[X] :=
  AlgHom.ofLinearMap
    { toFun := D.expSum hD
      map_add' := fun f g => Polynomial.ext fun n => by
        rw [coeff_add, coeff_expSum, coeff_expSum, coeff_expSum, iterate_map_add, smul_add]
      map_smul' := fun c f => Polynomial.ext fun n => by
        rw [RingHom.id_apply, coeff_smul, coeff_expSum, coeff_expSum, smul_comm]
        congr 1
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, D.map_smul,
            Function.iterate_succ_apply'] }
    (Polynomial.ext fun n => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_expSum, coeff_one]
      rcases n with _ | n
      · simp
      · simp [Function.iterate_succ_apply, iterate_map_zero])
    fun f g => Polynomial.ext fun n => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_expSum, coeff_mul, iterate_apply_mul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      subst hij
      rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul k, smul_smul]
      congr 1
      rw [Nat.cast_choose k (Nat.le_add_right i j), Nat.add_sub_cancel_left]
      have hij : ((i + j).factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp

/-- The coefficients of the exponential. -/
theorem coeff_expPolynomial (f : A) (n : ℕ) :
    (D.expPolynomial hD f).coeff n = (n.factorial : k)⁻¹ • D^[n] f :=
  coeff_expSum D hD f n

end Derivation

namespace HopfAlgebra

open WithConv

variable {k : Type*} [Field k] [CharZero k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  (ξ : PointDerivation k H) (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0)

/-- The curve `s ↦ exp (s ξ)` of a point derivation with locally nilpotent invariant derivation,
on functions. -/
def expCurve : H →ₐ[k] k[X] :=
  (mapAlgHom (Bialgebra.counitAlgHom k H)).comp ((invariantDerivation k H ξ).expPolynomial hξ)

omit [CharZero k] in
/-- The iterates of an invariant derivation are the translations by convolution powers. -/
theorem iterate_invariantDerivation (n : ℕ) (f : H) :
    (invariantDerivation k H ξ)^[n] f =
      formTranslate k H (toConv (PointDerivation.toForm k H ξ) ^ n) f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, map_mul, Module.End.mul_apply,
      invariantDerivation_apply]

/-- The Taylor coefficients of `s ↦ exp (s ξ)` are the convolution powers of `ξ`. -/
theorem coeff_expCurve (f : H) (n : ℕ) :
    (expCurve ξ hξ f).coeff n =
      (n.factorial : k)⁻¹ * (toConv (PointDerivation.toForm k H ξ) ^ n).ofConv f := by
  simp only [expCurve, AlgHom.comp_apply, coe_mapAlgHom, coeff_map,
    Derivation.coeff_expPolynomial]
  change Bialgebra.counitAlgHom k H _ = _
  rw [map_smul, Bialgebra.counitAlgHom_apply, iterate_invariantDerivation, counit_formTranslate,
    smul_eq_mul]

/-- The point `exp (s ξ)`. -/
def expPoint (s : k) : H →ₐ[k] k := (Polynomial.aeval s).comp (expCurve ξ hξ)

/-- The value of the point `exp (s ξ)`. -/
theorem expPoint_apply (s : k) (f : H) : expPoint ξ hξ s f = (expCurve ξ hξ f).eval s := by
  simp [expPoint, Polynomial.coe_aeval_eq_eval]

end HopfAlgebra
