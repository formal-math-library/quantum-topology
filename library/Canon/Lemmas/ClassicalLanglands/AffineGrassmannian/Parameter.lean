/-
Relative parameters: Taylor coefficients modulo powers of a parameter.
-/
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Relative parameters

An element `f` of an `R`-algebra `S` is a parameter when it is regular and `R → S ⧸ (f)` is
bijective, as for `t` in `R⟦t⟧` and for a uniformiser of a curve near a rational point after
base change to `R`. Then `S ⧸ (fᵐ)` is free on `1, f, …, fᵐ⁻¹`; no completeness or noetherian
hypothesis is needed.

## Main definitions

* `Algebra.IsParameter`: relative parameters.
* `Algebra.IsParameter.coeffs`, `Algebra.IsParameter.truncation`: Taylor coefficients and Taylor
  polynomials.

## Main results

* `Algebra.IsParameter.projective_quotient`, `Algebra.IsParameter.finite_quotient`: `S ⧸ (fᵐ)`
  is finite projective over `R`.
-/

noncomputable section

namespace Algebra

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A regular element that cuts out a section of `Spec S → Spec R`. -/
structure IsParameter (f : S) : Prop where
  /-- The parameter is regular. -/
  regular : ∀ s, f * s = 0 → s = 0
  /-- Its vanishing locus is the base. -/
  bijective : Function.Bijective (algebraMap R (S ⧸ Ideal.span {f}))

namespace IsParameter

variable {R} {f : S} (hf : IsParameter R f)

/-- The value on the section. -/
def constant : S →ₗ[R] R :=
  (LinearEquiv.ofBijective (Algebra.linearMap R (S ⧸ Ideal.span {f})) hf.bijective).symm ∘ₗ
    (Ideal.Quotient.mkₐ R (Ideal.span {f})).toLinearMap

/-- An element differs from its value on the section by a multiple of the parameter. -/
theorem exists_eq_constant_add (s : S) :
    ∃ q, s = algebraMap R S (hf.constant s) + f * q := by
  have h : Ideal.Quotient.mk (Ideal.span {f}) (algebraMap R S (hf.constant s)) =
      Ideal.Quotient.mk (Ideal.span {f}) s :=
    (LinearEquiv.ofBijective (Algebra.linearMap R (S ⧸ Ideal.span {f})) hf.bijective
      ).apply_symm_apply (Ideal.Quotient.mk (Ideal.span {f}) s)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h.symm)
  exact ⟨q, by rw [mul_comm, hq, add_sub_cancel]⟩

/-- The value on the section of a multiple of the parameter is zero. -/
theorem constant_mul (q : S) : hf.constant (f * q) = 0 := by
  rw [constant, LinearMap.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f))]

/-- The quotient by the parameter of the deviation from the value on the section. -/
def divided : S →ₗ[R] S where
  toFun s := (hf.exists_eq_constant_add s).choose
  map_add' s s' := by
    refine sub_eq_zero.mp (hf.regular _ ?_)
    have h := (hf.exists_eq_constant_add (s + s')).choose_spec
    have e : algebraMap R S (hf.constant (s + s')) =
        algebraMap R S (hf.constant s) + algebraMap R S (hf.constant s') := by
      rw [map_add, map_add]
    linear_combination -h - e + (hf.exists_eq_constant_add s).choose_spec +
      (hf.exists_eq_constant_add s').choose_spec
  map_smul' r s := by
    refine sub_eq_zero.mp (hf.regular _ ?_)
    have h := (hf.exists_eq_constant_add (r • s)).choose_spec
    have e : algebraMap R S (hf.constant (r • s)) =
        algebraMap R S r * algebraMap R S (hf.constant s) := by
      rw [map_smul, smul_eq_mul, map_mul]
    have e' : r • s = algebraMap R S r * s := Algebra.smul_def r s
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def r (hf.exists_eq_constant_add s).choose]
    linear_combination -h - e + e' + algebraMap R S r * (hf.exists_eq_constant_add s).choose_spec

/-- An element is its value on the section plus the parameter times the divided part. -/
theorem constant_add_divided (s : S) :
    algebraMap R S (hf.constant s) + f * hf.divided s = s :=
  (hf.exists_eq_constant_add s).choose_spec.symm

/-- The divided part of a multiple of the parameter. -/
theorem divided_mul (q : S) : hf.divided (f * q) = q := by
  refine sub_eq_zero.mp (hf.regular _ ?_)
  have := hf.constant_add_divided (f * q)
  rw [hf.constant_mul, map_zero, zero_add] at this
  rw [mul_sub, this, sub_self]

/-- The first `m` Taylor coefficients. -/
def coeffs (m : ℕ) : S →ₗ[R] Fin m → R :=
  LinearMap.pi fun j ↦ hf.constant ∘ₗ hf.divided ^ (j : ℕ)

/-- The polynomial in the parameter with given coefficients. -/
def taylor (m : ℕ) (f : S) : (Fin m → R) →ₗ[R] S :=
  ∑ j : Fin m, (LinearMap.proj j).smulRight (f ^ (j : ℕ))

/-- The value of a polynomial in the parameter. -/
theorem taylor_apply (m : ℕ) (c : Fin m → R) : taylor m f c = ∑ j : Fin m, c j • f ^ (j : ℕ) := by
  simp [taylor]

/-- The coefficients of a multiple of the `m`-th power vanish. -/
theorem coeffs_pow_mul {m : ℕ} (q : S) : hf.coeffs m (f ^ m * q) = 0 := by
  have key : ∀ j a : ℕ, j < a → hf.constant ((hf.divided ^ j) (f ^ a * q)) = 0 := by
    intro j
    induction j with
    | zero =>
      intro a ha
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [pow_zero, Module.End.one_apply, pow_succ', mul_assoc, hf.constant_mul]
    | succ j ih =>
      intro a ha
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ, Module.End.mul_apply, pow_succ', mul_assoc, hf.divided_mul]
      exact ih b (by omega)
  exact funext fun j ↦ key j m j.2

/-- The Taylor polynomial of length `m`. -/
def truncation (m : ℕ) : S →ₗ[R] S :=
  taylor m f ∘ₗ hf.coeffs m

/-- An element is congruent to its Taylor polynomial. -/
theorem exists_truncation_add (m : ℕ) (s : S) : ∃ q, s = hf.truncation m s + f ^ m * q := by
  refine ⟨(hf.divided ^ m) s, ?_⟩
  induction m generalizing s with
  | zero => simp [truncation, taylor_apply]
  | succ m ih =>
    conv_lhs => rw [← hf.constant_add_divided s, ih (hf.divided s)]
    simp only [truncation, LinearMap.comp_apply, taylor_apply, Fin.sum_univ_succ, coeffs,
      LinearMap.pi_apply, Fin.val_zero, Fin.val_succ, pow_zero, Module.End.one_apply,
      Algebra.smul_def, mul_one]
    simp only [mul_add, Finset.mul_sum, add_assoc]
    congr 1
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ' f m, mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ' f (j : ℕ)]
    ring

/-- Congruent modulo the `m`-th power means the same Taylor polynomial. -/
theorem truncation_pow_mul {m : ℕ} (q : S) : hf.truncation m (f ^ m * q) = 0 := by
  rw [truncation, LinearMap.comp_apply, hf.coeffs_pow_mul, map_zero]

/-- The Taylor coefficients as a map on the quotient by the `m`-th power. -/
def quotientCoeffs (m : ℕ) : (S ⧸ Ideal.span {f ^ m}) →ₗ[R] Fin m → R :=
  Submodule.liftQ ((Ideal.span {f ^ m}).restrictScalars R) (hf.coeffs m) (fun s hs ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    rw [LinearMap.mem_ker, mul_comm, hf.coeffs_pow_mul]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {f ^ m})).symm.toLinearMap

/-- The Taylor coefficients of a class. -/
theorem quotientCoeffs_mk (m : ℕ) (s : S) :
    hf.quotientCoeffs m (Ideal.Quotient.mk _ s) = hf.coeffs m s :=
  rfl

/-- The coefficients split the quotient by the `m`-th power. -/
theorem mk_taylor_quotientCoeffs (m : ℕ) (x : S ⧸ Ideal.span {f ^ m}) :
    Ideal.Quotient.mk _ (taylor m f (hf.quotientCoeffs m x)) = x := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hf.quotientCoeffs_mk]
  obtain ⟨q, hq⟩ := hf.exists_truncation_add m s
  refine (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨-q, ?_⟩))
  rw [show taylor m f (hf.coeffs m s) = hf.truncation m s from rfl]
  linear_combination hq

include hf

/-- The quotient by a power of a parameter is projective over the base. -/
theorem projective_quotient (m : ℕ) : Module.Projective R (S ⧸ Ideal.span {f ^ m}) :=
  Module.Projective.of_split (hf.quotientCoeffs m)
    ((Ideal.Quotient.mkₐ R (Ideal.span {f ^ m})).toLinearMap ∘ₗ taylor m f)
    (LinearMap.ext (hf.mk_taylor_quotientCoeffs m))

/-- The quotient by a power of a parameter is finite over the base. -/
theorem finite_quotient (m : ℕ) : Module.Finite R (S ⧸ Ideal.span {f ^ m}) :=
  Module.Finite.of_surjective
    ((Ideal.Quotient.mkₐ R (Ideal.span {f ^ m})).toLinearMap ∘ₗ taylor m f)
    fun x ↦ ⟨_, hf.mk_taylor_quotientCoeffs m x⟩

end IsParameter

end Algebra

end
