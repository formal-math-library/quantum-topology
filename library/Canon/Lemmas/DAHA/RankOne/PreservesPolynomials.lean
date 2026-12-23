/-
The deformed algebra preserves the Laurent polynomials applied to a fixed vector.
-/
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX

/-!
# The polynomial representation of the deformed algebra

Let a vector `v` of a module over the q-difference operators be fixed by `s` and by the shift `Y`,
as the constant `1` of the polynomial representation is. The Demazure–Lusztig operator, though
written with a denominator, sends `f(X) v` to `g(X) v` for a Laurent polynomial `g`, for all
parameters, and so does every element of the deformed algebra.

## Main results

* `DAHA.RankOne.exists_affineHeckeOperator_evalX_smul`
* `DAHA.RankOne.exists_evalX_smul_of_mem_deformedAlgebra`
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The reflection `s Y` on Laurent polynomials: `T n ↦ q ^ (-2 n) T (-n)`. -/
def polynomialReflection : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  (invert (R := R)).toAlgHom.comp (scaleVar (q ^ (-2 : ℤ)))

/-- `s Y` carries a polynomial in `X` across by `polynomialReflection`. -/
theorem reflection_mul_evalX (f : R[T;T⁻¹]) :
    s q * Y q * evalX q f = evalX q (polynomialReflection q f) * (s q * Y q) := by
  have hY : evalX q (scaleVar (q ^ (-2 : ℤ)) f) * Y q = Y q * evalX q f := by
    simpa using! evalX_scaleVar_mul q (0, 1) f
  rw [mul_assoc, ← hY, ← mul_assoc, ← mul_assoc]
  exact congrArg (· * Y q)
    (evalX_invert_mul q (Multiplicative.ofAdd 1) rfl (scaleVar (q ^ (-2 : ℤ)) f)).symm

/-- `q⁻¹ X⁻¹ - q X` divides `f(X)` minus its reflection. -/
theorem denominator_dvd_sub_polynomialReflection (f : R[T;T⁻¹]) :
    (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1) ∣ f - polynomialReflection q f := by
  have hval : ∀ n, polynomialReflection q (T n) = ((q ^ (-2 * n) : Rˣ) : R) • T (-n) := fun n => by
    rw [polynomialReflection, AlgHom.comp_apply, scaleVar_T, map_smul, ← zpow_mul]
    exact congrArg _ (invert_T n)
  have hmul : ∀ f g : R[T;T⁻¹], f * g - polynomialReflection q (f * g) =
      f * (g - polynomialReflection q g) +
        polynomialReflection q g * (f - polynomialReflection q f) := fun f g => by
    rw [map_mul]; ring
  have hC : C ((q⁻¹ : Rˣ) : R) * C (q : R) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  set den := ((q⁻¹ : Rˣ) : R) • (T (-1) : R[T;T⁻¹]) - (q : R) • T 1 with hden
  have hp : den ∣ T 1 - polynomialReflection q (T 1) := by
    refine ⟨-C ((q⁻¹ : Rˣ) : R), ?_⟩
    have hc : q ^ (-2 * (1 : ℤ)) = q⁻¹ * q⁻¹ := by group
    rw [hden, hval, hc, Units.val_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_mul]
    linear_combination (-(T 1 : R[T;T⁻¹])) * hC
  have hn : den ∣ T (-1) - polynomialReflection q (T (-1)) := by
    refine ⟨C (q : R), ?_⟩
    have hc : q ^ (-2 * (-1 : ℤ)) = q * q := by norm_num [zpow_two, pow_two]
    rw [hden, hval, hc, neg_neg, Units.val_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      map_mul]
    linear_combination (-(T (-1) : R[T;T⁻¹])) * hC
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | C_mul_T n a =>
    rw [← smul_eq_C_mul, map_smul, ← smul_sub, smul_eq_C_mul]
    refine Dvd.dvd.mul_left ?_ _
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi =>
      rw [T_add, hmul]
      exact dvd_add (hp.mul_left _) (hi.mul_left _)
    | pred i hi =>
      rw [sub_eq_add_neg (-(i : ℤ)), T_add, hmul]
      exact dvd_add (hn.mul_left _) (hi.mul_left _)

variable [IsDomain R] {q} {N : Type*} [AddCommGroup N] [Module R N]
  [Module (DifferenceAlgebra R q) N] [IsScalarTower R (DifferenceAlgebra R q) N] {v : N}
  (hs : toDifferenceAlgebra q (s q) • v = v) (hY : toDifferenceAlgebra q (Y q) • v = v)
  (t₁ t₂ : Rˣ)

include hs hY

/-- `T₀` sends a Laurent polynomial applied to a vector fixed by `s` and `Y` to another one. -/
theorem exists_affineHeckeOperator_evalX_smul (f : R[T;T⁻¹]) :
    ∃ g, affineHeckeOperator q t₁ t₂ • toDifferenceAlgebra q (evalX q f) • v =
      toDifferenceAlgebra q (evalX q g) • v := by
  obtain ⟨d, hd⟩ := denominator_dvd_sub_polynomialReflection q f
  have h : toDifferenceAlgebra q (s q * Y q) • toDifferenceAlgebra q (evalX q f) • v =
      toDifferenceAlgebra q (evalX q (polynomialReflection q f)) • v := by
    rw [← mul_smul, ← map_mul, reflection_mul_evalX, map_mul, mul_smul, map_mul, mul_smul, hY, hs]
  refine ⟨(t₁ : R) • polynomialReflection q f -
    ((((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0) * d), ?_⟩
  rw [affineHeckeOperator, sub_smul, smul_assoc, h, mul_smul, mul_smul,
      sub_smul (1 : DifferenceAlgebra R q),
    one_smul, h, ← sub_smul, ← map_sub, ← map_sub, hd, map_mul (evalX q), map_mul]
  erw [← mul_smul (overPolynomial q _ _), ← mul_assoc (overPolynomial q _ _),
    (toDifferenceAlgebra_evalX_mul_overPolynomial q _ (operatorDenominator_ne_zero q)).1]
  rw [one_mul, ← mul_smul, ← map_mul, ← map_mul, map_sub, map_smul, map_sub, map_smul]
  exact ((sub_smul _ _ v).trans (congrArg (· - _) (smul_assoc _ _ v))).symm

/-- Every element of the deformed algebra sends a Laurent polynomial applied to a vector fixed by
`s` and `Y` to another one. -/
theorem exists_evalX_smul_of_mem_deformedAlgebra {a : DifferenceAlgebra R q}
    (ha : a ∈ deformedAlgebra q t₁ t₂) (f : R[T;T⁻¹]) :
    ∃ g, a • toDifferenceAlgebra q (evalX q f) • v = toDifferenceAlgebra q (evalX q g) • v := by
  rw [deformedAlgebra_eq_adjoin] at ha
  induction ha using Algebra.adjoin_induction generalizing f with
  | mem a ha =>
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨T 1 * f, by rw [← mul_smul, ← map_mul, map_mul (evalX q), evalX_T, X]⟩
    · exact ⟨T (-1) * f, by rw [← mul_smul, ← map_mul, map_mul (evalX q), evalX_T, Xinv]⟩
    · refine ⟨invert f, ?_⟩
      have h : s q * evalX q f = evalX q (invert f) * s q :=
        (evalX_invert_mul q (Multiplicative.ofAdd 1) rfl f).symm
      rw [← mul_smul, ← map_mul, h, map_mul, mul_smul, hs]
    · exact exists_affineHeckeOperator_evalX_smul hs hY t₁ t₂ f
  | algebraMap r =>
    exact ⟨r • f, by rw [algebraMap_smul, map_smul, map_smul, smul_assoc]⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := ha f
    obtain ⟨g', hg'⟩ := hb f
    exact ⟨g + g', by rw [add_smul, hg, hg', map_add, map_add, add_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := hb f
    obtain ⟨g', hg'⟩ := ha g
    exact ⟨g', by rw [mul_smul, hg, hg']⟩

end DAHA.RankOne

end
