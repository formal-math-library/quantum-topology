/-
The Demazure–Lusztig operators of rank one by their formulas, and modules with more coefficients.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators

/-!
# Operators and modules given by formulas

The two operators of Hecke type in `D_q` are the only elements with the source's formulas, their
denominators cleared, and an extension of the coefficients of a module over the crossed product is
the tensor product with the new coefficients.

## Main results

* `DAHA.RankOne.eq_demazureLusztigOperator_iff`, `DAHA.RankOne.eq_affineHeckeOperator_iff`
* `DAHA.RankOne.deformedThreaded_one_one`: the deformed threaded elements at trivial parameters.
* `DAHA.RankOne.isCoefficientExtension_iff_exists_linearEquiv`
-/

open Skein LaurentPolynomial
open scoped TensorProduct

namespace DAHA.RankOne

section Operators

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

/-- An element given by a fraction of polynomials in `X`, its denominator cleared. -/
theorem eq_fraction_mul_iff (f g : R[T;T⁻¹]) (hg : g ≠ 0) {a x : DifferenceAlgebra R q} :
    x = toDifferenceAlgebra q (evalX q f) * overPolynomial q g hg * a ↔
      toDifferenceAlgebra q (evalX q g) * x = toDifferenceAlgebra q (evalX q f) * a := by
  obtain ⟨h₁, h₂⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q g hg
  have h : toDifferenceAlgebra q (evalX q g) * toDifferenceAlgebra q (evalX q f) =
      toDifferenceAlgebra q (evalX q f) * toDifferenceAlgebra q (evalX q g) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm]
  have h₃ : toDifferenceAlgebra q (evalX q f) * overPolynomial q g hg =
      overPolynomial q g hg * toDifferenceAlgebra q (evalX q f) := by
    rw [← one_mul (toDifferenceAlgebra q (evalX q f) * _), ← h₁, mul_assoc, ← mul_assoc _ _
      (overPolynomial q g hg), h, mul_assoc (toDifferenceAlgebra q (evalX q f)), h₂, mul_one]
  constructor
  · rintro rfl
    rw [h₃, ← mul_assoc, ← mul_assoc, h₂, one_mul]
  · intro hx
    rw [h₃, mul_assoc, ← hx, ← mul_assoc, h₁, one_mul]

/-- `DAHA.RankOne.demazureLusztigOperator q t₃ t₄` is the only element `x` of `D_q` with
`(1 - X²) (x - t₃ s) = (t̄₃ + t̄₄ X) (1 - s)`, where `t̄ = t - t⁻¹`. -/
theorem eq_demazureLusztigOperator_iff {t₃ t₄ : Rˣ} {x : DifferenceAlgebra R q} :
    x = demazureLusztigOperator q t₃ t₄ ↔
      toDifferenceAlgebra q (evalX q (T 0 - T 2)) *
          (x - (t₃ : R) • toDifferenceAlgebra q (s q)) =
        toDifferenceAlgebra q (evalX q (((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1)) *
          (1 - toDifferenceAlgebra q (s q)) := by
  rw [← eq_fraction_mul_iff _ _ T_zero_sub_T_two_ne_zero, sub_eq_iff_eq_add',
    demazureLusztigOperator]

/-- `DAHA.RankOne.affineHeckeOperator q t₁ t₂` is the only element `x` of `D_q` with
`(q⁻¹ X⁻¹ - q X) (t₁ s Y - x) = (q t̄₁ X + t̄₂) (1 - s Y)`, where `t̄ = t - t⁻¹`. -/
theorem eq_affineHeckeOperator_iff {t₁ t₂ : Rˣ} {x : DifferenceAlgebra R q} :
    x = affineHeckeOperator q t₁ t₂ ↔
      toDifferenceAlgebra q (evalX q (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1)) *
          ((t₁ : R) • toDifferenceAlgebra q (s q * Y q) - x) =
        toDifferenceAlgebra q
            (evalX q (((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0)) *
          (1 - toDifferenceAlgebra q (s q * Y q)) := by
  rw [← eq_fraction_mul_iff _ (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1)
    (operatorDenominator_ne_zero q), affineHeckeOperator, eq_sub_iff_add_eq, sub_eq_iff_eq_add',
    eq_comm]

/-- At trivial parameters `DAHA.RankOne.deformedThreaded` is the threaded element of the quantum
torus, cut to the spherical part. -/
theorem deformedThreaded_one_one [Algebra ℚ R] (v : ℤ × ℤ) :
    deformedThreaded q 1 1 v = toDifferenceAlgebra q (symmetrizer q *
      ofTorus q (QuantumTorus.threaded q detForm v : QuantumTorus R q detForm) *
        symmetrizer q) := by
  have hd (a b c : ℤ) : detForm (a, b) (0, c) = a * c :=
    show a * c - b * 0 = a * c by rw [mul_zero, sub_zero]
  let f : Multiplicative ℤ →* DifferenceAlgebra R q :=
    { toFun := fun l => toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, l.toAdd)))
      map_one' := by rw [toAdd_one, Prod.mk_zero_zero, QuantumTorus.e_zero, map_one, map_one]
      map_mul' := fun a b => by
        rw [← map_mul, ← map_mul, QuantumTorus.e_mul_e, hd, zero_mul, zpow_zero, Units.val_one,
          one_smul, Prod.mk_add_mk, zero_add, toAdd_mul] }
  have hY : (deformedY q 1 1 : DifferenceAlgebra R q) = f (Multiplicative.ofAdd 1) := by
    have h : affineHeckeOperator q 1 1 = toDifferenceAlgebra q (s q * Y q) :=
      (eq_affineHeckeOperator_iff.2 (by simp)).symm
    change toDifferenceAlgebra q (s q) * affineHeckeOperator q 1 1 = _
    rw [h, ← map_mul, ← mul_assoc, s_mul_s, one_mul]
    rfl
  have hf (l : ℤ) : ((deformedY q 1 1 ^ l : (DifferenceAlgebra R q)ˣ) : DifferenceAlgebra R q) =
      f (Multiplicative.ofAdd l) :=
    DFunLike.congr_fun (MonoidHom.ext_mint (f := (Units.coeHom _).comp
      (zpowersHom (DifferenceAlgebra R q)ˣ (deformedY q 1 1))) (g := f) (by simpa using hY))
        (Multiplicative.ofAdd l)
  have he (a b : ℤ) : toDifferenceAlgebra q (evalX q (T a : R[T;T⁻¹])) *
      f (Multiplicative.ofAdd b) = ((q ^ (a * b) : Rˣ) : R) •
        toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (a, b))) := by
    change _ * toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, b))) = _
    rw [evalX_T, ← map_mul, ← map_mul, QuantumTorus.e_mul_e, map_smul, map_smul, hd,
      Prod.mk_add_mk, zero_add, add_zero]
  rw [deformedThreaded, hf, hf, he, he, neg_mul_neg, ← smul_add, smul_smul, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul, QuantumTorus.coe_threaded,
    map_mul, map_mul, map_add, map_add]
  rfl

end Operators

/-- `DAHA.RankOne.IsCoefficientExtension q' ψ` says that `N'` is `S ⊗ N` over `R`, on which `X`, `Y`
and `s` act through the second factor, and that `ψ` is the map `x ↦ 1 ⊗ x`. -/
theorem isCoefficientExtension_iff_exists_linearEquiv {R : Type*} [CommRing R] {q : Rˣ}
    {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ} {N N' : Type*}
    [AddCommGroup N] [Module (CrossedProduct R q) N] [Module R N]
    [IsScalarTower R (CrossedProduct R q) N]
    [AddCommGroup N'] [Module (CrossedProduct S q') N'] [Module S N'] [Module R N']
    [IsScalarTower S (CrossedProduct S q') N'] [IsScalarTower R S N'] {ψ : N →ₗ[R] N'} :
    @IsCoefficientExtension R _ q S _ _ q' N N' _ _ _ _ _ _ _ _ _ _ ψ ↔
      algebraMap R S (q : R) = q' ∧
      ∃ e : S ⊗[R] N ≃ₗ[S] N', (∀ x, e (1 ⊗ₜ x) = ψ x) ∧ ∀ r x,
        e (r ⊗ₜ (X q • x)) = X q' • e (r ⊗ₜ x) ∧ e (r ⊗ₜ (Y q • x)) = Y q' • e (r ⊗ₜ x) ∧
          e (r ⊗ₜ (s q • x)) = s q' • e (r ⊗ₜ x) := by
  constructor
  · rintro ⟨hψ, hX, hY, hs, hq⟩
    refine ⟨hq, hψ.equiv, fun x => by rw [hψ.equiv_tmul, one_smul], fun r x => ?_⟩
    simp only [hψ.equiv_tmul, hX, hY, hs, smul_comm r, and_self]
  · rintro ⟨hq, e, he, h⟩
    refine ⟨IsBaseChange.of_equiv e he, fun x => ?_, fun x => ?_, fun x => ?_, hq⟩
    · rw [← he, (h 1 x).1, he]
    · rw [← he, (h 1 x).2.1, he]
    · rw [← he, (h 1 x).2.2, he]

end DAHA.RankOne
