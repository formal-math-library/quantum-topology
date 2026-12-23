import Canon.AlgebraicGeometry.DModule.Basic
import Canon.RingTheory.WeylAlgebra.Bernstein

noncomputable section

universe v w

namespace WeylRegimeRows

open WeylAlgebra MulOpposite

/-- On the source's regime (`ℚ`, one variable) there is a left `D(1)`-module on which `∂ x²` and
`x² ∂` act differently (`∂ x² - x² ∂ = 2x` is not zero).
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem leftModuleCat_rat_exists_D_mul_X_sq_ne :
    ∃ (M : LeftModuleCat.{0, 0, 0} ℚ (Fin 1)) (m : M),
      (D 0 : WeylAlgebra ℚ (Fin 1)) • (X 0 : WeylAlgebra ℚ (Fin 1)) •
          (X 0 : WeylAlgebra ℚ (Fin 1)) • m ≠
        (X 0 : WeylAlgebra ℚ (Fin 1)) • (X 0 : WeylAlgebra ℚ (Fin 1)) •
          (D 0 : WeylAlgebra ℚ (Fin 1)) • m := by
  have hpX : polynomialAction ℚ (Fin 1) (X 0) = LinearMap.mulLeft ℚ (MvPolynomial.X 0) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hpD : polynomialAction ℚ (Fin 1) (D 0) = (MvPolynomial.pderiv 0).toLinearMap :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨ModuleCat.of (WeylAlgebra ℚ (Fin 1)) (WeylAlgebra ℚ (Fin 1)),
    (1 : WeylAlgebra ℚ (Fin 1)), fun h => ?_⟩
  change (D 0 : WeylAlgebra ℚ (Fin 1)) * (X 0 * (X 0 * 1)) = X 0 * (X 0 * (D 0 * 1)) at h
  have h' := congrArg
    (fun T => MvPolynomial.eval (fun _ => (1 : ℚ)) (polynomialAction ℚ (Fin 1) T 1)) h
  simp only [mul_one, map_mul, Module.End.mul_apply, hpX, hpD, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, Derivation.leibniz, MvPolynomial.pderiv_X_self,
    Derivation.map_one_eq_zero, smul_eq_mul, map_add, MvPolynomial.eval_X, map_zero] at h'
  norm_num at h'

/-- Outside the source's regime (over `ZMod 2`), `∂_i` commutes with `x_i²` in every left
`WeylAlgebra (ZMod 2) ι`-module, for any index type `ι`: `∂_i x_i² - x_i² ∂_i = 2 x_i = 0`.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem leftModuleCat_zmod_two_D_X_X_comm {ι : Type v} (M : LeftModuleCat.{0, v, w} (ZMod 2) ι)
    (i : ι) (m : M) :
    (D i : WeylAlgebra (ZMod 2) ι) • (X i : WeylAlgebra (ZMod 2) ι) •
        (X i : WeylAlgebra (ZMod 2) ι) • m =
      (X i : WeylAlgebra (ZMod 2) ι) • (X i : WeylAlgebra (ZMod 2) ι) •
        (D i : WeylAlgebra (ZMod 2) ι) • m := by
  have h2 : (1 + 1 : WeylAlgebra (ZMod 2) ι) = 0 := by
    have := congrArg (algebraMap (ZMod 2) (WeylAlgebra (ZMod 2) ι))
      (show (1 + 1 : ZMod 2) = 0 by decide)
    rwa [map_add, map_one, map_zero] at this
  have hDX : (D i * X i : WeylAlgebra (ZMod 2) ι) = X i * D i + 1 := by
    simpa only [map_mul, map_add, map_one, X, D] using
      RingQuot.mkAlgHom_rel (ZMod 2) (WeylAlgebra.Rel.DXSelf (R := ZMod 2) i)
  have hc : (D i * X i * X i : WeylAlgebra (ZMod 2) ι) = X i * X i * D i := by
    calc (D i * X i * X i : WeylAlgebra (ZMod 2) ι) = (X i * D i + 1) * X i := by rw [hDX]
      _ = X i * (D i * X i) + X i := by noncomm_ring
      _ = X i * (X i * D i + 1) + X i := by rw [hDX]
      _ = X i * X i * D i + (1 + 1) * X i := by noncomm_ring
      _ = X i * X i * D i := by rw [h2, zero_mul, add_zero]
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, hc]

/-- On the source's regime (`ℚ`, one variable) there is a right `D(1)`-module on which
`(· x²) ∂` and `(· ∂) x²` act differently.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem rightModuleCat_rat_exists_D_mul_X_sq_ne :
    ∃ (M : RightModuleCat.{0, 0, 0} ℚ (Fin 1)) (m : M),
      op (D 0 : WeylAlgebra ℚ (Fin 1)) • op (X 0 : WeylAlgebra ℚ (Fin 1)) •
          op (X 0 : WeylAlgebra ℚ (Fin 1)) • m ≠
        op (X 0 : WeylAlgebra ℚ (Fin 1)) • op (X 0 : WeylAlgebra ℚ (Fin 1)) •
          op (D 0 : WeylAlgebra ℚ (Fin 1)) • m := by
  have hpX : polynomialAction ℚ (Fin 1) (X 0) = LinearMap.mulLeft ℚ (MvPolynomial.X 0) :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hpD : polynomialAction ℚ (Fin 1) (D 0) = (MvPolynomial.pderiv 0).toLinearMap :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  refine ⟨ModuleCat.of (WeylAlgebra ℚ (Fin 1))ᵐᵒᵖ (WeylAlgebra ℚ (Fin 1)),
    (1 : WeylAlgebra ℚ (Fin 1)), fun h => ?_⟩
  change (1 : WeylAlgebra ℚ (Fin 1)) * X 0 * X 0 * D 0 = 1 * D 0 * X 0 * X 0 at h
  have h' := congrArg
    (fun T => MvPolynomial.eval (fun _ => (1 : ℚ)) (polynomialAction ℚ (Fin 1) T 1)) h
  simp only [one_mul, map_mul, Module.End.mul_apply, hpX, hpD, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, Derivation.leibniz, MvPolynomial.pderiv_X_self,
    Derivation.map_one_eq_zero, smul_eq_mul, mul_one, map_add, MvPolynomial.eval_X, map_zero] at h'
  norm_num at h'

/-- Outside the source's regime (over `ZMod 2`), `(· x_i²) ∂_i = (· ∂_i) x_i²` in every right
`WeylAlgebra (ZMod 2) ι`-module, for any index type `ι`.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem rightModuleCat_zmod_two_D_X_X_comm {ι : Type v}
    (M : RightModuleCat.{0, v, w} (ZMod 2) ι) (i : ι) (m : M) :
    op (D i : WeylAlgebra (ZMod 2) ι) • op (X i : WeylAlgebra (ZMod 2) ι) •
        op (X i : WeylAlgebra (ZMod 2) ι) • m =
      op (X i : WeylAlgebra (ZMod 2) ι) • op (X i : WeylAlgebra (ZMod 2) ι) •
        op (D i : WeylAlgebra (ZMod 2) ι) • m := by
  have h2 : (1 + 1 : WeylAlgebra (ZMod 2) ι) = 0 := by
    have := congrArg (algebraMap (ZMod 2) (WeylAlgebra (ZMod 2) ι))
      (show (1 + 1 : ZMod 2) = 0 by decide)
    rwa [map_add, map_one, map_zero] at this
  have hDX : (D i * X i : WeylAlgebra (ZMod 2) ι) = X i * D i + 1 := by
    simpa only [map_mul, map_add, map_one, X, D] using
      RingQuot.mkAlgHom_rel (ZMod 2) (WeylAlgebra.Rel.DXSelf (R := ZMod 2) i)
  have hc : (D i * X i * X i : WeylAlgebra (ZMod 2) ι) = X i * X i * D i := by
    calc (D i * X i * X i : WeylAlgebra (ZMod 2) ι) = (X i * D i + 1) * X i := by rw [hDX]
      _ = X i * (D i * X i) + X i := by noncomm_ring
      _ = X i * (X i * D i + 1) + X i := by rw [hDX]
      _ = X i * X i * D i + (1 + 1) * X i := by noncomm_ring
      _ = X i * X i * D i := by rw [h2, zero_mul, add_zero]
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul, ← op_mul, ← op_mul,
    ← mul_assoc, ← hc, mul_assoc]

/-- On the source's regime (`ℚ`, one variable) the transpose of a right module changes the action
of `∂`: there are `M`, `m` with `∂ · m ≠ m · ∂` in `M^t`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeRightToLeft_rat_exists_ne :
    ∃ (M : ModuleCat.{0} (WeylAlgebra ℚ (Fin 1))ᵐᵒᵖ) (m : M),
      (D 0 : WeylAlgebra ℚ (Fin 1)) • (show (transposeRightToLeft ℚ (Fin 1)).obj M from m) ≠
        op (D 0 : WeylAlgebra ℚ (Fin 1)) • m := by
  have hpD : polynomialAction ℚ (Fin 1) (D 0) = (MvPolynomial.pderiv 0).toLinearMap :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hD : transposeHom ℚ (Fin 1) (D 0) = op (-D 0) := by
    simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  refine ⟨ModuleCat.of (WeylAlgebra ℚ (Fin 1))ᵐᵒᵖ (WeylAlgebra ℚ (Fin 1)),
    (1 : WeylAlgebra ℚ (Fin 1)), fun h => ?_⟩
  change transposeHom ℚ (Fin 1) (D 0) • (1 : WeylAlgebra ℚ (Fin 1)) =
    op (D 0 : WeylAlgebra ℚ (Fin 1)) • (1 : WeylAlgebra ℚ (Fin 1)) at h
  rw [hD, op_smul_eq_mul, op_smul_eq_mul, one_mul, one_mul] at h
  have h' := congrArg
    (fun T => MvPolynomial.eval (fun _ => (1 : ℚ)) (polynomialAction ℚ (Fin 1) T
      (MvPolynomial.X 0))) h
  simp only [map_neg, hpD, LinearMap.neg_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_X_self,
    map_one] at h'
  norm_num at h'

/-- Outside the source's regime (over `ZMod 2`), the transpose of a right module changes no action
of `∂_i`: `∂_i · m = m · ∂_i` in `M^t`, since `-∂_i = ∂_i`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeRightToLeft_zmod_two_smul_D {ι : Type v}
    (M : ModuleCat.{w} (WeylAlgebra (ZMod 2) ι)ᵐᵒᵖ) (i : ι) (m : M) :
    (D i : WeylAlgebra (ZMod 2) ι) • (show (transposeRightToLeft (ZMod 2) ι).obj M from m) =
      op (D i : WeylAlgebra (ZMod 2) ι) • m := by
  have h2 : (1 + 1 : (WeylAlgebra (ZMod 2) ι)ᵐᵒᵖ) = 0 := by
    have := congrArg (algebraMap (ZMod 2) (WeylAlgebra (ZMod 2) ι)ᵐᵒᵖ)
      (show (1 + 1 : ZMod 2) = 0 by decide)
    rwa [map_add, map_one, map_zero] at this
  have hD : transposeHom (ZMod 2) ι (D i) = op (-D i) := by
    simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  change transposeHom (ZMod 2) ι (D i) • m = _
  rw [hD, op_neg, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul, ← one_mul (op (D i)), ← add_mul,
    h2, zero_mul, zero_smul]

/-- On the source's regime (`ℚ`, one variable) the transpose of a left module changes the action
of `∂`: there are `F`, `m` with `m · ∂ ≠ ∂ m` in `F^t`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeLeftToRight_rat_exists_ne :
    ∃ (F : ModuleCat.{0} (WeylAlgebra ℚ (Fin 1))) (m : F),
      op (D 0 : WeylAlgebra ℚ (Fin 1)) • (show (transposeLeftToRight ℚ (Fin 1)).obj F from m) ≠
        (D 0 : WeylAlgebra ℚ (Fin 1)) • m := by
  have hpD : polynomialAction ℚ (Fin 1) (D 0) = (MvPolynomial.pderiv 0).toLinearMap :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hD : transposeHom ℚ (Fin 1) (D 0) = op (-D 0) := by
    simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  refine ⟨ModuleCat.of (WeylAlgebra ℚ (Fin 1)) (WeylAlgebra ℚ (Fin 1)),
    (1 : WeylAlgebra ℚ (Fin 1)), fun h => ?_⟩
  change principalAntiautomorphism ℚ (Fin 1) (op (D 0 : WeylAlgebra ℚ (Fin 1))) *
    (1 : WeylAlgebra ℚ (Fin 1)) = D 0 * 1 at h
  rw [principalAntiautomorphism_apply, unop_op, hD, unop_op, mul_one, mul_one] at h
  have h' := congrArg
    (fun T => MvPolynomial.eval (fun _ => (1 : ℚ)) (polynomialAction ℚ (Fin 1) T
      (MvPolynomial.X 0))) h
  simp only [map_neg, hpD, LinearMap.neg_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_X_self,
    map_one] at h'
  norm_num at h'

/-- Outside the source's regime (over `ZMod 2`), the transpose of a left module changes no action
of `∂_i`: `m · ∂_i = ∂_i m` in `F^t`, since `-∂_i = ∂_i`.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeLeftToRight_zmod_two_smul_D {ι : Type v}
    (F : ModuleCat.{w} (WeylAlgebra (ZMod 2) ι)) (i : ι) (m : F) :
    op (D i : WeylAlgebra (ZMod 2) ι) • (show (transposeLeftToRight (ZMod 2) ι).obj F from m) =
      (D i : WeylAlgebra (ZMod 2) ι) • m := by
  have h2 : (1 + 1 : WeylAlgebra (ZMod 2) ι) = 0 := by
    have := congrArg (algebraMap (ZMod 2) (WeylAlgebra (ZMod 2) ι))
      (show (1 + 1 : ZMod 2) = 0 by decide)
    rwa [map_add, map_one, map_zero] at this
  have hD : transposeHom (ZMod 2) ι (D i) = op (-D i) := by
    simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  change principalAntiautomorphism (ZMod 2) ι (op (D i : WeylAlgebra (ZMod 2) ι)) • m = _
  rw [principalAntiautomorphism_apply, unop_op, hD, unop_op, neg_smul, neg_eq_iff_add_eq_zero,
    ← add_smul, ← one_mul (D i), ← add_mul, h2, zero_mul, zero_smul]

end WeylRegimeRows
