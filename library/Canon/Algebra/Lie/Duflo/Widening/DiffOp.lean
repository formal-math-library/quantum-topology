import Canon.Algebra.Lie.Duflo
import Mathlib.Algebra.Ring.Int.Field


namespace DufloWideningDiffOp

open Module

theorem mkDerivationEquiv_apply_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.mkDerivationEquiv f (SymmetricAlgebra.ι R M m) = f m :=
  LinearMap.congr_fun (SymmetricAlgebra.mkDerivationEquiv.symm_apply_apply f) m

theorem diffOp_ι_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (ξ : Dual R M)
    (a : SymmetricAlgebra R M) :
    SymmetricAlgebra.diffOp (SymmetricAlgebra.ι R (Dual R M) ξ) a =
      SymmetricAlgebra.mkDerivationEquiv (Algebra.linearMap R _ ∘ₗ ξ) a := by
  show (RingCon.liftₐ _ (TensorAlgebra.lift R _) _ :
      SymmetricAlgebra R (Dual R M) →ₐ[R] Module.End R (SymmetricAlgebra R M))
    ((TensorAlgebra.ι R ξ : TensorAlgebra R (Dual R M)) : SymmetricAlgebra R (Dual R M)) a = _
  simp only [RingCon.liftₐ_mk, TensorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Derivation.coeFn_coe]

theorem basis_symmetricAlgebra_apply {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Basis ι R V) (β : ι →₀ ℕ) :
    b.symmetricAlgebra β = β.prod fun j n => SymmetricAlgebra.ι R V (b j) ^ n := by
  simp only [Module.Basis.symmetricAlgebra, SymmetricAlgebra.equivMvPolynomial,
    MvPolynomial.basisMonomials, Basis.map_apply, AlgEquiv.toLinearEquiv_apply]
  show MvPolynomial.aeval _ (MvPolynomial.monomial _ 1) = _
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]

theorem diffOp_int_id_sq :
    SymmetricAlgebra.diffOp (SymmetricAlgebra.ι ℤ (Dual ℤ ℤ) LinearMap.id)
      (SymmetricAlgebra.ι ℤ ℤ 1 ^ 2) = (2 : ℤ) • SymmetricAlgebra.ι ℤ ℤ 1 := by
  rw [diffOp_ι_apply, Derivation.leibniz_pow, mkDerivationEquiv_apply_ι]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply,
    map_one, smul_eq_mul, mul_one, Nat.add_one_sub_one, pow_one]
  rw [two_smul, two_smul]

theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

end DufloWideningDiffOp
