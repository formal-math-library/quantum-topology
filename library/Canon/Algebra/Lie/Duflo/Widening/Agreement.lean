import Canon.Algebra.Lie.Duflo
import Mathlib.RingTheory.PowerSeries.Exp


open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace DufloAgreement

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem mkDerivationEquiv_apply_ι (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) :
    SymmetricAlgebra.mkDerivationEquiv f (SymmetricAlgebra.ι R M m) = f m :=
  LinearMap.congr_fun (SymmetricAlgebra.mkDerivationEquiv.symm_apply_apply f) m

theorem diffOp_ι_apply (ξ : Dual R M) (a : SymmetricAlgebra R M) :
    SymmetricAlgebra.diffOp (SymmetricAlgebra.ι R (Dual R M) ξ) a =
      SymmetricAlgebra.mkDerivationEquiv (Algebra.linearMap R _ ∘ₗ ξ) a := by
  show (RingCon.liftₐ _ (TensorAlgebra.lift R _) _ :
      SymmetricAlgebra R (Dual R M) →ₐ[R] Module.End R (SymmetricAlgebra R M))
    ((TensorAlgebra.ι R ξ : TensorAlgebra R (Dual R M)) : SymmetricAlgebra R (Dual R M)) a = _
  simp only [RingCon.liftₐ_mk, TensorAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Derivation.coeFn_coe]

variable {V ι : Type*} [AddCommGroup V] [Module R V]

theorem basis_symmetricAlgebra_apply (b : Basis ι R V) (β : ι →₀ ℕ) :
    b.symmetricAlgebra β = β.prod fun j n => SymmetricAlgebra.ι R V (b j) ^ n := by
  simp only [Module.Basis.symmetricAlgebra, SymmetricAlgebra.equivMvPolynomial,
    MvPolynomial.basisMonomials, Basis.map_apply, AlgEquiv.toLinearEquiv_apply]
  show MvPolynomial.aeval _ (MvPolynomial.monomial _ 1) = _
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]

variable [Fintype ι] [DecidableEq ι]

theorem diffOp_dualBasis_pow_apply_eq_zero (b : Basis ι R V) (i : ι) (β : ι →₀ ℕ) (k : ℕ)
    (hk : β i < k) :
    (SymmetricAlgebra.diffOp (SymmetricAlgebra.ι R (Dual R V) (b.dualBasis i)) ^ k)
      (b.symmetricAlgebra β) = 0 := by
  set D := SymmetricAlgebra.mkDerivationEquiv (R := R) (M := V)
    (Algebra.linearMap R _ ∘ₗ b.dualBasis i) with hDdef
  have hop : SymmetricAlgebra.diffOp (SymmetricAlgebra.ι R (Dual R V) (b.dualBasis i)) =
      (D : Module.End R (SymmetricAlgebra R V)) :=
    LinearMap.ext fun a => diffOp_ι_apply _ a
  have hDι : ∀ j, D (SymmetricAlgebra.ι R V (b j)) = if j = i then 1 else 0 := by
    intro j
    rw [hDdef, mkDerivationEquiv_apply_ι]
    simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
      Basis.dualBasis_apply_self]
    split_ifs <;> simp
  set Q := (β.erase i).prod fun j n => SymmetricAlgebra.ι R V (b j) ^ n with hQdef
  have hQ : D Q = 0 := by
    refine Finset.prod_induction _ (fun x => D x = 0)
      (fun x y hx hy => by rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero])
      (Derivation.map_one_eq_zero _) fun j hj => ?_
    have hji : j ≠ i := by
      rw [Finsupp.support_erase, Finset.mem_erase] at hj
      exact hj.1
    rw [Derivation.leibniz_pow, hDι, if_neg hji, smul_zero, smul_zero]
  have hsplit : b.symmetricAlgebra β = SymmetricAlgebra.ι R V (b i) ^ (β i) * Q := by
    rw [basis_symmetricAlgebra_apply, hQdef]
    exact (Finsupp.mul_prod_erase' β i _ fun _ => pow_zero _).symm
  have key : ∀ n : ℕ,
      ((D : Module.End R (SymmetricAlgebra R V)) ^ (n + 1))
        (SymmetricAlgebra.ι R V (b i) ^ n * Q) = 0 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul, zero_add, pow_one]
      exact hQ
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply]
      have hstep : (D : Module.End R (SymmetricAlgebra R V))
          (SymmetricAlgebra.ι R V (b i) ^ (n + 1) * Q) =
          (n + 1) • (SymmetricAlgebra.ι R V (b i) ^ n * Q) := by
        show D _ = _
        rw [Derivation.leibniz, hQ, Derivation.leibniz_pow, hDι, if_pos rfl,
          Nat.add_sub_cancel, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_one,
          mul_comm Q, smul_mul_assoc]
      rw [hstep, map_nsmul, ih, nsmul_zero]
  rw [hop, hsplit]
  obtain ⟨c, rfl⟩ : ∃ c, k = c + (β i + 1) := ⟨k - (β i + 1), by omega⟩
  rw [pow_add, Module.End.mul_apply, key, map_zero]

end DufloAgreement

theorem LieAlgebra.jSeries_eq_det_sinh_half_div {K L ι : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι] (b : Basis ι K L) :
    ∃ s : PowerSeries K,
      PowerSeries.X * s = PowerSeries.rescale (1 / 2 : K) (PowerSeries.exp K) -
        PowerSeries.rescale (-(1 / 2) : K) (PowerSeries.exp K) ∧
      LieAlgebra.jSeries b = (Matrix.of fun k l α => PowerSeries.coeff α.degree s *
        MvPolynomial.coeff α (((Matrix.of fun k l => ∑ i, MvPolynomial.X i *
          MvPolynomial.C (LieAlgebra.structureConstants b i l k)) ^ α.degree) k l) :
            Matrix ι ι (MvPowerSeries ι K)).det := by
  refine ⟨PowerSeries.mk fun m => if Even m then ((2 : K) ^ m * (m + 1).factorial)⁻¹ else 0,
    ?_, ?_⟩
  · ext n
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, pow_zero, pow_zero, sub_self]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_rescale,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      rcases Nat.even_or_odd n with h | h
      · rw [if_pos h, (h.add_one).neg_pow]
        simp only [one_div, map_inv₀, map_natCast, inv_pow]
        have h2 : (2 : K) ^ (n + 1) = 2 * 2 ^ n := by ring
        have hf : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        rw [h2]
        field_simp
        ring
      · rw [if_neg (Nat.not_even_iff_odd.2 h), (h.add_one).neg_pow, sub_self]
  · dsimp only [LieAlgebra.jSeries]
    refine congrArg Matrix.det (Matrix.ext fun k l => ?_)
    refine MvPowerSeries.ext fun α => ?_
    simp only [PowerSeries.coeff_mk]
