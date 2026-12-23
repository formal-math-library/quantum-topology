import Canon.Algebra.AbelianGroup.Notation
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct

open AddCommGroup

namespace AddCommGroup.Sanity

/-- In `ℤ/4`, `2` is 2-torsion and `1` is not: `₂(ℤ/4) = {0, 2}`, not all of `ℤ/4`. -/
theorem two_mem_twoTorsion_zmod_four_and_one_not_mem :
    (2 : ZMod 4) ∈ ₂(ZMod 4) ∧ (1 : ZMod 4) ∉ ₂(ZMod 4) := by
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff]
  decide

/-- Every element of `ℤ/2` is killed by `2`: `₂(ℤ/2) = ℤ/2`. -/
theorem twoTorsion_zmod_two_eq_top : ₂(ZMod 2) = ⊤ := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, AddSubgroup.mem_top,
    iff_true]
  revert x
  decide

/-- `ℤ` has no 2-torsion: `₂ℤ = 0`. -/
theorem twoTorsion_int_eq_bot : ₂ℤ = ⊥ := by
  ext x
  simp only [AddSubgroup.mem_mk, Submodule.mem_toAddSubmonoid, Submodule.mem_torsionBy_iff,
    Int.zsmul_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, AddSubgroup.mem_bot]

/-- Polynomials in no indeterminates over `A` are the constants: `A ⊗ ℤ[∅] ≅ A`. -/
theorem nonempty_mvPolynomialOver_fin_zero_equiv (A : Type*) [AddCommGroup A] :
    Nonempty (MvPolynomialOver (Fin 0) A ≃ₗ[ℤ] A) :=
  ⟨(LinearEquiv.lTensor A (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toLinearEquiv).trans
    (TensorProduct.rid ℤ A)⟩

/-- Polynomials over the abelian group `ℤ` are the ordinary integer polynomials. -/
theorem nonempty_mvPolynomialOver_int_equiv (σ : Type*) :
    Nonempty (MvPolynomialOver σ ℤ ≃ₗ[ℤ] MvPolynomial σ ℤ) :=
  ⟨TensorProduct.lid ℤ (MvPolynomial σ ℤ)⟩

/-- Over `A = ℤ/2` the polynomial `1 ⊗ X₀` is nonzero: the tensor product over `ℤ` keeps the
2-torsion of the coefficients. -/
theorem one_tmul_X_ne_zero_zmod_two :
    ((1 : ZMod 2) ⊗ₜ[ℤ] MvPolynomial.X 0 : MvPolynomialOver (Fin 1) (ZMod 2)) ≠ 0 := by
  intro h
  have := congrArg ((TensorProduct.rid ℤ (ZMod 2)).toLinearMap ∘ₗ
    (MvPolynomial.lcoeff ℤ (Finsupp.single 0 1)).lTensor (ZMod 2)) h
  simp only [Fin.isValue, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X, ↓reduceIte,
    TensorProduct.rid_tmul, one_smul, map_zero, one_ne_zero] at this

/-- Over `A = ℤ/2` the monomials `1 · X₀` and `1 · X⁰ = 1` are different polynomials: the
exponent is recorded, and the coefficient `1` is not multiplied by a non-unit. -/
theorem monomial_X_ne_monomial_one_zmod_two :
    MvPolynomialOver.monomial (Finsupp.single 0 1) (1 : ZMod 2) ≠
      (MvPolynomialOver.monomial (σ := Fin 1) 0 (1 : ZMod 2)) := by
  have e : ∀ (m : Fin 1 →₀ ℕ) (a : ZMod 2),
      MvPolynomialOver.monomial m a = a ⊗ₜ[ℤ] MvPolynomial.monomial m 1 := fun _ _ => rfl
  intro h
  rw [e, e] at h
  have := congrArg ((TensorProduct.rid ℤ (ZMod 2)).toLinearMap ∘ₗ
    (MvPolynomial.lcoeff ℤ 0).lTensor (ZMod 2)) h
  simp only [Fin.isValue, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial,
    Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, TensorProduct.tmul_zero, map_zero,
    MvPolynomial.monomial_zero', eq_intCast, Int.cast_one, MvPolynomial.coeff_zero_one,
    TensorProduct.rid_tmul, one_smul, zero_ne_one] at this

end AddCommGroup.Sanity
