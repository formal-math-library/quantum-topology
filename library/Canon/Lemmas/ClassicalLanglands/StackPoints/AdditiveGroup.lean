import Canon.Lemmas.Comodule.FunctionalAction
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The additive group is unipotent

The coaction of the additive group on a vector `v` is a polynomial in the coordinate with values in
the representation. Its top coefficient is a fixed vector, in every characteristic.

## Main results

* `HopfPoint.AdditiveGroup.exists_coact_eq_tmul_one`
-/

noncomputable section

open Polynomial TensorProduct

namespace HopfPoint.AdditiveGroup

variable (k : Type) [Field k]

attribute [local instance] bialgebra

/-- The convolution product of two coefficients. -/
theorem mul'_map_lcoeff (i j : ℕ) : LinearMap.mul' k k ∘ₗ TensorProduct.map (lcoeff k i)
    (lcoeff k j) ∘ₗ Coalgebra.comul = ((i + j).choose i : k) • lcoeff k (i + j) := by
  refine Polynomial.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  have h : Coalgebra.comul (R := k) (X ^ n : k[X]) = (X ⊗ₜ 1 + 1 ⊗ₜ X) ^ n := by
    rw [← comul_X]
    exact map_pow (Bialgebra.comulAlgHom k k[X]) X n
  simp only [LinearMap.comp_apply, ← X_pow_eq_monomial, h, add_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← nsmul_eq_mul', map_sum,
    map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply, lcoeff_apply, coeff_X_pow,
    LinearMap.smul_apply, ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h₁ h₂ h₃ h₃ h₃
  · simp [h₃]
  · omega
  · omega
  · rfl
  · omega
  · rfl

/-- **The additive group is unipotent**: every representation other than zero has a fixed vector
other than zero. -/
theorem exists_coact_eq_tmul_one (V : FDComod k k[X]) [Nontrivial V] :
    ∃ v : V, v ≠ 0 ∧ V.coact v = v ⊗ₜ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e : V ⊗[k] k[X] ≃ₗ[k] ℕ →₀ V := TensorProduct.equivFinsuppOfBasisRight (basisMonomials k)
  have he₁ (w : V) (f : k[X]) (n : ℕ) : e (w ⊗ₜ f) n = f.coeff n • w :=
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply _ _ _ _
  have he (w : V) (n : ℕ) : e (V.coact w) n = FDComod.act (lcoeff k n) V w := by
    rw [FDComod.act_apply]
    induction V.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul m a => simp [he₁]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hne : (e (V.coact v)).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    have := V.counit_apply v
    rw [(map_eq_zero_iff e e.injective).1 h, map_zero] at this
    exact hv (by simpa using congrArg (TensorProduct.rid k V) this.symm)
  let N := (e (V.coact v)).support.max' hne
  refine ⟨FDComod.act (lcoeff k N) V v, ?_, e.injective (Finsupp.ext fun n ↦ ?_)⟩
  · rw [← he]
    exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne)
  rw [he, ← LinearMap.comp_apply, FDComod.act_comp_act, mul'_map_lcoeff, FDComod.act_apply,
    LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, ← FDComod.act_apply, ← he, he₁,
    coeff_one]
  split_ifs with hn
  · simp [hn, he]
  · rw [zero_smul, Finsupp.notMem_support_iff.1, smul_zero]
    exact fun h ↦ hn (by have := Finset.le_max' _ _ h; omega)

end HopfPoint.AdditiveGroup
