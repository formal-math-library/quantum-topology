/-
The nilpotent cone consists of the tangent vectors of one-parameter additive subgroups.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.LinearGroup
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Homomorphisms from the additive group

A homomorphism of affine groups takes the nilpotent cone to the nilpotent cone. In characteristic
zero an element of the nilpotent cone is the tangent vector of its exponential, which is a
homomorphism from the additive group.

## Main results

* `HopfAlgebra.NilpotentTangent.map_mem_nilpotentCone`: the cone is functorial.
* `HopfAlgebra.NilpotentTangent.mem_nilpotentCone_iff_exists_bialgHom`: homomorphisms from the
  additive group.
-/

noncomputable section

open Coalgebra Polynomial TensorProduct WithConv

universe u v

namespace HopfAlgebra.NilpotentTangent

/-- A homomorphism of affine groups takes the nilpotent cone to the nilpotent cone. -/
theorem map_mem_nilpotentCone {k : Type u} [Field k] {H H' : Type v} [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H) {ξ : PointDerivation k H}
    (h : ξ ∈ nilpotentCone k H) : PointDerivation.map φ ξ ∈ nilpotentCone k H' := fun M => by
  have hM := h (FDComod.corestrictObj (φ : H' →ₗc[k] H) M)
  rwa [show PointDerivation.differential (FDComod.corestrictObj (φ : H' →ₗc[k] H) M) ξ =
    PointDerivation.differential M (PointDerivation.map φ ξ) from
      FDComod.act_corestrictObj (φ : H' →ₗc[k] H) _ M] at hM

variable {k : Type} [Field k]

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

/-- The counit of the additive group is the value at zero. -/
theorem counit_eq_coeff_zero (p : k[X]) : counit (R := k) p = p.coeff 0 :=
  (coeff_zero_eq_aeval_zero p).symm

variable (k) in
/-- The tangent vector of the additive group that takes the coordinate to `1`. -/
def additiveTangent : PointDerivation k k[X] :=
  PointDerivation.mk (lcoeff k 1) fun p q => by
    simp [counit_eq_coeff_zero, mul_coeff_one]

/-- The tangent vector of the additive group lies in its nilpotent cone. -/
theorem additiveTangent_mem_nilpotentCone : additiveTangent k ∈ nilpotentCone k k[X] := by
  have h : invariantDerivation k k[X] (additiveTangent k) = derivative' := derivation_ext <| by
    change TensorProduct.rid k k[X] ((lcoeff k 1).lTensor k[X] (comul (R := k) X)) = _
    simp [HopfPoint.AdditiveGroup.comul_X, coeff_one]
  refine mem_nilpotentCone_iff_functions.2 fun p => ⟨p.natDegree + 1, ?_⟩
  rw [h]
  exact iterate_derivative_eq_zero (Nat.lt_succ_self _)

/-- The coefficients of a tensor of polynomials. -/
def tensorCoeff (i j : ℕ) : k[X] ⊗[k] k[X] →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map (lcoeff k i) (lcoeff k j)

/-- A tensor of polynomials is determined by its coefficients. -/
theorem ext_tensorCoeff {z w : k[X] ⊗[k] k[X]} (h : ∀ i j, tensorCoeff i j z = tensorCoeff i j w) :
    z = w := by
  let b := (basisMonomials k).tensorProduct (basisMonomials k)
  have hb (z) (i j) : b.repr z (i, j) = tensorCoeff i j z := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    | tmul p q =>
      simp only [b, tensorCoeff, Module.Basis.tensorProduct_repr_tmul_apply]
      exact mul_comm _ _
  exact b.ext_elem fun ij => (hb z _ _).trans ((h _ _).trans (hb w _ _).symm)

/-- The coefficients of the comultiplication of the additive group. -/
theorem tensorCoeff_comul (i j : ℕ) (p : k[X]) :
    tensorCoeff i j (comul (R := k) p) = (i + j).choose i * p.coeff (i + j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, coeff_add, mul_add]
  | monomial n a =>
    have h (m : ℕ × ℕ) : tensorCoeff i j ((X ⊗ₜ 1) ^ m.1 * (1 ⊗ₜ X) ^ m.2) =
        if m = (i, j) then (1 : k) else 0 := by
      simp [tensorCoeff, coeff_X_pow, Prod.ext_iff, eq_comm, ← ite_and, and_comm]
    rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, map_smul,
      monomial_one_right_eq_X_pow, Bialgebra.comul_pow, HopfPoint.AdditiveGroup.comul_X,
      (Commute.all _ _).add_pow', map_sum]
    simp only [map_nsmul, h, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hn : i + j = n <;> simp [coeff_X_pow, hn, mul_comm]

/-- **In characteristic zero the nilpotent cone consists of the tangent vectors of homomorphisms
from the additive group.** -/
theorem mem_nilpotentCone_iff_exists_bialgHom [CharZero k] {H : Type} [CommRing H]
    [HopfAlgebra k H] {ξ : PointDerivation k H} :
    ξ ∈ nilpotentCone k H ↔ ∃ ψ : H →ₐc[k] k[X],
      ∀ f, PointDerivation.toForm k H ξ f = (ψ f).coeff 1 := by
  refine ⟨fun h => ?_, fun ⟨ψ, hψ⟩ => ?_⟩
  · have hξ := mem_nilpotentCone_iff_functions.1 h
    refine ⟨BialgHom.ofAlgHom (expCurve ξ hξ) (AlgHom.ext fun f => ?_) (AlgHom.ext fun f =>
      ext_tensorCoeff fun i j => ?_), fun f => ?_⟩
    · refine (counit_eq_coeff_zero _).trans ((coeff_expCurve ξ hξ f 0).trans ?_)
      simp
    · have hc (i) : lcoeff k i ∘ₗ (expCurve ξ hξ).toLinearMap =
          ((i.factorial : k)⁻¹ • toConv (PointDerivation.toForm k H ξ) ^ i).ofConv :=
        LinearMap.ext fun f => coeff_expCurve ξ hξ f i
      refine Eq.trans (b := ((toConv (lcoeff k i ∘ₗ (expCurve ξ hξ).toLinearMap) *
        toConv (lcoeff k j ∘ₗ (expCurve ξ hξ).toLinearMap)).ofConv f)) ?_ ?_
      · rw [LinearMap.convMul_apply, TensorProduct.map_comp]
        rfl
      · rw [hc, hc, toConv_ofConv, toConv_ofConv, smul_mul_smul_comm, ← pow_add]
        refine Eq.trans ?_ ((tensorCoeff_comul i j _).trans
          (congrArg _ (coeff_expCurve ξ hξ f (i + j)))).symm
        have hi : (i.factorial : k) ≠ 0 := mod_cast i.factorial_ne_zero
        have hj : (j.factorial : k) ≠ 0 := mod_cast j.factorial_ne_zero
        have hij : ((i + j).choose j : k) ≠ 0 := mod_cast (Nat.choose_pos (by omega)).ne'
        change (i.factorial : k)⁻¹ * (j.factorial : k)⁻¹ *
          (toConv (PointDerivation.toForm k H ξ) ^ (i + j)).ofConv f = _
        rw [← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.choose_symm_add]
        push_cast
        field_simp
    · exact Eq.symm <| (coeff_expCurve ξ hξ f 1).trans (by simp)
  · rw [show ξ = PointDerivation.map ψ (additiveTangent k) from PointDerivation.ext hψ]
    exact map_mem_nilpotentCone ψ additiveTangent_mem_nilpotentCone

end HopfAlgebra.NilpotentTangent
