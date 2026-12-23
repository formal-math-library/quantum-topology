/-
The Cartan factor of the universal R-matrix of the h-adic quantum group, read as a series over
the tensor square of the enveloping algebra: constant term, counits and inverse.
-/
import Canon.Lemmas.DrinfeldCategory.UhCoproductModH
import Canon.Lemmas.Hadic.Bicharacter
import Canon.Lemmas.Hadic.CounitSeries
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhRMatrixModH

/-!
# The Cartan factor as a series over `U(g) ⊗ U(g)`

Let `ψ` be an isomorphism of the `h`-adic quantum group `QuantumGroup.UhB k C t` onto the algebra
`U(g)[[ℏ]]` of formal series over the enveloping algebra of a Lie algebra `g`.  The completed
tensor square of `ψ`, followed by `Hadic.FormalSeries.tensorSquare`, sends an element of the
completed tensor square of `U_h(𝔤)` to a power series over `U(g) ⊗ U(g)`.  This file reads the
Cartan factors `exp (s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` of the universal R-matrix there, for every
power series `s`:

* `QuantumGroup.UhB.coeff_zero_tensorSquare_cartan`: the constant term is `1`;
* `QuantumGroup.UhB.map_counitAt_tensorSquare_cartan`: when `ψ` carries the counit of `U_h(𝔤)`
  to the counit of `U(g)`, applying the counit of `U(g)` in either tensor factor gives `1`;
* `QuantumGroup.UhB.tensorSquare_cartan_mul_cartan_neg`,
  `QuantumGroup.UhB.tensorSquare_cartan_neg_mul_cartan`: the series of the factors at `s` and
  at `-s` are inverse to each other.

These are the constant-term, counit and unit clauses for the diagonal part `D` in the passage
from the twist package of the R-matrix `R̃ R̊` to that of the R-matrix `D Θ⁻¹`.
-/

open PowerSeries

open scoped TensorProduct

universe u v

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra Hadic

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) {g : Type v} [LieRing g] [LieAlgebra k g]
  (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))

/-- **The constant term of the Cartan factor.**  For an isomorphism `ψ` of `U_h(𝔤)` onto
`U(g)[[ℏ]]` and a power series `s`, the series over `U(g) ⊗ U(g)` of the image under `ψ ⊗̂ ψ` of
the Cartan factor `exp (s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` has constant term `1`. -/
theorem coeff_zero_tensorSquare_cartan (s : k⟦X⟧) :
    PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.cartan k C t s)))) = 1 := by
  let f : completedTensor k (UhB k C t) (UhB k C t) →+*
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
    (constantCoeff (R := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).comp
      ((FormalSeries.toPowerSeries
        (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).toRingHom.comp
      ((FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).toRingHom.comp
        (completedTensorMap k ψ.toAlgHom ψ.toAlgHom).toRingHom))
  have hf : ∀ z, f ((X : k⟦X⟧) • z) = 0 := fun z => by
    change constantCoeff (FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (completedTensorMap k ψ.toAlgHom ψ.toAlgHom ((X : k⟦X⟧) • z)))) = 0
    rw [map_smul]
    exact constantCoeff_tensorSquare_X_smul _
  rw [coeff_zero_eq_constantCoeff_apply]
  exact map_rMatrix_cartan_eq_one k C t f hf s

/-- The completed tensor product of an algebra map `ε` with values in `k⟦X⟧` and an algebra map
`φ` sends the Cartan factor `exp (s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` to `1` when `ε` vanishes on
the generators `H_i`: the exponent goes to `0`. -/
theorem completedTensorMap_cartan_of_apply_H_eq_zero {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    (ε : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (φ : UhB k C t →ₐ[k⟦X⟧] B) (hε : ∀ i, ε (H k C t i) = 0)
    (s : k⟦X⟧) : completedTensorMap k ε φ (rMatrix.cartan k C t s) = 1 := by
  rw [rMatrix.cartan_eq, completedTensorMap_exp_mul_smul]
  have h0 : completedTensorMap k ε φ (rMatrix.cartanExponent k C t) = 0 := by
    rw [rMatrix.cartanExponent, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, completedTensorMap_tmul, hε, zero_tmul, smul_zero]
  rw [h0, smul_zero, Hadic.exp_zero]

/-- The completed tensor product of an algebra map `φ` and an algebra map `ε` with values in
`k⟦X⟧` sends the Cartan factor `exp (s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` to `1` when `ε` vanishes on
the generators `H_j`. -/
theorem completedTensorMap_cartan_of_apply_H_eq_zero' {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    (φ : UhB k C t →ₐ[k⟦X⟧] B) (ε : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (hε : ∀ i, ε (H k C t i) = 0)
    (s : k⟦X⟧) : completedTensorMap k φ ε (rMatrix.cartan k C t s) = 1 := by
  rw [rMatrix.cartan_eq, completedTensorMap_exp_mul_smul]
  have h0 : completedTensorMap k φ ε (rMatrix.cartanExponent k C t) = 0 := by
    rw [rMatrix.cartanExponent, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, completedTensorMap_tmul, hε, tmul_zero, smul_zero]
  rw [h0, smul_zero, Hadic.exp_zero]

/-- **The counits of the Cartan factor.**  Let `ψ` be an isomorphism of `U_h(𝔤)` onto
`U(g)[[ℏ]]` that carries the counit of `U_h(𝔤)` to the counit of `U(g)`, applied to every
coefficient.  For every power series `s`, applying the counit of `U(g)` in the tensor factor
`i` to every coefficient of the series over `U(g) ⊗ U(g)` of the image under `ψ ⊗̂ ψ` of the
Cartan factor `exp (s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` gives `1`: the counit of `U_h(𝔤)` vanishes
on the generators `H_i`. -/
theorem map_counitAt_tensorSquare_cartan
    (hε : ∀ x, PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ x)) = UhB.counit k C t x) (s : k⟦X⟧) (i : Fin 2) :
    PowerSeries.map (counitAt k g i).toRingHom (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.cartan k C t s)))) = 1 := by
  have hε' : ∀ x, ((counit k C t).comp ψ.symm.toAlgHom) x =
      PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
        (FormalSeries.toPowerSeries x) := fun x => by
    have h := hε (ψ.symm x)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hcomp : ((counit k C t).comp ψ.symm.toAlgHom).comp ψ.toAlgHom = counit k C t := by
    ext x
    simp
  have hid : (AlgHom.id k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g))).comp ψ.toAlgHom =
      ψ.toAlgHom := AlgHom.id_comp _
  rw [← FormalSeries.toPowerSeries_map]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [map_counitAt_zero_tensorSquare _ hε', ← AlgHom.comp_apply
        (completedTensorMap k ((counit k C t).comp ψ.symm.toAlgHom) (AlgHom.id k⟦X⟧ _)),
      ← completedTensorMap_comp, hcomp, hid,
      completedTensorMap_cartan_of_apply_H_eq_zero C t _ _ (counit_H k C t) s, map_one, map_one]
  · rw [map_counitAt_one_tensorSquare _ hε', ← AlgHom.comp_apply
        (completedTensorMap k (AlgHom.id k⟦X⟧ _) ((counit k C t).comp ψ.symm.toAlgHom)),
      ← completedTensorMap_comp, hcomp, hid,
      completedTensorMap_cartan_of_apply_H_eq_zero' C t _ _ (counit_H k C t) s, map_one, map_one]

/-- **The Cartan factors at `s` and at `-s` are inverse to each other, on series.**  The series
over `U(g) ⊗ U(g)` of the images under `ψ ⊗̂ ψ` of `exp (s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` and of
`exp (-s ℏ ∑ d_i c_ij d_j H_i ⊗̂ H_j)` have product `1`. -/
theorem tensorSquare_cartan_mul_cartan_neg (s : k⟦X⟧) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.cartan k C t s))) *
      Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.cartan k C t (-s)))) =
      1 := by
  have h : rMatrix.cartan k C t s * rMatrix.cartan k C t (-s) = 1 :=
    exp_mul_exp_of_add_eq_zero k C t _ (add_neg_cancel s)
  rw [← map_mul, ← map_mul, ← map_mul, h, map_one, map_one, map_one]

/-- The series over `U(g) ⊗ U(g)` of the images under `ψ ⊗̂ ψ` of the Cartan factors at `-s`
and at `s` have product `1`. -/
theorem tensorSquare_cartan_neg_mul_cartan (s : k⟦X⟧) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.cartan k C t (-s)))) *
      Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (rMatrix.cartan k C t s))) =
      1 := by
  have h : rMatrix.cartan k C t (-s) * rMatrix.cartan k C t s = 1 :=
    exp_mul_exp_of_add_eq_zero k C t _ (neg_add_cancel s)
  rw [← map_mul, ← map_mul, ← map_mul, h, map_one, map_one, map_one]

end UhB

end QuantumGroup
