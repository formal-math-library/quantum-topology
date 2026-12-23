/-
The weights of representations of the multiplicative group.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.InducedSpace
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Weights of the multiplicative group

On a representation of the multiplicative group the derivative of the action has integral
eigenvalues.  On smooth modules over the affine algebra of its Lie algebra every scalar occurs.

## Main definitions

* `ComplementaryLemmas.TorusWeights.coordinateTangent`: the tangent vector `T d/dT`.

## Main results

* `ComplementaryLemmas.TorusWeights.exists_int_of_lieAction_eq`: the eigenvalues are integral.
* `ComplementaryLemmas.TorusWeights.exists_isSmooth`: every scalar is an eigenvalue on a smooth module.
-/

universe u

noncomputable section

open WithConv Coalgebra HopfAlgebra LaurentPolynomial LieAlgebra FormalAffineKacMoody
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.TorusWeights

section Weights

variable {k : Type*} [Field k]

/-- The value of a tangent vector of the multiplicative group at `T ^ n`. -/
theorem toForm_T (ξ : PointDerivation k k[T;T⁻¹]) (n : ℤ) :
    PointDerivation.toForm k _ ξ (T n) = n * PointDerivation.toForm k _ ξ (T 1) := by
  let f : ℤ →+ k :=
    { toFun := fun n => PointDerivation.toForm k _ ξ (T n)
      map_zero' := PointDerivation.toForm_one ..
      map_add' := fun m n => by
        rw [T_add, PointDerivation.toForm_mul, counit_T, counit_T]
        ring }
  have h : f n = n • f 1 := by rw [← map_zsmul, smul_eq_mul, mul_one]
  exact h.trans (zsmul_eq_mul ..)

/-- A tangent vector of the multiplicative group translates `T ^ n` to a multiple. -/
theorem formTranslate_T (ξ : PointDerivation k k[T;T⁻¹]) (n : ℤ) :
    formTranslate k k[T;T⁻¹] (toConv (PointDerivation.toForm k _ ξ)) (T n) =
      (n * PointDerivation.toForm k _ ξ (T 1)) • T n := by
  change TensorProduct.rid k _ ((PointDerivation.toForm k _ ξ).lTensor _ (comul (T n))) = _
  rw [comul_T, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, toForm_T]

/-- The eigenvalues of a tangent vector on a representation of the multiplicative group are integral
multiples of its value at the coordinate. -/
theorem exists_int_of_lieAction_eq {V : Type*} [AddCommGroup V] [Module k V]
    (P : RightComodule k k[T;T⁻¹] V) (ξ : PointDerivation k k[T;T⁻¹]) {c : k} {v : V} (hv : v ≠ 0)
    (h : P.lieAction ξ v = c • v) : ∃ n : ℤ, c = n * PointDerivation.toForm k _ ξ (T 1) := by
  by_contra! hc
  let D : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] :=
    formTranslate k k[T;T⁻¹] (toConv (PointDerivation.toForm k _ ξ)) - c • LinearMap.id
  have hT (n : ℤ) : D (T n) = (n * PointDerivation.toForm k _ ξ (T 1) - c) • T n := by
    rw [LinearMap.sub_apply, formTranslate_T, sub_smul]
    rfl
  have hD : Function.Injective D := by
    let b : Module.Basis ℤ k k[T;T⁻¹] := AddMonoidAlgebra.basis ℤ k
    have hb (n : ℤ) : b n = T n := AddMonoidAlgebra.basis_apply ..
    let E : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] :=
      b.constr k fun n => (n * PointDerivation.toForm k _ ξ (T 1) - c)⁻¹ • T n
    have hE (n : ℤ) : E (T n) = (n * PointDerivation.toForm k _ ξ (T 1) - c)⁻¹ • T n := by
      rw [← hb n, Module.Basis.constr_basis, hb]
    have h : E ∘ₗ D = LinearMap.id := b.ext fun n => by
      rw [LinearMap.comp_apply, hb, hT, map_smul, hE, smul_smul,
        mul_inv_cancel₀ (sub_ne_zero.2 (hc n).symm), one_smul, LinearMap.id_apply]
    exact Function.LeftInverse.injective (g := E) (LinearMap.congr_fun h)
  have h1 : D.lTensor V (P.coact v) = 0 := by
    have e := P.coact_convAction (toConv (PointDerivation.toForm k _ ξ)) v
    rw [← RightComodule.lieAction_apply, h, map_smul] at e
    change (_ - c • LinearMap.id : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹]).lTensor V (P.coact v) = 0
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.sub_apply,
      ← e, LinearMap.smul_apply, LinearMap.id_apply, sub_self]
  have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := V) D hD
  exact hv (P.coact_injective ((h2 (h1.trans (map_zero _).symm)).trans (map_zero _).symm))

end Weights

section Smooth

variable (k : Type u) [Field k]

/-- The tangent vector `T d/dT` of the multiplicative group at the unit. -/
def coordinateTangent : PointDerivation k k[T;T⁻¹] :=
  PointDerivation.mk ((AddMonoidAlgebra.basis ℤ k).constr k fun n => (n : k)) fun a b => by
    have h (c : k) (n : ℤ) : (AddMonoidAlgebra.basis ℤ k).constr k (fun n => (n : k)) (C c * T n) =
        c * n := by
      have e : C c * T n = c • AddMonoidAlgebra.basis ℤ k n := by
        rw [← smul_eq_C_mul]
        rfl
      rw [e, map_smul, Module.Basis.constr_basis, smul_eq_mul]
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
    | C_mul_T m a =>
      induction b using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
      | C_mul_T n b =>
        have e : C a * T m * (C b * T n) = C (a * b) * T (m + n) := by
          rw [map_mul, T_add]
          ring
        rw [e, h, h, h, counit_C_mul_T, counit_C_mul_T]
        have hc (c : k) : counit (R := k) c = c := rfl
        rw [hc, hc]
        push_cast
        ring

/-- The value at a power of the coordinate. -/
theorem toForm_coordinateTangent (n : ℤ) :
    PointDerivation.toForm k _ (coordinateTangent k) (T n) = n :=
  (AddMonoidAlgebra.basis ℤ k).constr_basis k _ n

variable {k}

/-- The Lie algebra of the multiplicative group is commutative. -/
theorem lie_eq_zero (ξ η : PointDerivation k k[T;T⁻¹]) : ⁅ξ, η⁆ = 0 := by
  have h (n : ℤ) : PointDerivation.toForm k _ ⁅ξ, η⁆ (T n) = 0 := by
    rw [PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply, comul_T,
      TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact sub_eq_zero.2 (mul_comm _ _)
  refine PointDerivation.ext fun a => ?_
  have e : PointDerivation.toForm k _ ⁅ξ, η⁆ = 0 := (AddMonoidAlgebra.basis ℤ k).ext h
  rw [e, map_zero]

/-- The representation of the Lie algebra of the multiplicative group on a line on which `T d/dT`
acts by `c`. -/
def character (c : k) : PointDerivation k k[T;T⁻¹] →ₗ⁅k⁆ k where
  toLinearMap := c • (PointDerivation.toForm k k[T;T⁻¹]).flip (T 1)
  map_lie' {ξ η} := by
    rw [lie_eq_zero, Ring.lie_def, mul_comm, sub_self]
    exact (c • (PointDerivation.toForm k k[T;T⁻¹]).flip (T 1)).map_zero

/-- Every scalar is an eigenvalue of the constant loop `T d/dT` on a smooth module. -/
theorem exists_isSmooth [CharZero k] (κ : LinearMap.BilinForm k (PointDerivation k k[T;T⁻¹]))
    (hκ : κ.lieInvariant (PointDerivation k k[T;T⁻¹])) (hs : κ.IsSymm) (c : k) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module k N)
      (_ : Module (Enveloping k (PointDerivation k k[T;T⁻¹]) κ hκ hs) N)
      (_ : IsScalarTower k (Enveloping k (PointDerivation k k[T;T⁻¹]) κ hκ hs) N) (v : N),
      IsSmooth k _ κ hκ hs N ∧ v ≠ 0 ∧
        loop k _ κ hκ hs (FormalLoopAlgebra.mode k (coordinateTangent k) 0) • v = c • v := by
  let _ : Module (UniversalEnvelopingAlgebra k (PointDerivation k k[T;T⁻¹])) k :=
    Module.compHom k (UniversalEnvelopingAlgebra.lift k (character c)).toRingHom
  have _ : IsScalarTower k (UniversalEnvelopingAlgebra k (PointDerivation k k[T;T⁻¹])) k :=
    ⟨fun r a x => by
      change UniversalEnvelopingAlgebra.lift k (character c) (r • a) * x = r * (_ * x)
      rw [map_smul, smul_eq_mul, mul_assoc]
      rfl⟩
  have h0 : FormalLoopAlgebra.evalZero k _ (FormalLoopAlgebra.mode k (coordinateTangent k) 0) =
      coordinateTangent k := by
    simp [FormalLoopAlgebra.evalZero, FormalLoopAlgebra.mode]
  have h1 : UniversalEnvelopingAlgebra.ι k (coordinateTangent k) • (1 : k) = c • 1 := by
    change UniversalEnvelopingAlgebra.lift k (character c)
      (UniversalEnvelopingAlgebra.ι k (coordinateTangent k)) * 1 = c * 1
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change c * PointDerivation.toForm k _ (coordinateTangent k) (T 1) * 1 = c * 1
    rw [toForm_coordinateTangent, Int.cast_one, mul_one]
  have h2 := KacMoodyModules.loop_smul_toInduced (κ := κ) (hκ := hκ) (hκs := hs) (V := k)
    (Sugawara.mode_mem_congruence (coordinateTangent k) (by simp : ((0 : ℕ) : ℤ) ≤ 0)) 1
  rw [h0, h1] at h2
  refine ⟨Induced k _ κ hκ hs k, inferInstance, inferInstance, inferInstance, inferInstance,
    KacMoodyModules.toInducedLinear κ hκ hs k 1, KacMoodyModules.isSmooth_induced k,
    fun h => ?_, ?_⟩
  · exact one_ne_zero (KacMoodyModules.toInduced_injective κ hκ hs k (h.trans (map_zero _).symm))
  · exact h2.trans ((KacMoodyModules.toInducedLinear κ hκ hs k).map_smul c 1)

end Smooth

end ComplementaryLemmas.TorusWeights
