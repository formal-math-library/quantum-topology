/-
The tangent vector of a root homomorphism in characteristic zero.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Subgroup
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The tangent vector of a root homomorphism

The derivative at `0` of a root homomorphism `u` for `α` is a point derivation `ξ` of weight `α`.
In characteristic zero `u` is known from `ξ`: a function killed by the convolution powers of `ξ`
vanishes on the curve.

## Main results

* `HopfAlgebra.IsRootHom.exists_tangent`: the vector, its weight and the kernel of the curve.
-/

noncomputable section

open Coalgebra WithConv TensorProduct Polynomial
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {α : X}
  {u : H →ₐ[k] Polynomial k} (hu : IsRootHom (φ : H →ₐ[k] AddMonoidAlgebra k X) α u)

include hu

omit [CharZero k] in
/-- The curve starts at the unit. -/
theorem IsRootHom.coeff_zero (f : H) : (u f).coeff 0 = counit (R := k) f := by
  have h := congrArg (fun g => Points.toAlgHom g f) (hu.rootPoint_zero (R := k))
  simpa [rootPoint, Points.toAlgHom_ofAlgHom, Points.toAlgHom_one_apply,
    Polynomial.coe_aeval_eq_eval, Polynomial.coeff_zero_eq_eval_zero] using h

omit [CharZero k] in
/-- A tangent vector of the curve translates functions to derivatives along the curve. -/
theorem IsRootHom.apply_invariantDerivation [Infinite k] {ξ : PointDerivation k H}
    (hξ : ∀ f, PointDerivation.toForm k H ξ f = (u f).coeff 1) (f : H) :
    u (invariantDerivation k H ξ f) = (u f).derivative := by
  refine Polynomial.funext fun s => ?_
  let C' : H →ₗ[k] k[X] := Algebra.linearMap k k[X] ∘ₗ Polynomial.leval s ∘ₗ u.toLinearMap
  let Q : H ⊗[k] H →ₗ[k] k[X] := LinearMap.mul' k k[X] ∘ₗ TensorProduct.map C' u.toLinearMap
  have hQ : Q (comul f) = taylor s (u f) := by
    refine Polynomial.funext fun t => ?_
    rw [taylor_eval, add_comm t s]
    have h := congrArg (fun g => g.ofConv f)
      ((congrArg Points.toConvForm (hu.rootPoint_add s t)).trans (Points.toConvForm_mul _ _))
    rw [LinearMap.convMul_apply] at h
    have hz : ∀ z, (Q z).eval t = LinearMap.mul' k k (TensorProduct.map
        (rootPoint u s).toConvForm.ofConv (rootPoint u t).toConvForm.ofConv z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, eval_add, hx, hy]
      | tmul a b =>
        simp [Q, C', rootPoint, Points.toConvForm, Points.toAlgHom_ofAlgHom,
          Polynomial.coe_aeval_eq_eval]
    rw [hz, ← h]
    simp [rootPoint, Points.toConvForm, Points.toAlgHom_ofAlgHom, Polynomial.coe_aeval_eq_eval]
  rw [← taylor_coeff_one, ← hQ, invariantDerivation_apply]
  change (u (TensorProduct.rid k H ((PointDerivation.toForm k H ξ).lTensor H (comul f)))).eval s = _
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, eval_add, coeff_add, hx, hy]
  | tmul a b => simp [Q, C', hξ, mul_comm]

omit [CharZero k] in
/-- A tangent vector of the curve has the weight of the root. -/
theorem IsRootHom.lie_torusLie {ξ : PointDerivation k H}
    (hξ : ∀ f, PointDerivation.toForm k H ξ f = (u f).coeff 1) (l : X →+ k) :
    ⁅torusLie φ l, ξ⁆ = l α • ξ := by
  refine PointDerivation.ext fun f => ?_
  rw [PointDerivation.toForm_lie, map_smul, LinearMap.smul_apply, smul_eq_mul, sub_eq_iff_eq_add]
  let A := AddMonoidAlgebra k X
  let z : H →ₗ[k] A := (φ : H →ₐ[k] A).toLinearMap
  have hT : ∀ a, (torusPoint (φ : H →ₐ[k] A) (universalTorusPoint k X)).toAlgHom a =
      Polynomial.C (φ a) := fun a => by
    have e : ∀ p : A, AddMonoidAlgebra.lift k (Polynomial A) X (universalTorusPoint k X) p =
        Polynomial.C p := fun p => by
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | single x c =>
        rw [AddMonoidAlgebra.lift_single, Algebra.smul_def, Polynomial.algebraMap_apply]
        simp only [universalTorusPoint, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_coe, AddMonoidAlgebra.of_apply, toAdd_ofAdd, ← map_mul]
        refine congrArg Polynomial.C ?_
        change algebraMap k (AddMonoidAlgebra k X) c * AddMonoidAlgebra.single x 1 = _
        rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single', mul_one]
    exact e _
  have hX : ∀ (c : A) (p : k[X]), (aeval (Polynomial.C c * Polynomial.X : Polynomial A) p).coeff 1 =
      p.coeff 1 • c := fun c p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq, add_smul]
    | monomial n a =>
      rw [aeval_monomial, mul_pow, ← Polynomial.C_pow, Polynomial.algebraMap_apply, ← mul_assoc,
        ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      rcases eq_or_ne n 1 with rfl | hn
      · simp [Algebra.smul_def]
      · simp [hn, Ne.symm hn]
  have h := congrArg (fun g => (g.ofConv f).coeff 1)
    (congrArg Points.toConvForm (mul_inv_eq_iff_eq_mul.1 hu.2.2))
  simp only [Points.toConvForm_mul, LinearMap.convMul_apply] at h
  have hL : ∀ w : H ⊗[k] H, ((LinearMap.mul' k (Polynomial A) (TensorProduct.map
      (torusPoint (φ : H →ₐ[k] A) (universalTorusPoint k X)).toConvForm.ofConv
      (rootPoint u (Polynomial.X : Polynomial A)).toConvForm.ofConv w)).coeff 1) =
      TensorProduct.rid k A (TensorProduct.map z (PointDerivation.toForm k H ξ) w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, coeff_add, hx, hy]
    | tmul a b =>
      have h1 := hX 1 (u b)
      rw [Polynomial.C_1, one_mul] at h1
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Points.toConvForm,
        AlgHom.toLinearMap_apply, hT, Polynomial.coeff_C_mul, rootPoint, Points.toAlgHom_ofAlgHom,
        AlgHom.comp_apply, h1, TensorProduct.rid_tmul, z, hξ]
      simp
  have hR : ∀ w : H ⊗[k] H, ((LinearMap.mul' k (Polynomial A) (TensorProduct.map
      (rootPoint u (universalTorusPoint k X (ofAdd α) * Polynomial.X)).toConvForm.ofConv
      (torusPoint (φ : H →ₐ[k] A) (universalTorusPoint k X)).toConvForm.ofConv w)).coeff 1) =
      AddMonoidAlgebra.single α 1 *
        TensorProduct.lid k A (TensorProduct.map (PointDerivation.toForm k H ξ) z w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, coeff_add, mul_add, hx, hy]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Points.toConvForm,
        AlgHom.toLinearMap_apply, hT, Polynomial.coeff_mul_C, rootPoint, Points.toAlgHom_ofAlgHom,
        AlgHom.comp_apply, TensorProduct.lid_tmul, z, hξ]
      rw [show universalTorusPoint k X (ofAdd α) = Polynomial.C (AddMonoidAlgebra.single α 1)
        from rfl, hX]
      simp
  rw [hL, hR] at h
  have h' := congrArg (characterForm l) h
  rw [characterForm_mul] at h'
  simp only [AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, characterForm_single,
    one_mul] at h'
  have e1 : ∀ w : H ⊗[k] H, characterForm l (TensorProduct.rid k A
      (TensorProduct.map z (PointDerivation.toForm k H ξ) w)) = LinearMap.mul' k k
      (TensorProduct.map (PointDerivation.toForm k H (torusLie φ l))
        (PointDerivation.toForm k H ξ) w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [z, toForm_torusLie, mul_comm]
  have e2 : ∀ w : H ⊗[k] H, characterForm l (TensorProduct.lid k A
      (TensorProduct.map (PointDerivation.toForm k H ξ) z w)) = LinearMap.mul' k k
      (TensorProduct.map (PointDerivation.toForm k H ξ)
        (PointDerivation.toForm k H (torusLie φ l)) w) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [z, toForm_torusLie]
  have e3 : counit (R := k) (TensorProduct.lid k A
      (TensorProduct.map (PointDerivation.toForm k H ξ) z (comul f))) =
      PointDerivation.toForm k H ξ f := by
    conv_rhs => rw [← LinearMap.id_apply (R := k) f]
    have hw : ∀ w : H ⊗[k] H, counit (R := k) (TensorProduct.lid k A
        (TensorProduct.map (PointDerivation.toForm k H ξ) z w)) = PointDerivation.toForm k H ξ
        (TensorProduct.rid k H ((counit (R := k) (A := H)).lTensor H w)) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp [z, mul_comm]
    rw [hw, Coalgebra.lTensor_counit_comul]
    simp
  rw [e1, e2, e3] at h'
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, h']
  ring

/-- **The tangent vector of a root homomorphism.** -/
theorem IsRootHom.exists_tangent : ∃ ξ : PointDerivation k H,
    (∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ) ∧
      generatedIdeal (k ∙ ξ) ≤ RingHom.ker u := by
  let ξ : PointDerivation k H := PointDerivation.mk (Polynomial.lcoeff k 1 ∘ₗ u.toLinearMap)
    fun a b => by
      simp [Polynomial.mul_coeff_one, hu.coeff_zero]
  have hξ : ∀ f, PointDerivation.toForm k H ξ f = (u f).coeff 1 := fun f => rfl
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  refine ⟨ξ, hu.lie_torusLie hξ, fun f hf => RingHom.mem_ker.2 (Polynomial.ext fun n => ?_)⟩
  have hpow : ∀ m, u ((invariantDerivation k H ξ)^[m] f) = derivative^[m] (u f) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hu.apply_invariantDerivation hξ, ih]
  have h0 := congrArg (fun p => Polynomial.coeff p 0) (hpow n)
  simp only [hu.coeff_zero, iterate_invariantDerivation, counit_formTranslate,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self] at h0
  rw [(mem_generatedIdeal _).1 hf _ (pow_mem (toConv_toForm_mem_generatedDistributions _
    (Submodule.mem_span_singleton_self ξ)) n)] at h0
  rw [Polynomial.coeff_zero]
  simpa [Nat.factorial_ne_zero] using h0.symm

end HopfAlgebra
