import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Transport of a module to the first infinitesimal neighbourhood

A derivation `D` of an algebra `R` moves the universal point of `R` to a point with values in
`R ⊕ R ε`. Transport of a module over the differential operators along it takes `m` to `m + ε D m`.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.tangent`: the point `R ⊕ R ε`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.along D`: the map of points of a derivation;
* `DerivedGeometry.SmoothCrystals.fibreHom_along`: transport along it.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

namespace ClassicalPoint

variable (k R) in
/-- The point with values in the dual numbers over the algebra. -/
def tangent : ClassicalPoint k R :=
  ⟨.of k (TrivSqZeroExt R R), TrivSqZeroExt.inlAlgHom k R R⟩

/-- The map of points of a derivation. -/
def along (D : Derivation k R R) : universal k R ⟶ tangent k R where
  toAlgHom := (AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k R R).toLinearMap + (TrivSqZeroExt.inrHom R R).restrictScalars k ∘ₗ
      (D : R →ₗ[k] R)) (by simp) fun r s => by
        refine TrivSqZeroExt.ext (by simp) ?_
        simp [mul_comm] : R →ₐ[k] TrivSqZeroExt R R)
  isNilpotent r := ⟨2, by
    change ((TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)) - TrivSqZeroExt.inl r :
      TrivSqZeroExt R R) ^ 2 = 0
    rw [add_sub_cancel_left, sq, TrivSqZeroExt.inr_mul_inr]⟩

variable (k R) in
/-- The element `ε`. -/
def epsilon : (tangent k R).alg :=
  (TrivSqZeroExt.inr 1 : TrivSqZeroExt R R)

/-- The displacement of a derivation. -/
theorem along_toAlgHom_sub (D : Derivation k R R) (r : R) :
    (along D).toAlgHom r - (tangent k R).pt r = D r • epsilon k R := by
  change TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r) - TrivSqZeroExt.inl r =
    (TrivSqZeroExt.inl (D r) * TrivSqZeroExt.inr 1 : TrivSqZeroExt R R)
  rw [add_sub_cancel_left, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

variable (k) in
/-- Multiples of `ε` have square zero. -/
theorem smul_epsilon_sq (r : R) : (r • epsilon k R) ^ 2 = 0 := by
  have h : epsilon k R ^ 2 = 0 := (sq _).trans (TrivSqZeroExt.inr_mul_inr R (1 : R) (1 : R))
  rw [Algebra.smul_def, mul_pow, h, mul_zero]

variable (k R) in
/-- The algebra of the point is of finite type. -/
theorem finiteType_tangent [Algebra.FiniteType k R] :
    Algebra.FiniteType k (tangent k R).alg := by
  classical
  have : Module.Finite R (tangent k R).alg := by
    have key (b : TrivSqZeroExt R R) : b = TrivSqZeroExt.inl b.fst * 1 +
        TrivSqZeroExt.inl b.snd * TrivSqZeroExt.inr 1 := by
      ext <;> simp
    refine ⟨⟨{1, epsilon k R}, eq_top_iff.2 fun (x : TrivSqZeroExt R R) _ => ?_⟩⟩
    have h : (show (tangent k R).alg from x) = x.fst • (1 : (tangent k R).alg) +
        x.snd • epsilon k R := key x
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact Algebra.FiniteType.trans (S := R) inferInstance inferInstance

/-- Elements are known from their multiples by `ε`. -/
theorem eq_of_epsilon_tmul_eq {N : Type*} [AddCommGroup N] [Module R N] {x y : N}
    (h : epsilon k R ⊗ₜ[R] x = epsilon k R ⊗ₜ[R] y) : x = y := by
  have key (r : R) (b : TrivSqZeroExt R R) : (TrivSqZeroExt.inl r * b).snd = r * b.snd := by simp
  let s : (tangent k R).alg →ₗ[R] R :=
    { toFun := fun a => TrivSqZeroExt.snd (show TrivSqZeroExt R R from a)
      map_add' := fun _ _ => rfl
      map_smul' := fun r a => key r a }
  have h' := congrArg (fun c => TensorProduct.lid R N (LinearMap.rTensor N s c)) h
  have hs : s (epsilon k R) = 1 := rfl
  simpa only [LinearMap.rTensor_tmul, hs, TensorProduct.lid_tmul, one_smul] using h'

end ClassicalPoint

attribute [local instance] functionsModule

/-- Multiples of `ε` in the fibre. -/
theorem smul_epsilon_smul_one_tmul {M : ModuleCat.{u} (differentialOperators k R)} (r : R) (m : M) :
    (r • ClassicalPoint.epsilon k R) • ((1 : (ClassicalPoint.tangent k R).alg) ⊗ₜ[R] m) =
      ClassicalPoint.epsilon k R ⊗ₜ[R] ((mulOperator r : differentialOperators k R) • m) := by
  refine (TensorProduct.smul_tmul' _ _ m).trans ?_
  rw [smul_eq_mul, mul_one, TensorProduct.smul_tmul]
  rfl

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- **Transport along a derivation** is the first Taylor polynomial. -/
theorem fibreHom_along (D : Derivation k R R) {P : differentialOperators k R}
    (hP : ∀ r, (P : Module.End k R) r = D r) {N : ModuleCat.{u} (differentialOperators k R)}
    (m : N) :
    fibreHom (ClassicalPoint.along D) (𝟙 N) ((1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R] m) =
      (1 : (ClassicalPoint.tangent k R).alg) ⊗ₜ[R] m +
        ClassicalPoint.epsilon k R ⊗ₜ[R] (P • m) := by
  let one : operators k R R := ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩
  let P' : operators k R R := ⟨P.1, (mem_operators k R R).2 P.2⟩
  let g := (ClassicalPoint.along D).toAlgHom.comp
    (IsScalarTower.toAlgHom k R (ClassicalPoint.universal k R).alg)
  have ht : (1 : (ClassicalPoint.tangent k R).alg) ⊗ₜ[R] one +
      ClassicalPoint.epsilon k R ⊗ₜ[R] P' =
        taylor g (ClassicalPoint.along D).finiteOrder := by
    refine eq_taylor _ _ fun r => ?_
    rw [map_add, LinearMap.add_apply]
    refine (congrArg₂ (· + ·) (contractOn_tmul _ _ _ _ _ _ _)
      (contractOn_tmul _ _ _ _ _ _ _)).trans ?_
    change TrivSqZeroExt.inl r * (1 : TrivSqZeroExt R R) +
      TrivSqZeroExt.inl ((P : Module.End k R) r) * TrivSqZeroExt.inr 1 =
        TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
    rw [hP, mul_one, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  rw [fibreHom_apply, show functionsMap (𝟙 N) = LinearMap.id from rfl, LinearMap.lTensor_id_apply,
    transport_tmul, map_one, one_smul]
  change LinearMap.lTensor _ (actionMap N (mulOperator_smul N) m) (taylor g _) = _
  rw [← ht, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, actionMap_apply,
    actionMap_apply]
  exact congrArg (fun x => (1 : (ClassicalPoint.tangent k R).alg) ⊗ₜ[R] x +
    ClassicalPoint.epsilon k R ⊗ₜ[R] (P • m)) (one_smul _ m)

end DerivedGeometry.SmoothCrystals

end
