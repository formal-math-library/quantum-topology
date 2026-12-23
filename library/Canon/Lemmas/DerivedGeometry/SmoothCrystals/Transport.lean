import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Operators

/-!
# Transport of a D-module between infinitesimally close points

Let `R` be a `k`-algebra with finite projective principal parts, `A` and `B` algebras over `R` and
`φ : B → A` a `k`-algebra map which need not respect the maps from `R`, its composite with the one
to `B` being a differential operator of finite order with respect to the one to `A`; this holds
when the two composites differ by an ideal with a vanishing power. A module `M` over the
differential operators of `R` then gives a `φ`-semilinear map `B ⊗ M → A ⊗ M`. These maps are
natural in `M`, compose strictly and are the transition maps of the crystal of `M`.

## Main results

* `exists_taylor`: the element of `A ⊗ D` of a map of finite order.
* `transport`: the semilinear map; `transport_transport`: composition; `transport_refl`: identity.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
variable {B : Type*} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

/-- A map whose differences with the structure map generate an ideal with a vanishing power is an
operator of finite order. -/
theorem toLinearMap_mem_operators (g : R →ₐ[k] A) {n : ℕ}
    (h : Ideal.span (Set.range fun r => g r - algebraMap R A r) ^ (n + 1) = ⊥) :
    g.toLinearMap ∈ operators k R A := by
  refine operatorsLE_le k R A n ?_
  rw [← (restrictSecond_bijOn n).2]
  exact ⟨(PrincipalParts.liftAlgebra g h).toLinearMap, LinearMap.ext fun r => by simp⟩

/-- The structure map has finite order. -/
theorem algebraMap_mem_operators :
    (IsScalarTower.toAlgHom k R A).toLinearMap ∈ operators k R A :=
  (mem_operators k R A).2 ⟨0, fun a m => by simp [Algebra.smul_def]⟩

variable (k R) in
/-- The differential operator of an element of the operators of finite order. -/
def toDifferentialOperator : operators k R R →+ differentialOperators k R where
  toFun P := ⟨P.1, (mem_operators k R R).1 P.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of the differential operator of `P`. -/
@[simp]
theorem toDifferentialOperator_apply (P : operators k R R) (r : R) :
    (toDifferentialOperator k R P : Module.End k R) r = P.1 r :=
  rfl

/-- Scalars of `R` go to multiplication operators on the left. -/
theorem toDifferentialOperator_smul (a : R) (P : operators k R R) :
    toDifferentialOperator k R (a • P) = mulOperator a * toDifferentialOperator k R P :=
  rfl

variable (k R) in
/-- Composition on the right with a differential operator. -/
def composeRight (Q : differentialOperators k R) : operators k R R →ₗ[R] operators k R R where
  toFun P := ⟨(P.1 : Module.End k R) * Q.1, (mem_operators k R R).2
    (mul_mem ((mem_operators k R R).1 P.2 : (P.1 : Module.End k R) ∈ differentialOperators k R)
      Q.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `composeRight` composes. -/
theorem toDifferentialOperator_composeRight (Q : differentialOperators k R)
    (P : operators k R R) :
    toDifferentialOperator k R (composeRight k R Q P) = toDifferentialOperator k R P * Q :=
  rfl

/-- Contraction after composition on the right evaluates at the image under the operator. -/
theorem contract_lTensor_composeRight (Q : differentialOperators k R)
    (x : A ⊗[R] operators k R R) (r : R) :
    contract k R A (LinearMap.lTensor A (composeRight k R Q) x) r =
      contract k R A x ((Q : Module.End k R) r) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul c P => rfl

/-- Contraction is linear over the values. -/
theorem contract_smul (a : A) (x : A ⊗[R] operators k R R) (r : R) :
    contract k R A (a • x) r = a * contract k R A x r := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul c P => simp [TensorProduct.smul_tmul']

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- A map of finite order comes from exactly one element of `A ⊗ D`. -/
theorem exists_taylor (g : R →ₐ[k] A) (hg : g.toLinearMap ∈ operators k R A) :
    ∃ t : A ⊗[R] operators k R R, ∀ r, contract k R A t r = g r := by
  rw [← (contract_bijective k R A).2] at hg
  obtain ⟨t, ht⟩ := hg
  exact ⟨t, fun r => DFunLike.congr_fun ht r⟩

/-- The Taylor element of a map of finite order. -/
def taylor (g : R →ₐ[k] A) (hg : g.toLinearMap ∈ operators k R A) : A ⊗[R] operators k R R :=
  (exists_taylor g hg).choose

/-- The Taylor element contracts to the map. -/
@[simp]
theorem contract_taylor (g : R →ₐ[k] A) (hg : g.toLinearMap ∈ operators k R A) (r : R) :
    contract k R A (taylor g hg) r = g r :=
  (exists_taylor g hg).choose_spec r

/-- An element of `A ⊗ D` contracting to a map is its Taylor element. -/
theorem eq_taylor (g : R →ₐ[k] A) (hg : g.toLinearMap ∈ operators k R A)
    {x : A ⊗[R] operators k R R} (hx : ∀ r, contract k R A x r = g r) : x = taylor g hg :=
  (contract_bijective k R A).1 (LinearMap.ext fun r => by rw [hx, contract_taylor])

variable (M : Type*) [AddCommGroup M] [Module R M] [Module (differentialOperators k R) M]
  (hM : ∀ (r : R) (m : M), (mulOperator r : differentialOperators k R) • m = r • m)

/-- The orbit map of an element of a D-module. -/
def actionMap (m : M) : operators k R R →ₗ[R] M where
  toFun P := toDifferentialOperator k R P • m
  map_add' P Q := by rw [map_add, add_smul]
  map_smul' a P := by
    rw [toDifferentialOperator_smul, mul_smul, hM]
    rfl

omit [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The orbit map evaluates the action. -/
@[simp]
theorem actionMap_apply (m : M) (P : operators k R R) :
    actionMap M hM m P = toDifferentialOperator k R P • m :=
  rfl

omit [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The orbit map of a translate. -/
theorem actionMap_smul (Q : differentialOperators k R) (m : M) :
    actionMap M hM (Q • m) = (actionMap M hM m).comp (composeRight k R Q) :=
  LinearMap.ext fun P => by
    rw [LinearMap.comp_apply, actionMap_apply, actionMap_apply,
      toDifferentialOperator_composeRight, mul_smul]

/-- The image of `m` under transport along a map of finite order. -/
def transportSection (g : R →ₐ[k] A) (hg : g.toLinearMap ∈ operators k R A) : M →+ A ⊗[R] M where
  toFun m := LinearMap.lTensor A (actionMap M hM m) (taylor g hg)
  map_zero' := by
    rw [show actionMap M hM 0 = 0 from LinearMap.ext fun P => smul_zero _, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  map_add' m m' := by
    rw [show actionMap M hM (m + m') = actionMap M hM m + actionMap M hM m' from
      LinearMap.ext fun P => smul_add _ m m', LinearMap.lTensor_add, LinearMap.add_apply]

/-- Transport along `g` is semilinear along `g`. -/
theorem transportSection_smul (g : R →ₐ[k] A) (hg : g.toLinearMap ∈ operators k R A)
    (r : R) (m : M) :
    transportSection M hM g hg (r • m) = g r • transportSection M hM g hg m := by
  have h : LinearMap.lTensor A (composeRight k R (mulOperator r)) (taylor g hg) =
      g r • taylor g hg := by
    refine (contract_bijective k R A).1 (LinearMap.ext fun s => ?_)
    rw [contract_lTensor_composeRight, contract_taylor, contract_smul, contract_taylor,
      mulOperator_apply, map_mul]
  change LinearMap.lTensor A (actionMap M hM (r • m)) (taylor g hg) =
    g r • LinearMap.lTensor A (actionMap M hM m) (taylor g hg)
  rw [← hM, actionMap_smul, LinearMap.lTensor_comp_apply, h,
    ← LinearMap.baseChange_eq_ltensor, map_smul]

/-- The map `c ⊗ m ↦ φ c • σ m` from `B ⊗ M` to `A ⊗ M`, as an additive map. -/
def transportAddHom (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A) :
    B ⊗[R] M →+ A ⊗[R] M :=
  TensorProduct.liftAddHom
    { toFun := fun b =>
        (DistribSMul.toAddMonoidHom (A ⊗[R] M) (φ b)).comp (transportSection M hM _ hφ)
      map_zero' := by ext m; simp
      map_add' := fun b b' => by ext m; simp [add_smul] }
    fun r b m => by
      change φ (r • b) • transportSection M hM _ hφ m = φ b • transportSection M hM _ hφ (r • m)
      rw [transportSection_smul, smul_smul, Algebra.smul_def, map_mul, mul_comm (φ b)]
      rfl

/-- Transport of a D-module along `φ`: the `φ`-semilinear map `B ⊗ M → A ⊗ M`. -/
def transport (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A) :
    B ⊗[R] M →ₛₗ[φ.toRingHom] A ⊗[R] M where
  toFun := transportAddHom M hM φ hφ
  map_add' := map_add _
  map_smul' b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | tmul c m =>
      change φ (b * c) • transportSection M hM _ hφ m =
        φ b • (φ c • transportSection M hM _ hφ m)
      rw [map_mul, mul_smul]

/-- Transport on pure tensors. -/
@[simp]
theorem transport_tmul (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A) (b : B) (m : M) :
    transport M hM φ hφ (b ⊗ₜ[R] m) = φ b • transportSection M hM _ hφ m :=
  rfl

/-- Transport of an orbit is the orbit of an element contracting to the composite. -/
theorem exists_transport_lTensor_actionMap (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A) (m : M)
    (x : B ⊗[R] operators k R R) :
    ∃ y : A ⊗[R] operators k R R, (∀ r, contract k R A y r = φ (contract k R B x r)) ∧
      transport M hM φ hφ (LinearMap.lTensor B (actionMap M hM m) x) =
        LinearMap.lTensor A (actionMap M hM m) y := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, fun r => by simp, by rw [map_zero, LinearMap.map_zero, map_zero]⟩
  | add x x' hx hx' =>
    obtain ⟨y, hy, hy'⟩ := hx
    obtain ⟨z, hz, hz'⟩ := hx'
    exact ⟨y + z, fun r => by simp only [map_add, LinearMap.add_apply, hy, hz],
      by simp only [map_add, hy', hz']⟩
  | tmul b Q =>
    refine ⟨φ b • LinearMap.lTensor A (composeRight k R (toDifferentialOperator k R Q))
      (taylor _ hφ), fun r => ?_, ?_⟩
    · rw [contract_smul, contract_lTensor_composeRight, contract_taylor]
      simp [Algebra.smul_def, mul_comm]
    · rw [LinearMap.lTensor_tmul, transport_tmul, ← LinearMap.baseChange_eq_ltensor,
        map_smul, LinearMap.baseChange_eq_ltensor, ← LinearMap.lTensor_comp_apply,
        ← actionMap_smul]
      rfl

variable {C : Type*} [CommRing C] [Algebra k C] [Algebra R C] [IsScalarTower k R C]

/-- A composite of maps of finite order has finite order. -/
theorem comp_mem_operators (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (g : R →ₐ[k] B) (hg : g.toLinearMap ∈ operators k R B) :
    (φ.comp g).toLinearMap ∈ operators k R A := by
  rw [← (contract_bijective k R B).2] at hg
  obtain ⟨x, hx⟩ := hg
  have hz : ∀ z : B ⊗[R] operators k R R, ∃ y : A ⊗[R] operators k R R,
      ∀ r, contract k R A y r = φ (contract k R B z r) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, fun r => by simp⟩
    | add u v hu hv =>
      obtain ⟨y, hy⟩ := hu
      obtain ⟨y', hy'⟩ := hv
      exact ⟨y + y', fun r => by simp only [map_add, LinearMap.add_apply, hy, hy']⟩
    | tmul b Q =>
      exact ⟨φ b • LinearMap.lTensor A (composeRight k R (toDifferentialOperator k R Q))
        (taylor _ hφ), fun r => by
          rw [contract_smul, contract_lTensor_composeRight, contract_taylor]
          simp [Algebra.smul_def, mul_comm]⟩
  obtain ⟨y, hy⟩ := hz x
  rw [← (contract_bijective k R A).2]
  exact ⟨y, LinearMap.ext fun r => (hy r).trans (congrArg φ (DFunLike.congr_fun hx r))⟩

/-- Transports compose. -/
theorem transport_transport (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (ψ : C →ₐ[k] B)
    (hψ : (ψ.comp (IsScalarTower.toAlgHom k R C)).toLinearMap ∈ operators k R B)
    (hφψ : ((φ.comp ψ).comp (IsScalarTower.toAlgHom k R C)).toLinearMap ∈ operators k R A)
    (x : C ⊗[R] M) :
    transport M hM φ hφ (transport M hM ψ hψ x) = transport M hM (φ.comp ψ) hφψ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul c m =>
    obtain ⟨y, hy, hy'⟩ := exists_transport_lTensor_actionMap M hM φ hφ m
      (taylor (ψ.comp (IsScalarTower.toAlgHom k R C)) hψ)
    have hty : y = taylor ((φ.comp ψ).comp (IsScalarTower.toAlgHom k R C)) hφψ :=
      eq_taylor _ hφψ fun r => by
        rw [hy, contract_taylor]
        rfl
    rw [transport_tmul, map_smulₛₗ, transport_tmul]
    change φ (ψ c) • transport M hM φ hφ (LinearMap.lTensor B (actionMap M hM m) (taylor _ hψ)) = _
    rw [hy', hty]
    rfl

/-- The identity transports by the identity. -/
theorem transport_refl
    (h : ((AlgHom.id k A).comp (IsScalarTower.toAlgHom k R A)).toLinearMap ∈ operators k R A)
    (x : A ⊗[R] M) : transport M hM (AlgHom.id k A) h x = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero]
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul a m =>
    let one : operators k R R := ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩
    have ht : (1 : A) ⊗ₜ[R] one =
        taylor ((AlgHom.id k A).comp (IsScalarTower.toAlgHom k R A)) h :=
      eq_taylor _ h fun r => (Algebra.algebraMap_eq_smul_one r).symm
    have hone : toDifferentialOperator k R one = 1 := rfl
    rw [transport_tmul]
    change a • LinearMap.lTensor A (actionMap M hM m) (taylor _ h) = _
    rw [← ht, LinearMap.lTensor_tmul, actionMap_apply, hone, one_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Transport only depends on the map. -/
theorem transport_congr {φ φ' : B →ₐ[k] A} (h : φ = φ')
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (hφ' : (φ'.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (x : B ⊗[R] M) : transport M hM φ hφ x = transport M hM φ' hφ' x := by
  subst h
  rfl

/-- Transport along an isomorphism whose inverse also has finite order is bijective. -/
theorem transport_bijective (φ : B ≃ₐ[k] A)
    (hφ : (φ.toAlgHom.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (hφ' : (φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom k R A)).toLinearMap ∈ operators k R B) :
    Function.Bijective (transport M hM φ.toAlgHom hφ) := by
  have h₁ : φ.symm.toAlgHom.comp φ.toAlgHom = AlgHom.id k B := AlgHom.ext φ.symm_apply_apply
  have h₂ : φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id k A := AlgHom.ext φ.apply_symm_apply
  refine Function.bijective_iff_has_inverse.2
    ⟨transport M hM φ.symm.toAlgHom hφ', fun x => ?_, fun x => ?_⟩
  · rw [transport_transport M hM _ hφ' _ hφ (by rw [h₁]; exact algebraMap_mem_operators),
      transport_congr M hM h₁ _ algebraMap_mem_operators]
    exact transport_refl M hM (A := B) algebraMap_mem_operators x
  · rw [transport_transport M hM _ hφ _ hφ' (by rw [h₂]; exact algebraMap_mem_operators),
      transport_congr M hM h₂ _ algebraMap_mem_operators]
    exact transport_refl M hM (A := A) algebraMap_mem_operators x

variable (M' : Type*) [AddCommGroup M'] [Module R M'] [Module (differentialOperators k R) M']
  (hM' : ∀ (r : R) (m : M'), (mulOperator r : differentialOperators k R) • m = r • m)

/-- Transport is natural in the D-module. -/
theorem transport_lTensor (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A)
    (u : M →ₗ[R] M') (hu : ∀ (P : differentialOperators k R) (m : M), u (P • m) = P • u m)
    (x : B ⊗[R] M) :
    transport M' hM' φ hφ (LinearMap.lTensor B u x) =
      LinearMap.lTensor A u (transport M hM φ hφ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    rw [LinearMap.lTensor_tmul, transport_tmul, transport_tmul, ← LinearMap.baseChange_eq_ltensor,
      map_smul, LinearMap.baseChange_eq_ltensor]
    congr 1
    change LinearMap.lTensor A (actionMap M' hM' (u m)) (taylor _ hφ) =
      LinearMap.lTensor A u (LinearMap.lTensor A (actionMap M hM m) (taylor _ hφ))
    rw [← LinearMap.lTensor_comp_apply]
    congr 2
    exact LinearMap.ext fun P => (hu _ m).symm

omit [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- Multiplication operators act on functions by multiplication. -/
theorem mulOperator_smul_self (r m : R) :
    (mulOperator r : differentialOperators k R) • m = r • m :=
  rfl

/-- Transport of functions sends the unit to the unit. -/
theorem transport_functions_one (φ : B →ₐ[k] A)
    (hφ : (φ.comp (IsScalarTower.toAlgHom k R B)).toLinearMap ∈ operators k R A) :
    transport R mulOperator_smul_self φ hφ ((1 : B) ⊗ₜ[R] (1 : R)) = (1 : A) ⊗ₜ[R] (1 : R) := by
  rw [transport_tmul, map_one, one_smul]
  change LinearMap.lTensor A (actionMap R mulOperator_smul_self (1 : R)) (taylor _ hφ) = _
  have h : ∀ x : A ⊗[R] operators k R R,
      LinearMap.lTensor A (actionMap R mulOperator_smul_self (1 : R)) x =
        contract k R A x 1 ⊗ₜ[R] (1 : R) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hy]
    | tmul c P =>
      rw [LinearMap.lTensor_tmul, contractOn_tmul, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      rfl
  rw [h, contract_taylor]
  simp

end DerivedGeometry.SmoothCrystals
