import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transport

/-!
# Operators along maps of algebras

For a map `R → S` the operators `R → S` of finite order are `S ⊗ D_R`, the transfer bimodule, on
which the operators of `S` act by composition. For a formally étale map, an operator on `R`
extends uniquely to `S`, so that `D_S = S ⊗ D_R` then: the rule that gives the sections of the
sheaf of operators over basic open sets. Transport of the base change of a module is transport
over `R`, as both come from the same maps of points.

## Main results

* `comp_algebraMap_mem_operators`: precomposition with the structure map.
* `restrictOperator_bijOn`: extension along a formally étale map.
* `inverseImageModule`: the induced action on the inverse image.
* `transportSection_inverseImage`: its transports.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

section Restriction

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  {N : Type*} [AddCommGroup N] [Module k N] [Module R N] [Module S N] [IsScalarTower k R N]
  [IsScalarTower k S N] [IsScalarTower R S N]

variable (k R S N) in
/-- Precomposition of an operator with the structure map. -/
def restrictOperator : (S →ₗ[k] N) →ₗ[k] (R →ₗ[k] N) :=
  LinearMap.lcomp k N (IsScalarTower.toAlgHom k R S).toLinearMap

omit [Module R N] [Module S N] [IsScalarTower k R N] [IsScalarTower k S N] [IsScalarTower R S N] in
/-- `restrictOperator` evaluates at the image. -/
@[simp]
theorem restrictOperator_apply (P : S →ₗ[k] N) (r : R) :
    restrictOperator k R S N P r = P (algebraMap R S r) :=
  rfl

/-- Precomposition with the structure map keeps the order. -/
theorem comp_algebraMap_mem_operatorsLE {n : ℕ} {P : S →ₗ[k] N}
    (hP : P ∈ operatorsLE k S N n) : restrictOperator k R S N P ∈ operatorsLE k R N n := by
  rw [← (restrictSecond_bijOn n).2] at hP ⊢
  obtain ⟨φ, rfl⟩ := hP
  exact ⟨(φ.restrictScalars R).comp (PrincipalParts.map k R S n).toLinearMap,
    LinearMap.ext fun r => by simp⟩

/-- Precomposition with the structure map keeps finiteness of the order. -/
theorem comp_algebraMap_mem_operators {P : S →ₗ[k] N} (hP : P ∈ operators k S N) :
    restrictOperator k R S N P ∈ operators k R N := by
  obtain ⟨n, hn⟩ := (mem_operators k S N).1 hP
  exact operatorsLE_le k R N n (comp_algebraMap_mem_operatorsLE hn)

variable [Algebra.FormallyEtale R S]

/-- An operator of order at most `n` extends uniquely, with the same order, along a formally
étale map. -/
theorem restrictOperator_bijOn (n : ℕ) :
    Set.BijOn (restrictOperator k R S N) (operatorsLE k S N n : Set (S →ₗ[k] N))
      (operatorsLE k R N n : Set (R →ₗ[k] N)) := by
  let e := PrincipalParts.baseChangeEquiv k R S n
  let r : (PrincipalParts k S n →ₗ[S] N) → (PrincipalParts k R n →ₗ[R] N) := fun φ =>
    (φ.restrictScalars R).comp (PrincipalParts.map k R S n).toLinearMap
  have hr : ∀ φ, r φ = (LinearMap.liftBaseChangeEquiv S).symm (φ.comp e.toLinearMap) := by
    intro φ
    refine LinearMap.ext fun x => ?_
    simp [r, e, PrincipalParts.baseChangeEquiv]
  have hcompat : ∀ φ, restrictOperator k R S N (restrictSecond n φ) = restrictSecond n (r φ) :=
    fun φ => LinearMap.ext fun x => by simp [r]
  refine ⟨fun P hP => comp_algebraMap_mem_operatorsLE hP, fun P hP Q hQ hPQ => ?_, fun P hP => ?_⟩
  · rw [SetLike.mem_coe, ← (restrictSecond_bijOn n).2] at hP hQ
    obtain ⟨φ, rfl⟩ := hP
    obtain ⟨ψ, rfl⟩ := hQ
    rw [hcompat, hcompat] at hPQ
    have := (restrictSecond_bijOn n).1 hPQ
    rw [hr, hr] at this
    refine congrArg _ (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun ((LinearMap.liftBaseChangeEquiv S).symm.injective this) y
  · rw [SetLike.mem_coe, ← (restrictSecond_bijOn n).2] at hP
    obtain ⟨φ, rfl⟩ := hP
    refine ⟨restrictSecond n ((LinearMap.liftBaseChangeEquiv S φ).comp e.symm.toLinearMap), ?_, ?_⟩
    · rw [SetLike.mem_coe, ← (restrictSecond_bijOn n).2]
      exact ⟨_, rfl⟩
    · rw [hcompat, hr]
      congr 1
      rw [LinearEquiv.symm_apply_eq]
      refine LinearMap.ext fun x => ?_
      simp

/-- An operator of finite order extends uniquely along a formally étale map. -/
theorem restrictOperator_bijOn_operators :
    Set.BijOn (restrictOperator k R S N) (operators k S N : Set (S →ₗ[k] N))
      (operators k R N : Set (R →ₗ[k] N)) := by
  refine ⟨fun P hP => comp_algebraMap_mem_operators hP, fun P hP Q hQ hPQ => ?_, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := (mem_operators k S N).1 hP
    obtain ⟨b, hb⟩ := (mem_operators k S N).1 hQ
    exact (restrictOperator_bijOn (max a b)).injOn (ha.mono (le_max_left a b))
      (hb.mono (le_max_right a b)) hPQ
  · obtain ⟨n, hn⟩ := (mem_operators k R N).1 hP
    obtain ⟨Q, hQ, hQP⟩ := (restrictOperator_bijOn (R := R) (S := S) (N := N) n).surjOn hn
    exact ⟨Q, operatorsLE_le k S N n hQ, hQP⟩

end Restriction

/-- An operator over `S` is one over `R`, of the same order. -/
theorem isDifferentialOperatorLE_restrictScalars {k R S : Type*} [CommRing k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] {n : ℕ}
    {P : Module.End k S} (hP : IsDifferentialOperatorLE S n P) :
    IsDifferentialOperatorLE R n P := by
  induction n generalizing P with
  | zero => exact fun a s => by rw [← algebraMap_smul S, hP, algebraMap_smul]
  | succ n ih =>
    intro a
    have h : scalarCommutator P a = scalarCommutator P (algebraMap R S a) := by
      ext s
      simp [Algebra.smul_def]
    rw [h]
    exact ih (hP _)

section InverseImage

variable (k R S : Type*) [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- Post-composition of operators `R → S` with operators of `S` preserves finiteness of order. -/
theorem exists_postcompose (P : differentialOperators k S) (x : S ⊗[R] operators k R R) :
    ∃ y : S ⊗[R] operators k R R, ∀ r,
      contract k R S y r = (P : Module.End k S) (contract k R S x r) := by
  obtain ⟨m, hm⟩ : ∃ m, IsDifferentialOperatorLE S m (P : Module.End k S) := P.2
  have hx : contract k R S x ∈ operators k R S := by
    rw [← (contract_bijective k R S).2]
    exact ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := (mem_operators k R S).1 hx
  have hy : (P : Module.End k S) ∘ₗ contract k R S x ∈ operators k R S :=
    (mem_operators k R S).2 ⟨m + n, (isDifferentialOperatorLE_restrictScalars hm).comp hn⟩
  rw [← (contract_bijective k R S).2] at hy
  obtain ⟨y, hy⟩ := hy
  exact ⟨y, fun r => DFunLike.congr_fun hy r⟩

/-- An element of the transfer bimodule with a given action on functions. -/
def postcompose (P : differentialOperators k S) (x : S ⊗[R] operators k R R) :
    S ⊗[R] operators k R R :=
  (exists_postcompose k R S P x).choose

/-- The action on functions of a post-composition. -/
@[simp]
theorem contract_postcompose (P : differentialOperators k S) (x : S ⊗[R] operators k R R)
    (r : R) : contract k R S (postcompose k R S P x) r =
      (P : Module.End k S) (contract k R S x r) :=
  (exists_postcompose k R S P x).choose_spec r

variable {k R S}

/-- Elements of the transfer bimodule with the same action on functions are equal. -/
theorem transfer_ext {x y : S ⊗[R] operators k R R}
    (h : ∀ r, contract k R S x r = contract k R S y r) : x = y :=
  (contract_bijective k R S).1 (LinearMap.ext h)

variable (k R) in
/-- The identity operator. -/
def oneOperator : operators k R R :=
  ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩

variable (M : Type*) [AddCommGroup M] [Module R M] [Module (differentialOperators k R) M]
  (hM : ∀ (r : R) (m : M), (mulOperator r : differentialOperators k R) • m = r • m)

/-- The induced action of an operator of `S` on the inverse image of a D-module. -/
def inducedAction (P : differentialOperators k S) : S ⊗[R] M →+ S ⊗[R] M :=
  TensorProduct.liftAddHom
    { toFun := fun s =>
        { toFun := fun m => LinearMap.lTensor S (actionMap M hM m)
            (postcompose k R S P (s ⊗ₜ[R] oneOperator k R))
          map_zero' := by
            rw [show actionMap M hM 0 = 0 from LinearMap.ext fun Q => smul_zero _,
              LinearMap.lTensor_zero, LinearMap.zero_apply]
          map_add' := fun m m' => by
            rw [show actionMap M hM (m + m') = actionMap M hM m + actionMap M hM m' from
              LinearMap.ext fun Q => smul_add _ m m', LinearMap.lTensor_add, LinearMap.add_apply] }
      map_zero' := AddMonoidHom.ext fun m => by
        change LinearMap.lTensor S (actionMap M hM m) _ = 0
        rw [show postcompose k R S P ((0 : S) ⊗ₜ[R] oneOperator k R) = 0 from
          transfer_ext fun r => by simp, map_zero]
      map_add' := fun s t => AddMonoidHom.ext fun m => by
        change LinearMap.lTensor S (actionMap M hM m) _ =
          LinearMap.lTensor S (actionMap M hM m) _ + LinearMap.lTensor S (actionMap M hM m) _
        rw [← map_add]
        exact congrArg _ (transfer_ext fun r => by simp [TensorProduct.add_tmul]) }
    fun r s m => by
      change LinearMap.lTensor S (actionMap M hM m) _ =
        LinearMap.lTensor S (actionMap M hM (r • m)) _
      rw [← hM, actionMap_smul, LinearMap.lTensor_comp_apply]
      exact congrArg _ (transfer_ext fun t => by
        rw [contract_lTensor_composeRight, contract_postcompose, contract_postcompose]
        simp [oneOperator, Algebra.smul_def, mul_comm, mul_left_comm])

/-- The induced action on pure tensors. -/
theorem inducedAction_tmul (P : differentialOperators k S) (s : S) (m : M) :
    inducedAction M hM P (s ⊗ₜ[R] m) = LinearMap.lTensor S (actionMap M hM m)
      (postcompose k R S P (s ⊗ₜ[R] oneOperator k R)) :=
  rfl

/-- The induced action on orbits is post-composition. -/
theorem inducedAction_lTensor (P : differentialOperators k S) (m : M)
    (x : S ⊗[R] operators k R R) :
    inducedAction M hM P (LinearMap.lTensor S (actionMap M hM m) x) =
      LinearMap.lTensor S (actionMap M hM m) (postcompose k R S P x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, show postcompose k R S P 0 = 0 from
      transfer_ext fun r => by simp, map_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add]
    exact congrArg _ (transfer_ext fun r => by simp)
  | tmul s Q =>
    rw [LinearMap.lTensor_tmul, inducedAction_tmul, actionMap_apply, actionMap_smul,
      LinearMap.lTensor_comp_apply]
    exact congrArg _ (transfer_ext fun t => by
      rw [contract_lTensor_composeRight, contract_postcompose, contract_postcompose]
      simp [oneOperator, Algebra.smul_def, mul_comm])

/-- The induced action of the identity. -/
theorem inducedAction_one (x : S ⊗[R] M) :
    inducedAction M hM (1 : differentialOperators k S) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul s m =>
    rw [inducedAction_tmul, show postcompose k R S 1 (s ⊗ₜ[R] oneOperator k R) =
      s ⊗ₜ[R] oneOperator k R from transfer_ext fun r => by simp, LinearMap.lTensor_tmul,
      actionMap_apply, show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul]

/-- The induced action is multiplicative. -/
theorem inducedAction_mul (P Q : differentialOperators k S) (x : S ⊗[R] M) :
    inducedAction M hM (P * Q) x = inducedAction M hM P (inducedAction M hM Q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [inducedAction_tmul, inducedAction_tmul, inducedAction_lTensor]
    exact congrArg _ (transfer_ext fun r => by simp)

/-- The induced action is additive in the operator. -/
theorem inducedAction_add (P Q : differentialOperators k S) (x : S ⊗[R] M) :
    inducedAction M hM (P + Q) x = inducedAction M hM P x + inducedAction M hM Q x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul s m =>
    rw [inducedAction_tmul, inducedAction_tmul, inducedAction_tmul, ← map_add]
    exact congrArg _ (transfer_ext fun r => by simp)

/-- Functions act on the inverse image by multiplication. -/
theorem inducedAction_mulOperator (a : S) (x : S ⊗[R] M) :
    inducedAction M hM (mulOperator a : differentialOperators k S) x = a • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul s m =>
    rw [inducedAction_tmul, show postcompose k R S (mulOperator a) (s ⊗ₜ[R] oneOperator k R) =
      (a * s) ⊗ₜ[R] oneOperator k R from
        transfer_ext fun r => by simp, LinearMap.lTensor_tmul,
      actionMap_apply, show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul,
      TensorProduct.smul_tmul', smul_eq_mul]

/-- The inverse image as a module over the operators of `S`. -/
@[implicit_reducible]
def inverseImageModule : Module (differentialOperators k S) (S ⊗[R] M) where
  smul P x := inducedAction M hM P x
  one_smul := inducedAction_one M hM
  mul_smul := inducedAction_mul M hM
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  add_smul := inducedAction_add M hM
  zero_smul x := by
    have h := inducedAction_add M hM (0 : differentialOperators k S) 0 x
    rw [add_zero] at h
    exact left_eq_add.1 h

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra R A] [Algebra S A]
  [IsScalarTower k R A] [IsScalarTower k S A] [IsScalarTower R S A]
  [∀ n, Module.Finite S (PrincipalParts k S n)]
  [∀ n, Module.Projective S (PrincipalParts k S n)]

/-- Transport of the inverse image over `S` is transport over `R`, on the unit sections. -/
theorem transportSection_inverseImage (g : S →ₐ[k] A) (hg : g.toLinearMap ∈ operators k S A)
    (hg' : (g.comp (IsScalarTower.toAlgHom k R S)).toLinearMap ∈ operators k R A) (m : M) :
    letI := inverseImageModule M hM (S := S)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M)
        (transportSection (S ⊗[R] M) (fun a x => inducedAction_mulOperator M hM a x) g hg
          ((1 : S) ⊗ₜ[R] m)) =
      transportSection M hM (g.comp (IsScalarTower.toAlgHom k R S)) hg' m := by
  let := inverseImageModule M hM (S := S)
  have key : ∀ x : A ⊗[S] operators k S S, ∃ y : A ⊗[R] operators k R R,
      (∀ r, contract k R A y r = contract k S A x (algebraMap R S r)) ∧
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M)
        (LinearMap.lTensor A (actionMap (S ⊗[R] M)
          (fun a x => inducedAction_mulOperator M hM a x) ((1 : S) ⊗ₜ[R] m)) x) =
        LinearMap.lTensor A (actionMap M hM m) y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, fun r => by simp, by simp⟩
    | add x x' hx hx' =>
      obtain ⟨y, hy, hy'⟩ := hx
      obtain ⟨z, hz, hz'⟩ := hx'
      exact ⟨y + z, fun r => by simp only [map_add, LinearMap.add_apply, hy, hz],
        by simp only [map_add, hy', hz']⟩
    | tmul a Q =>
      have hpush : ∀ w : S ⊗[R] operators k R R, ∃ y : A ⊗[R] operators k R R,
          (∀ r, contract k R A y r = a * algebraMap S A (contract k R S w r)) ∧
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R S A A M)
            (a ⊗ₜ[S] LinearMap.lTensor S (actionMap M hM m) w) =
            LinearMap.lTensor A (actionMap M hM m) y := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => exact ⟨0, fun r => by simp, by simp⟩
        | add w w' hw hw' =>
          obtain ⟨y, hy, hy'⟩ := hw
          obtain ⟨z, hz, hz'⟩ := hw'
          exact ⟨y + z, fun r => by simp only [map_add, LinearMap.add_apply, hy, hz, mul_add],
            by simp only [map_add, TensorProduct.tmul_add, hy', hz']⟩
        | tmul s P =>
          refine ⟨(s • a) ⊗ₜ[R] P, fun r => ?_, by simp⟩
          simp only [contractOn_tmul, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply]
          ring
      obtain ⟨y, hy, hy'⟩ :=
        hpush (postcompose k R S (toDifferentialOperator k S Q) (1 ⊗ₜ[R] oneOperator k R))
      refine ⟨y, fun r => ?_, ?_⟩
      · rw [hy, contract_postcompose]
        simp [oneOperator, Algebra.smul_def, mul_comm]
      · rw [LinearMap.lTensor_tmul, ← hy']
        rfl
  obtain ⟨y, hy, hy'⟩ := key (taylor g hg)
  refine hy'.trans (congrArg _ (eq_taylor _ hg' fun r => ?_))
  rw [hy, contract_taylor]
  rfl

end InverseImage

end DerivedGeometry.SmoothCrystals
