/-
The tensor comparison of the state spaces is compatible with the diffeomorphisms of disjoint
unions.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.FiniteGauge.StateSpaceMap
import Canon.Lemmas.FiniteGauge.StateSpaceTensor

/-!
# Coherence of the tensor comparison

The identification of the state space of a disjoint union with the tensor product is
compatible with the canonical diffeomorphisms `(S₁ ⊔ S₂) ⊔ S₃ ≃ S₁ ⊔ (S₂ ⊔ S₃)`,
`S₁ ⊔ S₂ ≃ S₂ ⊔ S₁`, `∅ ⊔ S ≃ S` and `S ⊔ ∅ ≃ S`: the transports of states along them are the
associativity, the symmetry and the unit isomorphisms of the tensor product.
-/

open AlgebraicTopology BordismB
open scoped TensorProduct

noncomputable section

/-- A pull-back of a pull-back of a path transport is the pull-back along any map equal to the
composition. -/
theorem PathTransport.comap_comap_of_eq {G : Type*} [Group G] {X A B : Type} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] (τ : PathTransport X G) {f : C(A, X)} {g : C(B, A)}
    {h : C(B, X)} (e : f.comp g = h) : (τ.comap f).comap g = τ.comap h := by
  rw [PathTransport.comap_comap, e]

/-- Three successive pull-backs of a path transport are the pull-back along any map equal to
the composition. -/
theorem PathTransport.comap_comap_comap_of_eq {G : Type*} [Group G] {X A B C : Type}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (τ : PathTransport X G) {f : C(A, X)} {g : C(B, A)} {h : C(C, B)} {k : C(C, X)}
    (e : f.comp (g.comp h) = k) : ((τ.comap f).comap g).comap h = τ.comap k := by
  rw [PathTransport.comap_comap, PathTransport.comap_comap, e]

/-- The image of the image of a singular chain is its image under any map equal to the
composition. -/
theorem AlgebraicTopology.singularChainPush_singularChainPush_of_eq {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (n : ℕ) {g : C(Y, Z)}
    {f : C(X, Y)} {h : C(X, Z)} (e : g.comp f = h) (c : singularChain X n) :
    singularChainPush n g (singularChainPush n f c) = singularChainPush n h c := by
  rw [← singularChainPush_comp, e]

/-- A map `X₁ ⊔ (X₂ ⊔ X₃) → (X₁ ⊔ X₂) ⊔ X₃` which carries each of the three summands to itself
carries a sum of chains of the three summands to the sum of the same chains. -/
theorem AlgebraicTopology.singularChainPush_sum_three {X₁ X₂ X₃ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] (n : ℕ) {g : C(X₁ ⊕ (X₂ ⊕ X₃), (X₁ ⊕ X₂) ⊕ X₃)}
    (h₁ : g.comp ContinuousMap.sumInl = ContinuousMap.sumInl.comp ContinuousMap.sumInl)
    (h₂ : g.comp (ContinuousMap.sumInr.comp ContinuousMap.sumInl) =
      ContinuousMap.sumInl.comp ContinuousMap.sumInr)
    (h₃ : g.comp (ContinuousMap.sumInr.comp ContinuousMap.sumInr) = ContinuousMap.sumInr)
    (z₁ : singularChain X₁ n) (z₂ : singularChain X₂ n) (z₃ : singularChain X₃ n) :
    singularChainPush n g (singularChainPush n ContinuousMap.sumInl z₁ +
        singularChainPush n ContinuousMap.sumInr
          (singularChainPush n ContinuousMap.sumInl z₂ +
            singularChainPush n ContinuousMap.sumInr z₃)) =
      singularChainPush n ContinuousMap.sumInl
          (singularChainPush n ContinuousMap.sumInl z₁ +
            singularChainPush n ContinuousMap.sumInr z₂) +
        singularChainPush n ContinuousMap.sumInr z₃ := by
  simp only [map_add, ← singularChainPush_comp, h₁, h₂, h₃, add_assoc]

namespace FiniteGauge

variable {G : Type*} [Group G] [Finite G] {α : G → G → G → Circle}
  {hα : groupCohomology.IsMulCocycle₃B α}

section Pure

variable {S S₁ S₂ S₃ : ClosedOrientedManifold 2}

omit [Finite G] in
/-- Two states are equal when they agree on the fundamental cycles. -/
theorem StateSpace₃.ext_of_isFundamentalCycle {f g : StateSpace₃ α hα S}
    (h : ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = g τ y) : f = g := by
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  by_cases hy : Manifold.IsFundamentalCycle S.orientation y
  · exact h τ y hy
  · exact (f.2.1 τ y hy).trans (g.2.1 τ y hy).symm

/-- The value of the product of two states at a chain of a disjoint union that is the sum of a
chain of the first summand and a chain of the second. -/
theorem StateSpace₃.tensorEquiv_tmul_apply_of_eq (f₁ : StateSpace₃ α hα S₁)
    (f₂ : StateSpace₃ α hα S₂) (τ : PathTransport (S₁.sum S₂).carrier G)
    {y : singularChain (S₁.sum S₂).carrier 2} {y₁ : singularChain S₁.carrier 2}
    {y₂ : singularChain S₂.carrier 2}
    (hy : y = singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
      singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) :
    StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂) τ y =
      f₁ (τ.comap (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier))) y₁ *
        f₂ (τ.comap (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier))) y₂ := by
  rw [hy]
  exact StateSpace₃.tensorEquiv_tmul_apply f₁ f₂ τ y₁ y₂

/-- The tensor comparison is compatible with the associativity diffeomorphism, on products of
three states. -/
theorem StateSpace₃.map_sumAssoc_tensorEquiv (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂)
    (f₃ : StateSpace₃ α hα S₃) :
    StateSpace₃.map α hα (ClosedOrientedManifold.sumAssoc S₁ S₂ S₃)
        (ClosedOrientedManifold.preserves_sumAssoc S₁ S₂ S₃)
        (StateSpace₃.tensorEquiv α hα (S₁.sum S₂) S₃
          (StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂) ⊗ₜ[ℂ] f₃)) =
      StateSpace₃.tensorEquiv α hα S₁ (S₂.sum S₃)
        (f₁ ⊗ₜ[ℂ] StateSpace₃.tensorEquiv α hα S₂ S₃ (f₂ ⊗ₜ[ℂ] f₃)) := by
  refine StateSpace₃.ext_of_isFundamentalCycle fun τ y hy => ?_
  obtain ⟨z₁, w, -, hw, hz⟩ := Manifold.IsFundamentalCycle.exists_sum
    (o := S₁.orientation) (o' := (S₂.sum S₃).orientation) hy
  obtain ⟨z₂, z₃, -, -, hw'⟩ := Manifold.IsFundamentalCycle.exists_sum
    (o := S₂.orientation) (o' := S₃.orientation) hw
  have hL : singularChainPush 2 (⟨(ClosedOrientedManifold.sumAssoc S₁ S₂ S₃).symm,
      (ClosedOrientedManifold.sumAssoc S₁ S₂ S₃).symm.continuous⟩ : C(_, _)) y =
      singularChainPush 2
          (ContinuousMap.sumInl : C((S₁.sum S₂).carrier, ((S₁.sum S₂).sum S₃).carrier))
          (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) z₁ +
            singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) z₂) +
        singularChainPush 2
          (ContinuousMap.sumInr : C(S₃.carrier, ((S₁.sum S₂).sum S₃).carrier)) z₃ := by
    refine (congrArg _ (hz.trans (congrArg (fun c => _ + singularChainPush 2 _ c) hw'))).trans ?_
    exact singularChainPush_sum_three 2 (ContinuousMap.ext fun _ => rfl)
      (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl) z₁ z₂ z₃
  refine (StateSpace₃.map_apply _ _ _ τ y).trans ?_
  refine (StateSpace₃.tensorEquiv_tmul_apply_of_eq _ f₃ _ hL).trans ?_
  refine (congrArg (· * _) (StateSpace₃.tensorEquiv_tmul_apply_of_eq f₁ f₂ _ rfl)).trans ?_
  refine Eq.trans ?_ (StateSpace₃.tensorEquiv_tmul_apply_of_eq f₁ _ τ hz).symm
  refine Eq.trans ?_
    (congrArg (_ * ·) (StateSpace₃.tensorEquiv_tmul_apply_of_eq f₂ f₃ _ hw')).symm
  refine (mul_assoc _ _ _).trans (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_))
  · exact congrArg (fun t => f₁ t z₁)
      (PathTransport.comap_comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl))
  · exact congrArg (fun t => f₂ t z₂)
      ((PathTransport.comap_comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl)).trans
        (PathTransport.comap_comap τ _ _).symm)
  · exact congrArg (fun t => f₃ t z₃)
      ((PathTransport.comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl)).trans
        (PathTransport.comap_comap τ _ _).symm)

/-- The tensor comparison is compatible with the exchange of the two summands, on products of
two states. -/
theorem StateSpace₃.map_sumComm_tensorEquiv (f₁ : StateSpace₃ α hα S₁) (f₂ : StateSpace₃ α hα S₂) :
    StateSpace₃.map α hα (ClosedOrientedManifold.sumComm S₁ S₂)
        (ClosedOrientedManifold.preserves_sumComm S₁ S₂)
        (StateSpace₃.tensorEquiv α hα S₁ S₂ (f₁ ⊗ₜ[ℂ] f₂)) =
      StateSpace₃.tensorEquiv α hα S₂ S₁ (f₂ ⊗ₜ[ℂ] f₁) := by
  refine StateSpace₃.ext_of_isFundamentalCycle fun τ y hy => ?_
  obtain ⟨z₂, z₁, -, -, hz⟩ := Manifold.IsFundamentalCycle.exists_sum
    (o := S₂.orientation) (o' := S₁.orientation) hy
  have hL : singularChainPush 2 (⟨(ClosedOrientedManifold.sumComm S₁ S₂).symm,
      (ClosedOrientedManifold.sumComm S₁ S₂).symm.continuous⟩ : C(_, _)) y =
      singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) z₁ +
        singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) z₂ := by
    refine (congrArg _ hz).trans ((map_add _ _ _).trans ?_)
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact singularChainPush_singularChainPush_of_eq 2 (ContinuousMap.ext fun _ => rfl) z₁
    · exact singularChainPush_singularChainPush_of_eq 2 (ContinuousMap.ext fun _ => rfl) z₂
  refine (StateSpace₃.map_apply _ _ _ τ y).trans ?_
  refine (StateSpace₃.tensorEquiv_tmul_apply_of_eq f₁ f₂ _ hL).trans ?_
  refine Eq.trans ?_ (StateSpace₃.tensorEquiv_tmul_apply_of_eq f₂ f₁ τ hz).symm
  refine (mul_comm _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (fun t => f₂ t z₂)
      (PathTransport.comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl))
  · exact congrArg (fun t => f₁ t z₁)
      (PathTransport.comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl))

/-- The tensor comparison is compatible with the left unit diffeomorphism `∅ ⊔ S ≃ S`. -/
theorem StateSpace₃.map_emptySum_tensorEquiv (c : ℂ) (f : StateSpace₃ α hα S) :
    StateSpace₃.map α hα (ClosedOrientedManifold.emptySum S)
        (ClosedOrientedManifold.preserves_emptySum S)
        (StateSpace₃.tensorEquiv α hα (ClosedOrientedManifold.empty 2) S
          (StateSpace₃.unitEquiv α hα c ⊗ₜ[ℂ] f)) = c • f := by
  refine StateSpace₃.ext_of_isFundamentalCycle fun τ y _ => ?_
  have hL : singularChainPush 2 (⟨(ClosedOrientedManifold.emptySum S).symm,
      (ClosedOrientedManifold.emptySum S).symm.continuous⟩ : C(_, _)) y =
      singularChainPush 2 (ContinuousMap.sumInl :
          C((ClosedOrientedManifold.empty 2).carrier,
            ((ClosedOrientedManifold.empty 2).sum S).carrier)) 0 +
        singularChainPush 2 (ContinuousMap.sumInr :
          C(S.carrier, ((ClosedOrientedManifold.empty 2).sum S).carrier)) y := by
    rw [map_zero, zero_add]
    exact congrArg (fun g => singularChainPush 2 g y) (ContinuousMap.ext fun _ => rfl)
  refine (StateSpace₃.map_apply _ _ _ τ y).trans ?_
  refine (StateSpace₃.tensorEquiv_tmul_apply_of_eq _ f _ hL).trans ?_
  refine congrArg₂ (· * ·) (StateSpace₃.unitEquiv_apply c _ _) (congrArg (fun t => f t y) ?_)
  exact (PathTransport.comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl)).trans τ.comap_id

/-- The tensor comparison is compatible with the right unit diffeomorphism `S ⊔ ∅ ≃ S`. -/
theorem StateSpace₃.map_sumEmpty_tensorEquiv (f : StateSpace₃ α hα S) (c : ℂ) :
    StateSpace₃.map α hα (ClosedOrientedManifold.sumEmpty S)
        (ClosedOrientedManifold.preserves_sumEmpty S)
        (StateSpace₃.tensorEquiv α hα S (ClosedOrientedManifold.empty 2)
          (f ⊗ₜ[ℂ] StateSpace₃.unitEquiv α hα c)) = c • f := by
  refine StateSpace₃.ext_of_isFundamentalCycle fun τ y _ => ?_
  have hL : singularChainPush 2 (⟨(ClosedOrientedManifold.sumEmpty S).symm,
      (ClosedOrientedManifold.sumEmpty S).symm.continuous⟩ : C(_, _)) y =
      singularChainPush 2 (ContinuousMap.sumInl :
          C(S.carrier, (S.sum (ClosedOrientedManifold.empty 2)).carrier)) y +
        singularChainPush 2 (ContinuousMap.sumInr :
          C((ClosedOrientedManifold.empty 2).carrier,
            (S.sum (ClosedOrientedManifold.empty 2)).carrier)) 0 := by
    rw [map_zero, add_zero]
    exact congrArg (fun g => singularChainPush 2 g y) (ContinuousMap.ext fun _ => rfl)
  refine (StateSpace₃.map_apply _ _ _ τ y).trans ?_
  refine (StateSpace₃.tensorEquiv_tmul_apply_of_eq f _ _ hL).trans ?_
  refine (mul_comm _ _).trans ?_
  refine congrArg₂ (· * ·) (StateSpace₃.unitEquiv_apply c _ _) (congrArg (fun t => f t y) ?_)
  exact (PathTransport.comap_comap_of_eq τ (ContinuousMap.ext fun _ => rfl)).trans τ.comap_id

end Pure

section Linear

variable (S S₁ S₂ S₃ : ClosedOrientedManifold 2)

/-- The tensor comparisons are compatible with the associativity diffeomorphism
`(S₁ ⊔ S₂) ⊔ S₃ ≃ S₁ ⊔ (S₂ ⊔ S₃)`. -/
theorem StateSpace₃.map_sumAssoc_comp_tensorEquiv :
    (StateSpace₃.map α hα (ClosedOrientedManifold.sumAssoc S₁ S₂ S₃)
        (ClosedOrientedManifold.preserves_sumAssoc S₁ S₂ S₃)).toLinearMap ∘ₗ
      (StateSpace₃.tensorEquiv α hα (S₁.sum S₂) S₃).toLinearMap ∘ₗ
        (StateSpace₃.tensorEquiv α hα S₁ S₂).toLinearMap.rTensor _ =
    (StateSpace₃.tensorEquiv α hα S₁ (S₂.sum S₃)).toLinearMap ∘ₗ
      (StateSpace₃.tensorEquiv α hα S₂ S₃).toLinearMap.lTensor _ ∘ₗ
        (TensorProduct.assoc ℂ _ _ _).toLinearMap := by
  ext f₁ f₂ f₃
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
  exact StateSpace₃.map_sumAssoc_tensorEquiv f₁ f₂ f₃

/-- The tensor comparisons are compatible with the diffeomorphism `S₁ ⊔ S₂ ≃ S₂ ⊔ S₁`. -/
theorem StateSpace₃.map_sumComm_comp_tensorEquiv :
    (StateSpace₃.map α hα (ClosedOrientedManifold.sumComm S₁ S₂)
        (ClosedOrientedManifold.preserves_sumComm S₁ S₂)).toLinearMap ∘ₗ
      (StateSpace₃.tensorEquiv α hα S₁ S₂).toLinearMap =
    (StateSpace₃.tensorEquiv α hα S₂ S₁).toLinearMap ∘ₗ
      (TensorProduct.comm ℂ _ _).toLinearMap := by
  ext f₁ f₂
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.comm_tmul]
  exact StateSpace₃.map_sumComm_tensorEquiv f₁ f₂

/-- The tensor and unit comparisons are compatible with the diffeomorphism `∅ ⊔ S ≃ S`. -/
theorem StateSpace₃.map_emptySum_comp_tensorEquiv :
    (StateSpace₃.map α hα (ClosedOrientedManifold.emptySum S)
        (ClosedOrientedManifold.preserves_emptySum S)).toLinearMap ∘ₗ
      (StateSpace₃.tensorEquiv α hα (ClosedOrientedManifold.empty 2) S).toLinearMap ∘ₗ
        (StateSpace₃.unitEquiv α hα).toLinearMap.rTensor _ =
    (TensorProduct.lid ℂ (StateSpace₃ α hα S)).toLinearMap := by
  ext f
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact StateSpace₃.map_emptySum_tensorEquiv 1 f

/-- The tensor and unit comparisons are compatible with the diffeomorphism `S ⊔ ∅ ≃ S`. -/
theorem StateSpace₃.map_sumEmpty_comp_tensorEquiv :
    (StateSpace₃.map α hα (ClosedOrientedManifold.sumEmpty S)
        (ClosedOrientedManifold.preserves_sumEmpty S)).toLinearMap ∘ₗ
      (StateSpace₃.tensorEquiv α hα S (ClosedOrientedManifold.empty 2)).toLinearMap ∘ₗ
        (StateSpace₃.unitEquiv α hα).toLinearMap.lTensor _ =
    (TensorProduct.rid ℂ (StateSpace₃ α hα S)).toLinearMap := by
  ext f
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
    TensorProduct.curry_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  exact StateSpace₃.map_sumEmpty_tensorEquiv f 1

end Linear

end FiniteGauge
