/-
The unit and symmetry isomorphisms of the projective tensor product and of its completion.
-/
import Canon.Lemmas.Analysis.ProjectiveTensor.Completion

/-!
# Unit and symmetry isomorphisms of the projective tensor product

* `ProjectiveTensorProduct.exists_lid`, `exists_rid`: the projective tensor product of the
  ground field with a locally convex space `F` is `F`.
* `ProjectiveTensorProduct.exists_comm`: the exchange of the factors is an isomorphism.
* `CompletedProjectiveTensorProduct.exists_lid`, `exists_rid`, `exists_comm`: the same
  isomorphisms for the completed projective tensor product, `F` complete and Hausdorff.
-/

namespace ProjectiveTensorProduct

open scoped TensorProduct Topology

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The projective tensor product of the ground field with a locally convex space `F` is
isomorphic to `F`, by the map that sends `c ⊗ y` to `c • y`. -/
theorem exists_lid [PolynormableSpace 𝕜 F] :
    ∃ e : ProjectiveTensorProduct 𝕜 𝕜 F ≃L[𝕜] F, ∀ (c : 𝕜) (y : F), e (tmul c y) = c • y := by
  have hF : IsTopologicalAddGroup F := (PolynormableSpace.withSeminorms 𝕜 F).topologicalAddGroup
  let e₀ : ProjectiveTensorProduct 𝕜 𝕜 F ≃ₗ[𝕜] F := TensorProduct.lid 𝕜 F
  have h1 : Continuous e₀ := by
    refine (PolynormableSpace.withSeminorms 𝕜 F).continuous_of_continuous_comp e₀.toLinearMap
      fun q => ?_
    have hq : q.1.comp e₀.toLinearMap =
        seminormFamily 𝕜 𝕜 F (⟨normSeminorm 𝕜 𝕜, continuous_norm⟩, q) :=
      Seminorm.ext fun u => (CompletedProjectiveTensorProduct.normSeminorm_tensorSeminorm q.1 u).symm
    rw [hq]
    exact (withSeminorms 𝕜 𝕜 F).continuous_seminorm _
  have h2 : Continuous e₀.symm :=
    (continuous_tmul (𝕜 := 𝕜) (E := 𝕜) (F := F)).comp (continuous_const.prodMk continuous_id)
  exact ⟨{ e₀ with continuous_toFun := h1, continuous_invFun := h2 },
    fun c y => TensorProduct.lid_tmul y c⟩

/-- The projective tensor product of a locally convex space `E` with the ground field is
isomorphic to `E`, by the map that sends `x ⊗ c` to `c • x`. -/
theorem exists_rid [PolynormableSpace 𝕜 E] :
    ∃ e : ProjectiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E, ∀ (x : E) (c : 𝕜), e (tmul x c) = c • x := by
  have hE : IsTopologicalAddGroup E := (PolynormableSpace.withSeminorms 𝕜 E).topologicalAddGroup
  let e₀ : ProjectiveTensorProduct 𝕜 E 𝕜 ≃ₗ[𝕜] E := TensorProduct.rid 𝕜 E
  have h1 : Continuous e₀ := by
    refine (PolynormableSpace.withSeminorms 𝕜 E).continuous_of_continuous_comp e₀.toLinearMap
      fun p => ?_
    have hp : p.1.comp e₀.toLinearMap =
        seminormFamily 𝕜 E 𝕜 (p, ⟨normSeminorm 𝕜 𝕜, continuous_norm⟩) :=
      Seminorm.ext fun u => (CompletedProjectiveTensorProduct.tensorSeminorm_normSeminorm p.1 u).symm
    rw [hp]
    exact (withSeminorms 𝕜 E 𝕜).continuous_seminorm _
  have h2 : Continuous e₀.symm :=
    (continuous_tmul (𝕜 := 𝕜) (E := E) (F := 𝕜)).comp (continuous_id.prodMk continuous_const)
  exact ⟨{ e₀ with continuous_toFun := h1, continuous_invFun := h2 },
    fun x c => TensorProduct.rid_tmul x c⟩

/-- The exchange of the two factors is an isomorphism of projective tensor products. -/
theorem exists_comm :
    ∃ e : ProjectiveTensorProduct 𝕜 E F ≃L[𝕜] ProjectiveTensorProduct 𝕜 F E,
      ∀ (x : E) (y : F), e (tmul x y) = tmul y x := by
  let e₀ : ProjectiveTensorProduct 𝕜 E F ≃ₗ[𝕜] ProjectiveTensorProduct 𝕜 F E :=
    TensorProduct.comm 𝕜 E F
  have h1 : Continuous e₀ := by
    refine (withSeminorms 𝕜 F E).continuous_of_continuous_comp e₀.toLinearMap fun i => ?_
    have hi : (seminormFamily 𝕜 F E i).comp e₀.toLinearMap = seminormFamily 𝕜 E F (i.2, i.1) :=
      Seminorm.ext fun u => CompletedProjectiveTensorProduct.tensorSeminorm_comm i.2.1 i.1.1 u
    rw [hi]
    exact (withSeminorms 𝕜 E F).continuous_seminorm _
  have h2 : Continuous e₀.symm := by
    refine (withSeminorms 𝕜 E F).continuous_of_continuous_comp e₀.symm.toLinearMap fun i => ?_
    have hi : (seminormFamily 𝕜 E F i).comp e₀.symm.toLinearMap =
        seminormFamily 𝕜 F E (i.2, i.1) :=
      Seminorm.ext fun u => by
        have h := CompletedProjectiveTensorProduct.tensorSeminorm_comm i.1.1 i.2.1 (e₀.symm u)
        rw [show TensorProduct.comm 𝕜 E F (e₀.symm u) = u from e₀.apply_symm_apply u] at h
        exact h.symm
    rw [hi]
    exact (withSeminorms 𝕜 F E).continuous_seminorm _
  exact ⟨{ e₀ with continuous_toFun := h1, continuous_invFun := h2 }, fun _ _ => rfl⟩

end ProjectiveTensorProduct

namespace CompletedProjectiveTensorProduct

open scoped TensorProduct Topology

open UniformSpace

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- An isomorphism of the projective tensor product with a complete Hausdorff space extends to
an isomorphism of the completed projective tensor product with this space. -/
theorem exists_equiv_of_complete {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [UniformContinuousConstSMul 𝕜 Y] [CompleteSpace Y] [T0Space Y]
    (e : ProjectiveTensorProduct 𝕜 E F ≃L[𝕜] Y) :
    ∃ e' : CompletedProjectiveTensorProduct 𝕜 E F ≃L[𝕜] Y, ∀ u, e' (of u) = e u := by
  let T : CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] Y :=
    (e : ProjectiveTensorProduct 𝕜 E F →L[𝕜] Y).fromCompletion
  let S : Y →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E F :=
    of.comp (e.symm : Y →L[𝕜] ProjectiveTensorProduct 𝕜 E F)
  have hT : ∀ u, T (of u) = e u := fun u =>
    ContinuousLinearMap.fromCompletion_apply_coe _ u
  have h₁ : Function.LeftInverse S T := fun a =>
    Completion.induction_on a (isClosed_eq (S.continuous.comp T.continuous) continuous_id)
      fun u => by
        change S (T (of u)) = of u
        rw [hT]
        simp [S]
  have h₂ : Function.RightInverse S T := fun y => by
    change T (of (e.symm y)) = y
    rw [hT]
    simp
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S h₁ h₂, hT⟩

/-- An isomorphism of projective tensor products extends to an isomorphism of the completed
projective tensor products. -/
theorem exists_equiv_of_equiv {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E']
    [TopologicalSpace E'] [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']
    (e : ProjectiveTensorProduct 𝕜 E F ≃L[𝕜] ProjectiveTensorProduct 𝕜 E' F') :
    ∃ e' : CompletedProjectiveTensorProduct 𝕜 E F ≃L[𝕜] CompletedProjectiveTensorProduct 𝕜 E' F',
      ∀ u, e' (of u) = of (e u) := by
  let T : CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E' F' :=
    (e : ProjectiveTensorProduct 𝕜 E F →L[𝕜] ProjectiveTensorProduct 𝕜 E' F').completion
  let S : CompletedProjectiveTensorProduct 𝕜 E' F' →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E F :=
    (e.symm : ProjectiveTensorProduct 𝕜 E' F' →L[𝕜] ProjectiveTensorProduct 𝕜 E F).completion
  have hT : ∀ u, T (of u) = of (e u) := fun u =>
    ContinuousLinearMap.completion_apply_coe _ u
  have hS : ∀ v, S (of v) = of (e.symm v) := fun v =>
    ContinuousLinearMap.completion_apply_coe _ v
  have h₁ : Function.LeftInverse S T := fun a =>
    Completion.induction_on a (isClosed_eq (S.continuous.comp T.continuous) continuous_id)
      fun u => by
        change S (T (of u)) = of u
        rw [hT, hS, e.symm_apply_apply]
  have h₂ : Function.RightInverse S T := fun b =>
    Completion.induction_on b (isClosed_eq (T.continuous.comp S.continuous) continuous_id)
      fun v => by
        change T (S (of v)) = of v
        rw [hS, hT, e.apply_symm_apply]
  exact ⟨ContinuousLinearEquiv.equivOfInverse T S h₁ h₂, hT⟩

/-- The completed projective tensor product of the ground field with a complete Hausdorff
locally convex space `F` is isomorphic to `F`, by a map that sends `c ⊗ y` to `c • y`. -/
theorem exists_lid {F : Type*} [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [IsUniformAddGroup F] [PolynormableSpace 𝕜 F] [CompleteSpace F] [T0Space F] :
    ∃ e : CompletedProjectiveTensorProduct 𝕜 𝕜 F ≃L[𝕜] F,
      ∀ (c : 𝕜) (y : F), e (tmul c y) = c • y := by
  have : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  have : UniformContinuousConstSMul 𝕜 F := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
  obtain ⟨e, he⟩ := ProjectiveTensorProduct.exists_lid (𝕜 := 𝕜) (F := F)
  obtain ⟨e', he'⟩ := exists_equiv_of_complete e
  exact ⟨e', fun c y => (he' _).trans (he c y)⟩

/-- The completed projective tensor product of a complete Hausdorff locally convex space `E`
with the ground field is isomorphic to `E`, by a map that sends `x ⊗ c` to `c • x`. -/
theorem exists_rid {E : Type*} [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace 𝕜 E] [CompleteSpace E] [T0Space E] :
    ∃ e : CompletedProjectiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E,
      ∀ (x : E) (c : 𝕜), e (tmul x c) = c • x := by
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : UniformContinuousConstSMul 𝕜 E := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
  obtain ⟨e, he⟩ := ProjectiveTensorProduct.exists_rid (𝕜 := 𝕜) (E := E)
  obtain ⟨e', he'⟩ := exists_equiv_of_complete e
  exact ⟨e', fun x c => (he' _).trans (he x c)⟩

/-- The exchange of the two factors is an isomorphism of completed projective tensor
products. -/
theorem exists_comm :
    ∃ e : CompletedProjectiveTensorProduct 𝕜 E F ≃L[𝕜] CompletedProjectiveTensorProduct 𝕜 F E,
      ∀ (x : E) (y : F), e (tmul x y) = tmul y x := by
  obtain ⟨e, he⟩ := ProjectiveTensorProduct.exists_comm (𝕜 := 𝕜) (E := E) (F := F)
  obtain ⟨e', he'⟩ := exists_equiv_of_equiv e
  exact ⟨e', fun x y => (he' _).trans (congrArg of (he x y))⟩

end CompletedProjectiveTensorProduct
