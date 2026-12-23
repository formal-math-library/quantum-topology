/-
The completed projective tensor product: topology, universal property, functoriality.
-/
import Canon.Lemmas.Analysis.ProjectiveTensor.SeminormCompletion
import Canon.Lemmas.Analysis.ProjectiveTensor.Topology
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The completed projective tensor product

* `CompletedProjectiveTensorProduct.of`: the canonical map of the projective tensor product to
  its completion, as a continuous linear map.
* `CompletedProjectiveTensorProduct.withSeminorms`: the topology of the completed projective
  tensor product is defined by the extensions of the seminorms `p ⊗ q`.
* `CompletedProjectiveTensorProduct.ext_tmul`: continuous linear maps out of the completed
  projective tensor product are determined by their values on the pure tensors.
* `CompletedProjectiveTensorProduct.existsUnique_lift`: the universal property for continuous
  bilinear maps into complete Hausdorff locally convex spaces.
* `CompletedProjectiveTensorProduct.mapCLM f g`: the map `f ⊗̂ g`, the continuous extension of
  `f ⊗ g`, with `mapCLM_tmul`, `mapCLM_id` and `mapCLM_comp`.
-/

namespace CompletedProjectiveTensorProduct

open scoped TensorProduct Topology

open UniformSpace

section Basic

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The canonical map of the projective tensor product to its completion, a continuous linear
map. -/
noncomputable def of :
    ProjectiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E F where
  toFun u := (u : Completion (ProjectiveTensorProduct 𝕜 E F))
  map_add' := Completion.coe_add
  map_smul' c u := Completion.coe_smul c u
  cont := Completion.continuous_coe _

/-- The pure tensor `x ⊗ y` of the completed projective tensor product is the image of the pure
tensor `x ⊗ y` of the projective tensor product. -/
theorem of_tmul (x : E) (y : F) :
    of (ProjectiveTensorProduct.tmul x y) = (tmul x y : CompletedProjectiveTensorProduct 𝕜 E F) :=
  rfl

/-- The topology of the completed projective tensor product is defined by the extensions of the
seminorms `p ⊗ q`, for `p` and `q` continuous. -/
theorem withSeminorms :
    WithSeminorms (fun i => (ProjectiveTensorProduct.seminormFamily 𝕜 E F i).completion
      ((ProjectiveTensorProduct.withSeminorms 𝕜 E F).continuous_seminorm i) :
      SeminormFamily 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) _) :=
  (ProjectiveTensorProduct.withSeminorms 𝕜 E F).completion

/-- Scalar multiplication is continuous on the completed projective tensor product. -/
theorem continuousSMul : ContinuousSMul 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- The topology of the completed projective tensor product is defined by seminorms. -/
theorem polynormableSpace : PolynormableSpace 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- The canonical map of the projective tensor product to its completion induces the
projective topology and has dense range. -/
theorem isDenseInducing_of :
    IsDenseInducing (of : ProjectiveTensorProduct 𝕜 E F → CompletedProjectiveTensorProduct 𝕜 E F) :=
  Completion.isDenseInducing_coe

/-- The value at the image of `u` of the extension of the seminorm `p ⊗ q` is `(p ⊗ q) u`. -/
theorem completion_tensorSeminorm_of {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p)
    (hq : Continuous q) (u : ProjectiveTensorProduct 𝕜 E F) :
    (ProjectiveTensorProduct.seminormFamily 𝕜 E F (⟨p, hp⟩, ⟨q, hq⟩)).completion
      ((ProjectiveTensorProduct.withSeminorms 𝕜 E F).continuous_seminorm _) (of u) =
      tensorSeminorm p q u :=
  Seminorm.completion_coe _ _ u

/-- The pure tensors are additive in the first variable. -/
theorem add_tmul (x x' : E) (y : F) :
    (tmul (x + x') y : CompletedProjectiveTensorProduct 𝕜 E F) = tmul x y + tmul x' y := by
  rw [← of_tmul, ProjectiveTensorProduct.add_tmul, map_add]
  rfl

/-- The pure tensors are additive in the second variable. -/
theorem tmul_add (x : E) (y y' : F) :
    (tmul x (y + y') : CompletedProjectiveTensorProduct 𝕜 E F) = tmul x y + tmul x y' := by
  rw [← of_tmul, ProjectiveTensorProduct.tmul_add, map_add]
  rfl

/-- The pure tensors are homogeneous in the first variable. -/
theorem smul_tmul (c : 𝕜) (x : E) (y : F) :
    (tmul (c • x) y : CompletedProjectiveTensorProduct 𝕜 E F) = c • tmul x y := by
  rw [← of_tmul, ProjectiveTensorProduct.smul_tmul, map_smul]
  rfl

/-- The pure tensors are homogeneous in the second variable. -/
theorem tmul_smul (c : 𝕜) (x : E) (y : F) :
    (tmul x (c • y) : CompletedProjectiveTensorProduct 𝕜 E F) = c • tmul x y := by
  rw [← of_tmul, ProjectiveTensorProduct.tmul_smul, map_smul]
  rfl

/-- Continuous additive maps from the completed projective tensor product to a Hausdorff space
that agree on the pure tensors are equal. -/
theorem ext_tmul {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
    [FunLike H (CompletedProjectiveTensorProduct 𝕜 E F) G]
    [AddMonoidHomClass H (CompletedProjectiveTensorProduct 𝕜 E F) G]
    [ContinuousMapClass H (CompletedProjectiveTensorProduct 𝕜 E F) G] {T T' : H}
    (h : ∀ x y, T (tmul x y) = T' (tmul x y)) : T = T' := by
  have key : ∀ u : ProjectiveTensorProduct 𝕜 E F, T (of u) = T' (of u) := fun u => by
    induction u using ProjectiveTensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x y => exact h x y
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  exact DFunLike.ext T T' fun a => Completion.induction_on a
    (isClosed_eq (map_continuous T) (map_continuous T')) key

variable {E' F' E'' F'' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
  [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [AddCommGroup E''] [Module 𝕜 E'']
  [TopologicalSpace E''] [AddCommGroup F''] [Module 𝕜 F''] [TopologicalSpace F'']

/-- The map `f ⊗̂ g` between completed projective tensor products given by two continuous
linear maps `f : E → E'` and `g : F → F'`: the continuous extension to the completions of the
linear map `f ⊗ g` of the tensor products, which is continuous for the projective tensor
topologies. -/
noncomputable def mapCLM (f : E →L[𝕜] E') (g : F →L[𝕜] F') :
    CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E' F' :=
  (ProjectiveTensorProduct.map f g).completion

/-- The map `f ⊗̂ g` extends `f ⊗ g`. -/
theorem mapCLM_of (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : ProjectiveTensorProduct 𝕜 E F) :
    mapCLM f g (of u) = of (ProjectiveTensorProduct.map f g u) :=
  ContinuousLinearMap.completion_apply_coe _ u

/-- The map `f ⊗̂ g` sends the pure tensor `x ⊗ y` to `f x ⊗ g y`. -/
theorem mapCLM_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    mapCLM f g (tmul x y) = tmul (f x) (g y) := by
  rw [← of_tmul, mapCLM_of]
  rfl

/-- The map `f ⊗̂ g` is the only continuous linear map that sends each `x ⊗ y` to
`f x ⊗ g y`. -/
theorem eq_mapCLM_of_forall_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F')
    (T : CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E' F')
    (h : ∀ x y, T (tmul x y) = tmul (f x) (g y)) : T = mapCLM f g :=
  ext_tmul fun x y => (h x y).trans (mapCLM_tmul f g x y).symm

/-- The map `id ⊗̂ id` is the identity. -/
theorem mapCLM_id :
    mapCLM (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) :=
  (eq_mapCLM_of_forall_tmul _ _ _ fun _ _ => rfl).symm

/-- The maps `f ⊗̂ g` compose factor by factor. -/
theorem mapCLM_comp (f' : E' →L[𝕜] E'') (f : E →L[𝕜] E') (g' : F' →L[𝕜] F'') (g : F →L[𝕜] F') :
    mapCLM (f'.comp f) (g'.comp g) = (mapCLM f' g').comp (mapCLM f g) :=
  (eq_mapCLM_of_forall_tmul _ _ _ fun x y => by
    rw [ContinuousLinearMap.comp_apply, mapCLM_tmul, mapCLM_tmul]
    rfl).symm

end Basic

section RCLike

variable {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- For Hausdorff locally convex spaces over the real or the complex numbers, the projective
tensor product is a dense topological subspace of the completed projective tensor product. -/
theorem isDenseEmbedding_of [PolynormableSpace 𝕜 E] [T2Space E] [PolynormableSpace 𝕜 F]
    [T2Space F] :
    IsDenseEmbedding
      (of : ProjectiveTensorProduct 𝕜 E F → CompletedProjectiveTensorProduct 𝕜 E F) :=
  have : T2Space (ProjectiveTensorProduct 𝕜 E F) := ProjectiveTensorProduct.t2Space
  Completion.isDenseEmbedding_coe

/-- The universal property of the completed projective tensor product: a continuous bilinear
map `B` from two locally convex spaces to a complete Hausdorff locally convex space `G` factors
through a unique continuous linear map `T` on the completed projective tensor product, with
`T (x ⊗ y) = B x y`. -/
theorem existsUnique_lift [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F] [AddCommGroup G]
    [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [PolynormableSpace 𝕜 G] [CompleteSpace G]
    [T0Space G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F => B z.1 z.2) :
    ∃! T : CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] G, ∀ x y, T (tmul x y) = B x y := by
  have : ContinuousSMul 𝕜 G := (PolynormableSpace.withSeminorms 𝕜 G).continuousSMul
  have : UniformContinuousConstSMul 𝕜 G := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  let T₀ : ProjectiveTensorProduct 𝕜 E F →L[𝕜] G :=
    ⟨TensorProduct.lift B, (ProjectiveTensorProduct.continuous_lift_iff B).mpr hB⟩
  refine ⟨T₀.fromCompletion, fun x y => ?_, fun T hT => ?_⟩
  · exact (ContinuousLinearMap.fromCompletion_apply_coe T₀ _).trans (TensorProduct.lift.tmul x y)
  · refine ext_tmul fun x y => (hT x y).trans ?_
    exact ((ContinuousLinearMap.fromCompletion_apply_coe T₀ _).trans
      (TensorProduct.lift.tmul x y)).symm

end RCLike

end CompletedProjectiveTensorProduct
