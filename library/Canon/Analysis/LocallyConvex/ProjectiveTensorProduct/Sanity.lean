/-
Tests for the projective tensor product and its completion.
-/
import Canon.Analysis.LocallyConvex.ProjectiveTensorProduct
import Canon.Lemmas.Analysis.ProjectiveTensor.Equiv
import Canon.Lemmas.Analysis.ProjectiveTensor.FiniteSequences

/-!
# Tests for `Canon.Analysis.LocallyConvex.ProjectiveTensorProduct`

* The seminorm `p ⊗ q`: it is the largest seminorm with `(p ⊗ q) (x ⊗ y) ≤ p x * q y`; over the
  real or the complex numbers `(p ⊗ q) (x ⊗ y) = p x * q y`; the tensor product of the norm of
  the ground field with `q` is `q`; values on `ℝ ⊗ ℝ`, where the infimum is not the sum of a
  given expression; compatibility with the exchange of the factors and with linear maps.
* The projective tensor product: the tensor product `(x, y) ↦ x ⊗ y` is continuous; a linear map
  to a locally convex space is continuous exactly when its bilinear map is, so the topology is
  the finest locally convex topology with a continuous tensor product; the space is locally
  convex, and Hausdorff when the factors are; unit and symmetry isomorphisms.
* The completed projective tensor product: it is a complete Hausdorff locally convex space; the
  projective tensor product maps onto a dense subspace with the induced topology, injectively
  when the factors are Hausdorff; continuous bilinear maps to complete Hausdorff locally convex
  spaces factor uniquely; `𝕜 ⊗̂ F` is `F` for `F` complete and Hausdorff, and `ℝ ⊗̂ ℝ` is `ℝ`;
  for the space `S` of the finitely supported real sequences `ℝ ⊗_π S` is not complete, so the
  completion changes the space, and the pure tensors `1 ⊗ eₙ` tend to `0` in `ℝ ⊗̂_π S`, so the
  topology of `S` enters.
* The map `f ⊗̂ g`: values on pure tensors, uniqueness, identities and composites.
-/

namespace ProjectiveTensorProductSanity

open scoped TensorProduct Topology

open CompletedProjectiveTensorProduct (tensorSeminorm)

/-! ### The seminorm `p ⊗ q` -/

section Seminorm

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F]

/-- The value of `p ⊗ q` at a pure tensor is at most the product of the values. -/
theorem tensorSeminorm_tmul_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    tensorSeminorm p q (x ⊗ₜ[𝕜] y) ≤ p x * q y :=
  CompletedProjectiveTensorProduct.tensorSeminorm_tmul_le p q x y

/-- The seminorm `p ⊗ q` is the largest seminorm on `E ⊗ F` whose value at each pure tensor
`x ⊗ y` is at most `p x * q y`. -/
theorem le_tensorSeminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (s : Seminorm 𝕜 (E ⊗[𝕜] F))
    (h : ∀ x y, s (x ⊗ₜ[𝕜] y) ≤ p x * q y) : s ≤ tensorSeminorm p q :=
  CompletedProjectiveTensorProduct.le_tensorSeminorm h

/-- The two properties above determine `p ⊗ q`. -/
theorem eq_tensorSeminorm_iff (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (t : Seminorm 𝕜 (E ⊗[𝕜] F)) :
    t = tensorSeminorm p q ↔ (∀ x y, t (x ⊗ₜ[𝕜] y) ≤ p x * q y) ∧
      ∀ s : Seminorm 𝕜 (E ⊗[𝕜] F), (∀ x y, s (x ⊗ₜ[𝕜] y) ≤ p x * q y) → s ≤ t := by
  constructor
  · rintro rfl
    exact ⟨CompletedProjectiveTensorProduct.tensorSeminorm_tmul_le p q,
      fun s hs => CompletedProjectiveTensorProduct.le_tensorSeminorm hs⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm (CompletedProjectiveTensorProduct.le_tensorSeminorm h1)
      (h2 _ (CompletedProjectiveTensorProduct.tensorSeminorm_tmul_le p q))

/-- The value of `p ⊗ q` at a sum `x₁ ⊗ y₁ + x₂ ⊗ y₂` is at most `p x₁ * q y₁ + p x₂ * q y₂`. -/
theorem tensorSeminorm_add_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x₁ x₂ : E) (y₁ y₂ : F) :
    tensorSeminorm p q (x₁ ⊗ₜ[𝕜] y₁ + x₂ ⊗ₜ[𝕜] y₂) ≤ p x₁ * q y₁ + p x₂ * q y₂ :=
  (map_add_le_add _ _ _).trans
    (add_le_add (CompletedProjectiveTensorProduct.tensorSeminorm_tmul_le p q x₁ y₁)
      (CompletedProjectiveTensorProduct.tensorSeminorm_tmul_le p q x₂ y₂))

/-- The tensor product of the norm of the ground field with a seminorm `q` is `q`. -/
theorem normSeminorm_tensorSeminorm (q : Seminorm 𝕜 F) (u : 𝕜 ⊗[𝕜] F) :
    tensorSeminorm (normSeminorm 𝕜 𝕜) q u = q (TensorProduct.lid 𝕜 F u) :=
  CompletedProjectiveTensorProduct.normSeminorm_tensorSeminorm q u

/-- The tensor product of a seminorm `p` with the norm of the ground field is `p`. -/
theorem tensorSeminorm_normSeminorm (p : Seminorm 𝕜 E) (u : E ⊗[𝕜] 𝕜) :
    tensorSeminorm p (normSeminorm 𝕜 𝕜) u = p (TensorProduct.rid 𝕜 E u) :=
  CompletedProjectiveTensorProduct.tensorSeminorm_normSeminorm p u

/-- The seminorm `q ⊗ p` is the seminorm `p ⊗ q` with the factors exchanged. -/
theorem tensorSeminorm_comm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) :
    tensorSeminorm q p (TensorProduct.comm 𝕜 E F u) = tensorSeminorm p q u :=
  CompletedProjectiveTensorProduct.tensorSeminorm_comm p q u

/-- The seminorm `p ⊗ q` is monotone in `p` and `q`. -/
theorem tensorSeminorm_mono {p p' : Seminorm 𝕜 E} {q q' : Seminorm 𝕜 F} (hp : p ≤ p')
    (hq : q ≤ q') : tensorSeminorm p q ≤ tensorSeminorm p' q' :=
  CompletedProjectiveTensorProduct.tensorSeminorm_mono hp hq

/-- Over the real or the complex numbers the value of `p ⊗ q` at a pure tensor `x ⊗ y` is
`p x * q y`. -/
theorem tensorSeminorm_tmul {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    tensorSeminorm p q (x ⊗ₜ[𝕜] y) = p x * q y :=
  CompletedProjectiveTensorProduct.tensorSeminorm_tmul p q x y

/-- A value on `ℝ ⊗ ℝ`: the tensor product of the absolute value with itself is `1` at
`1 ⊗ 1`, so `p ⊗ q` is not zero. -/
theorem tensorSeminorm_one_tmul_one :
    tensorSeminorm (normSeminorm ℝ ℝ) (normSeminorm ℝ ℝ) ((1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)) = 1 := by
  rw [CompletedProjectiveTensorProduct.normSeminorm_tensorSeminorm]
  simp

/-- A value on `ℝ ⊗ ℝ` where the infimum is smaller than the sum of the given expression: at
`2 ⊗ 3 - 1 ⊗ 1` the value is `5`, not `2 * 3 + 1 * 1`. -/
theorem tensorSeminorm_two_tmul_three_sub :
    tensorSeminorm (normSeminorm ℝ ℝ) (normSeminorm ℝ ℝ)
      ((2 : ℝ) ⊗ₜ[ℝ] (3 : ℝ) - (1 : ℝ) ⊗ₜ[ℝ] (1 : ℝ)) = 5 := by
  rw [CompletedProjectiveTensorProduct.normSeminorm_tensorSeminorm]
  norm_num

end Seminorm

/-! ### The projective tensor product `E ⊗_π F` -/

section Projective

variable {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup G] [Module 𝕜 G]
  [TopologicalSpace G]

/-- The seminorms `p ⊗ q`, for `p` and `q` continuous, are continuous on the projective tensor
product. -/
theorem continuous_tensorSeminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p)
    (hq : Continuous q) :
    Continuous fun u : ProjectiveTensorProduct 𝕜 E F => tensorSeminorm p q u :=
  ProjectiveTensorProduct.continuous_tensorSeminorm hp hq

/-- The tensor product `(x, y) ↦ x ⊗ y` is continuous into the projective tensor product. -/
theorem continuous_tmul [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Continuous fun z : E × F => (ProjectiveTensorProduct.tmul z.1 z.2 :
      ProjectiveTensorProduct 𝕜 E F) :=
  ProjectiveTensorProduct.continuous_tmul

/-- The universal property of the projective tensor topology: for locally convex spaces `E`,
`F`, `G`, the linear map of a bilinear map `B : E × F → G` is continuous on `E ⊗_π F` exactly
when `B` is continuous. -/
theorem continuous_lift_iff [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    [PolynormableSpace 𝕜 G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) :
    (Continuous fun u : ProjectiveTensorProduct 𝕜 E F => TensorProduct.lift B u) ↔
      Continuous fun z : E × F => B z.1 z.2 :=
  ProjectiveTensorProduct.continuous_lift_iff B

/-- The projective tensor topology is the finest locally convex topology on `E ⊗ F` for which
the tensor product `(x, y) ↦ x ⊗ y` is continuous: it is finer than every such topology. -/
theorem le_of_continuous_tmul [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    (t : TopologicalSpace (E ⊗[𝕜] F)) [PolynormableSpace 𝕜 (E ⊗[𝕜] F)]
    (h : Continuous fun z : E × F => z.1 ⊗ₜ[𝕜] z.2) :
    (inferInstance : TopologicalSpace (ProjectiveTensorProduct 𝕜 E F)) ≤ t := by
  have h' := (ProjectiveTensorProduct.continuous_lift_iff
    (TensorProduct.mk 𝕜 E F : E →ₗ[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F)).mpr h
  rw [TensorProduct.lift_mk] at h'
  exact continuous_id_iff_le.mp h'

/-- The projective tensor product is a locally convex space. -/
theorem polynormableSpace : PolynormableSpace 𝕜 (ProjectiveTensorProduct 𝕜 E F) :=
  (ProjectiveTensorProduct.withSeminorms 𝕜 E F).toPolynormableSpace

/-- The projective tensor product of two Hausdorff locally convex spaces is Hausdorff. -/
theorem t2Space [PolynormableSpace 𝕜 E] [T2Space E] [PolynormableSpace 𝕜 F] [T2Space F] :
    T2Space (ProjectiveTensorProduct 𝕜 E F) :=
  ProjectiveTensorProduct.t2Space

/-- The projective tensor product of the ground field with a locally convex space `F` is `F`,
by `c ⊗ y ↦ c • y`. -/
theorem exists_lid [PolynormableSpace 𝕜 F] :
    ∃ e : ProjectiveTensorProduct 𝕜 𝕜 F ≃L[𝕜] F,
      ∀ (c : 𝕜) (y : F), e (ProjectiveTensorProduct.tmul c y) = c • y :=
  ProjectiveTensorProduct.exists_lid

/-- The projective tensor product of a locally convex space `E` with the ground field is `E`,
by `x ⊗ c ↦ c • x`. -/
theorem exists_rid [PolynormableSpace 𝕜 E] :
    ∃ e : ProjectiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E,
      ∀ (x : E) (c : 𝕜), e (ProjectiveTensorProduct.tmul x c) = c • x :=
  ProjectiveTensorProduct.exists_rid

/-- The exchange of the factors is an isomorphism of projective tensor products. -/
theorem exists_comm :
    ∃ e : ProjectiveTensorProduct 𝕜 E F ≃L[𝕜] ProjectiveTensorProduct 𝕜 F E,
      ∀ (x : E) (y : F), e (ProjectiveTensorProduct.tmul x y) = ProjectiveTensorProduct.tmul y x :=
  ProjectiveTensorProduct.exists_comm

end Projective

/-! ### The completed projective tensor product `E ⊗̂_π F` -/

section Completed

variable {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The completed projective tensor product is complete. -/
theorem completeSpace : CompleteSpace (CompletedProjectiveTensorProduct 𝕜 E F) :=
  inferInstance

/-- The completed projective tensor product is Hausdorff. -/
theorem t2Space_completed : T2Space (CompletedProjectiveTensorProduct 𝕜 E F) :=
  inferInstance

/-- The completed projective tensor product is a topological vector space: addition and scalar
multiplication are continuous. -/
theorem isTopologicalAddGroup_and_continuousSMul :
    IsTopologicalAddGroup (CompletedProjectiveTensorProduct 𝕜 E F) ∧
      ContinuousSMul 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) :=
  ⟨inferInstance, CompletedProjectiveTensorProduct.continuousSMul⟩

/-- The completed projective tensor product is a locally convex space. -/
theorem polynormableSpace_completed :
    PolynormableSpace 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) :=
  CompletedProjectiveTensorProduct.polynormableSpace

/-- The projective tensor product maps onto a dense subspace of the completed projective tensor
product, and its topology is the induced one. -/
theorem isDenseInducing_of :
    IsDenseInducing (CompletedProjectiveTensorProduct.of :
      ProjectiveTensorProduct 𝕜 E F → CompletedProjectiveTensorProduct 𝕜 E F) :=
  CompletedProjectiveTensorProduct.isDenseInducing_of

/-- For Hausdorff locally convex spaces the projective tensor product is a dense topological
subspace of the completed projective tensor product: the canonical map is injective. -/
theorem isDenseEmbedding_of [PolynormableSpace 𝕜 E] [T2Space E] [PolynormableSpace 𝕜 F]
    [T2Space F] :
    IsDenseEmbedding (CompletedProjectiveTensorProduct.of :
      ProjectiveTensorProduct 𝕜 E F → CompletedProjectiveTensorProduct 𝕜 E F) :=
  CompletedProjectiveTensorProduct.isDenseEmbedding_of

/-- The extension to the completion of the seminorm `p ⊗ q` takes the value `(p ⊗ q) u` at the
image of `u`; these extensions define the topology of the completed projective tensor
product. -/
theorem completion_tensorSeminorm_of {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p)
    (hq : Continuous q) (u : ProjectiveTensorProduct 𝕜 E F) :
    (ProjectiveTensorProduct.seminormFamily 𝕜 E F (⟨p, hp⟩, ⟨q, hq⟩)).completion
      ((ProjectiveTensorProduct.withSeminorms 𝕜 E F).continuous_seminorm _)
      (CompletedProjectiveTensorProduct.of u) = tensorSeminorm p q u :=
  CompletedProjectiveTensorProduct.completion_tensorSeminorm_of hp hq u

/-- The universal property of the completed projective tensor product: a continuous bilinear
map from `E × F` to a complete Hausdorff locally convex space `G` factors through a unique
continuous linear map on `E ⊗̂_π F`. -/
theorem existsUnique_lift [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F] [AddCommGroup G]
    [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [PolynormableSpace 𝕜 G] [CompleteSpace G]
    [T0Space G] (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F => B z.1 z.2) :
    ∃! T : CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] G,
      ∀ x y, T (CompletedProjectiveTensorProduct.tmul x y) = B x y :=
  CompletedProjectiveTensorProduct.existsUnique_lift B hB

/-- The pure tensors `x ⊗ y` of the completed projective tensor product are bilinear in `x`
and `y`. -/
theorem tmul_bilinear (c : 𝕜) (x x' : E) (y y' : F) :
    (CompletedProjectiveTensorProduct.tmul (x + x') y : CompletedProjectiveTensorProduct 𝕜 E F) =
        CompletedProjectiveTensorProduct.tmul x y + CompletedProjectiveTensorProduct.tmul x' y ∧
      (CompletedProjectiveTensorProduct.tmul x (y + y') :
        CompletedProjectiveTensorProduct 𝕜 E F) =
        CompletedProjectiveTensorProduct.tmul x y + CompletedProjectiveTensorProduct.tmul x y' ∧
      (CompletedProjectiveTensorProduct.tmul (c • x) y : CompletedProjectiveTensorProduct 𝕜 E F) =
        c • CompletedProjectiveTensorProduct.tmul x y ∧
      (CompletedProjectiveTensorProduct.tmul x (c • y) : CompletedProjectiveTensorProduct 𝕜 E F) =
        c • CompletedProjectiveTensorProduct.tmul x y :=
  ⟨CompletedProjectiveTensorProduct.add_tmul x x' y,
    CompletedProjectiveTensorProduct.tmul_add x y y',
    CompletedProjectiveTensorProduct.smul_tmul c x y,
    CompletedProjectiveTensorProduct.tmul_smul c x y⟩

/-- Real example: the completed projective tensor product of the ground field with a complete
Hausdorff locally convex space `F` is `F`, by `c ⊗ y ↦ c • y`. -/
theorem exists_lid_completed {F : Type*} [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [IsUniformAddGroup F] [PolynormableSpace 𝕜 F] [CompleteSpace F] [T0Space F] :
    ∃ e : CompletedProjectiveTensorProduct 𝕜 𝕜 F ≃L[𝕜] F,
      ∀ (c : 𝕜) (y : F), e (CompletedProjectiveTensorProduct.tmul c y) = c • y :=
  CompletedProjectiveTensorProduct.exists_lid

/-- Real example: the completed projective tensor product of a complete Hausdorff locally
convex space `E` with the ground field is `E`, by `x ⊗ c ↦ c • x`. -/
theorem exists_rid_completed {E : Type*} [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [PolynormableSpace 𝕜 E] [CompleteSpace E] [T0Space E] :
    ∃ e : CompletedProjectiveTensorProduct 𝕜 E 𝕜 ≃L[𝕜] E,
      ∀ (x : E) (c : 𝕜), e (CompletedProjectiveTensorProduct.tmul x c) = c • x :=
  CompletedProjectiveTensorProduct.exists_rid

/-- The exchange of the factors is an isomorphism of completed projective tensor products. -/
theorem exists_comm_completed :
    ∃ e : CompletedProjectiveTensorProduct 𝕜 E F ≃L[𝕜] CompletedProjectiveTensorProduct 𝕜 F E,
      ∀ (x : E) (y : F), e (CompletedProjectiveTensorProduct.tmul x y) =
        CompletedProjectiveTensorProduct.tmul y x :=
  CompletedProjectiveTensorProduct.exists_comm

/-- Real example: `ℝ ⊗̂_π ℝ` is `ℝ`, the pure tensor `x ⊗ y` being the product `x * y`. -/
theorem exists_equiv_real :
    ∃ e : CompletedProjectiveTensorProduct ℝ ℝ ℝ ≃L[ℝ] ℝ,
      ∀ x y : ℝ, e (CompletedProjectiveTensorProduct.tmul x y) = x * y :=
  CompletedProjectiveTensorProduct.exists_lid

/-- The completed projective tensor product `ℝ ⊗̂_π ℝ` is not zero: `1 ⊗ 1 ≠ 0`. -/
theorem tmul_one_one_ne_zero :
    (CompletedProjectiveTensorProduct.tmul (1 : ℝ) (1 : ℝ) :
      CompletedProjectiveTensorProduct ℝ ℝ ℝ) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_equiv_real
  intro h
  have h1 := he 1 1
  rw [h, map_zero] at h1
  norm_num at h1

/-- The completion is needed: for the space `S` of the finitely supported real sequences, a
subspace of the space of all the real sequences with the topology of pointwise convergence, the
projective tensor product `ℝ ⊗_π S` is not complete. -/
theorem not_completeSpace_projective_finsupp :
    ¬ CompleteSpace (ProjectiveTensorProduct ℝ ℝ
      (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ))) := by
  intro h
  have hS : IsUniformAddGroup (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)) :=
    (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)).toAddSubgroup.isUniformAddGroup
  obtain ⟨e, -⟩ := ProjectiveTensorProduct.exists_lid (𝕜 := ℝ)
    (F := LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ))
  exact Finsupp.not_completeSpace_range_lcoeFun
    ((completeSpace_congr (e := e.toEquiv) e.isUniformEmbedding).mp h)

/-- For the same space `S` the completed projective tensor product `ℝ ⊗̂_π S` is complete, so
it is not the projective tensor product `ℝ ⊗_π S`. -/
theorem completeSpace_real_finsupp :
    CompleteSpace (CompletedProjectiveTensorProduct ℝ ℝ
      (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ))) :=
  inferInstance

/-- The completion adds points: not every element of `ℝ ⊗̂_π S` is a pure tensor `c ⊗ y`, while
every element of the tensor product `ℝ ⊗ S` is one. -/
theorem exists_forall_tmul_ne_finsupp :
    ∃ z : CompletedProjectiveTensorProduct ℝ ℝ
        (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)),
      ∀ (c : ℝ) (y : LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)),
        CompletedProjectiveTensorProduct.tmul c y ≠ z := by
  by_contra h
  push Not at h
  refine not_completeSpace_projective_finsupp ?_
  have hsurj : Function.Surjective ((↑) : ProjectiveTensorProduct ℝ ℝ
      (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)) →
      UniformSpace.Completion (ProjectiveTensorProduct ℝ ℝ
        (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ)))) := fun z =>
    let ⟨c, y, hz⟩ := h z
    ⟨ProjectiveTensorProduct.tmul c y, hz⟩
  rw [completeSpace_iff_isComplete_range (UniformSpace.Completion.isUniformInducing_coe _),
    hsurj.range_eq]
  exact completeSpace_iff_isComplete_univ.mp inferInstance

/-- The topologies of the factors enter the projective tensor topology: in the space `S` of the
finitely supported real sequences, with the topology of pointwise convergence, the sequences
`eₙ` whose only non-zero entry is `1` at `n` tend to `0`, and so the pure tensors `1 ⊗ eₙ` tend
to `0` in `ℝ ⊗̂_π S`.  For a topology defined by all the seminorms `p ⊗ q`, with `q` not
continuous, they would not: the sum of the entries is a linear form on `S` with value `1` at
each `eₙ`. -/
theorem tendsto_tmul_single :
    Filter.Tendsto (fun n : ℕ => (CompletedProjectiveTensorProduct.tmul (1 : ℝ)
      (LinearMap.rangeRestrict (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ) (Finsupp.single n 1)) :
        CompletedProjectiveTensorProduct ℝ ℝ
          (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ))))
      Filter.atTop (𝓝 0) := by
  have he : Filter.Tendsto (fun n : ℕ =>
      LinearMap.rangeRestrict (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ) (Finsupp.single n 1))
      Filter.atTop (𝓝 0) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    change (0 : ℝ) = (Finsupp.single n (1 : ℝ) : ℕ →₀ ℝ) i
    rw [Finsupp.single_apply, if_neg (ne_of_gt hn)]
  have hc := (CompletedProjectiveTensorProduct.of (𝕜 := ℝ) (E := ℝ)
    (F := LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ))).continuous.comp
      ProjectiveTensorProduct.continuous_tmul
  have h := (hc.tendsto ((1 : ℝ), 0)).comp (tendsto_const_nhds.prodMk_nhds he)
  have h0 : (ProjectiveTensorProduct.tmul (1 : ℝ) 0 : ProjectiveTensorProduct ℝ ℝ
      (LinearMap.range (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ))) = 0 :=
    TensorProduct.tmul_zero _ _
  rw [Function.comp_apply, h0, map_zero] at h
  exact h

end Completed

/-! ### The map `f ⊗̂ g` -/

section Map

variable {𝕜 E F E' F' E'' F'' : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup E']
  [Module 𝕜 E'] [TopologicalSpace E'] [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']
  [AddCommGroup E''] [Module 𝕜 E''] [TopologicalSpace E''] [AddCommGroup F''] [Module 𝕜 F'']
  [TopologicalSpace F'']

/-- The map `f ⊗̂ g` sends the pure tensor `x ⊗ y` to `f x ⊗ g y`. -/
theorem mapCLM_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F') (x : E) (y : F) :
    CompletedProjectiveTensorProduct.mapCLM f g (CompletedProjectiveTensorProduct.tmul x y) =
      CompletedProjectiveTensorProduct.tmul (f x) (g y) :=
  CompletedProjectiveTensorProduct.mapCLM_tmul f g x y

/-- The map `f ⊗̂ g` extends the tensor product of `f` and `g`. -/
theorem mapCLM_of (f : E →L[𝕜] E') (g : F →L[𝕜] F') (u : E ⊗[𝕜] F) :
    CompletedProjectiveTensorProduct.mapCLM f g (CompletedProjectiveTensorProduct.of u) =
      CompletedProjectiveTensorProduct.of (TensorProduct.map f.toLinearMap g.toLinearMap u) :=
  CompletedProjectiveTensorProduct.mapCLM_of f g u

/-- The map `f ⊗̂ g` is the only continuous linear map with these values on the pure tensors:
it is the continuous extension of `f ⊗ g`. -/
theorem eq_mapCLM_of_forall_tmul (f : E →L[𝕜] E') (g : F →L[𝕜] F')
    (T : CompletedProjectiveTensorProduct 𝕜 E F →L[𝕜] CompletedProjectiveTensorProduct 𝕜 E' F')
    (h : ∀ x y, T (CompletedProjectiveTensorProduct.tmul x y) =
      CompletedProjectiveTensorProduct.tmul (f x) (g y)) :
    T = CompletedProjectiveTensorProduct.mapCLM f g :=
  CompletedProjectiveTensorProduct.eq_mapCLM_of_forall_tmul f g T h

/-- The map `id ⊗̂ id` is the identity. -/
theorem mapCLM_id :
    CompletedProjectiveTensorProduct.mapCLM (ContinuousLinearMap.id 𝕜 E)
      (ContinuousLinearMap.id 𝕜 F) =
      ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensorProduct 𝕜 E F) :=
  CompletedProjectiveTensorProduct.mapCLM_id

/-- The maps `f ⊗̂ g` compose factor by factor. -/
theorem mapCLM_comp (f' : E' →L[𝕜] E'') (f : E →L[𝕜] E') (g' : F' →L[𝕜] F'') (g : F →L[𝕜] F') :
    CompletedProjectiveTensorProduct.mapCLM (f'.comp f) (g'.comp g) =
      (CompletedProjectiveTensorProduct.mapCLM f' g').comp
        (CompletedProjectiveTensorProduct.mapCLM f g) :=
  CompletedProjectiveTensorProduct.mapCLM_comp f' f g' g

/-- A value: on `ℝ ⊗̂ ℝ` the map `(2 •) ⊗̂ (3 •)` is multiplication by `6`. -/
theorem mapCLM_two_three :
    CompletedProjectiveTensorProduct.mapCLM ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) =
      (6 : ℝ) • ContinuousLinearMap.id ℝ (CompletedProjectiveTensorProduct ℝ ℝ ℝ) := by
  symm
  refine CompletedProjectiveTensorProduct.eq_mapCLM_of_forall_tmul _ _ _ fun x y => ?_
  change (6 : ℝ) • (CompletedProjectiveTensorProduct.tmul x y :
      CompletedProjectiveTensorProduct ℝ ℝ ℝ) =
    CompletedProjectiveTensorProduct.tmul ((2 : ℝ) • x) ((3 : ℝ) • y)
  rw [CompletedProjectiveTensorProduct.smul_tmul, CompletedProjectiveTensorProduct.tmul_smul,
    smul_smul]
  norm_num

end Map

end ProjectiveTensorProductSanity
