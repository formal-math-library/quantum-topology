/-
Completed projective tensor products with relations.
-/
import Canon.Lemmas.Analysis.ProjectiveTensor.Completion
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Completed projective tensor products with relations

The projective tensor product `E ⊗_π F` of two locally convex spaces over the real or the complex
numbers, divided by a subspace `N` of relations, and completed: this is how the completed projective
tensor product over an algebra comes from the one over the numbers.

* `ProjectiveTensorProduct.Modulo N`: the quotient of `E ⊗_π F` by `N`.
* `CompletedProjectiveTensorProduct.Modulo N`: its completion, with the pure tensors `Modulo.tmul`.
* `CompletedProjectiveTensorProduct.Modulo.lift`: the continuous linear map of a continuous bilinear
  map that respects the relations, and `Modulo.hom_ext`: it is the only one.
* `CompletedProjectiveTensorProduct.Modulo.eventually_forall_seminorm_le`: families of linear maps
  that are small near zero.
-/

noncomputable section

open UniformSpace
open scoped Topology TensorProduct

variable {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [AddCommGroup G] [Module 𝕜 G]

namespace ProjectiveTensorProduct

/-- The projective tensor product modulo the relations `N`. -/
abbrev Modulo (N : Submodule 𝕜 (ProjectiveTensorProduct 𝕜 E F)) : Type _ :=
  ProjectiveTensorProduct 𝕜 E F ⧸ N

namespace Modulo

variable (N : Submodule 𝕜 (ProjectiveTensorProduct 𝕜 E F))

instance : UniformSpace (Modulo N) := IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (Modulo N) := isUniformAddGroup_of_addCommGroup

instance : UniformContinuousConstSMul 𝕜 (Modulo N) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 _

/-- The class of an element of the projective tensor product. -/
def mk : ProjectiveTensorProduct 𝕜 E F →L[𝕜] Modulo N := ⟨N.mkQ, N.continuous_mkQ⟩

theorem mk_surjective : Function.Surjective (mk N) := N.mkQ_surjective

theorem isOpenMap_mk : IsOpenMap (mk N) := N.isOpenMap_mkQ

theorem mk_eq_zero {u : ProjectiveTensorProduct 𝕜 E F} (hu : u ∈ N) : mk N u = 0 :=
  (Submodule.Quotient.mk_eq_zero N).2 hu

open scoped ComplexOrder in
instance : PolynormableSpace 𝕜 (Modulo N) := by
  let := Module.compHom (ProjectiveTensorProduct 𝕜 E F) (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 (ProjectiveTensorProduct 𝕜 E F) := .of_algebraMap_smul fun _ _ => rfl
  have : LocallyConvexSpace ℝ (ProjectiveTensorProduct 𝕜 E F) :=
    (withSeminorms 𝕜 E F).toLocallyConvexSpace
  have : LocallyConvexSpace ℝ (Modulo N) := by
    refine (locallyConvexSpace_iff_exists_convex_subset_zero ℝ _).2 fun W hW => ?_
    have h0 : mk N ⁻¹' W ∈ 𝓝 (0 : ProjectiveTensorProduct 𝕜 E F) :=
      (mk N).continuous.continuousAt (by rwa [map_zero])
    obtain ⟨K, hK, hc, hKW⟩ := (locallyConvexSpace_iff_exists_convex_subset_zero ℝ _).1 this _ h0
    refine ⟨mk N '' K, ?_, hc.linear_image ((mk N).toLinearMap.restrictScalars ℝ),
      Set.image_subset_iff.2 hKW⟩
    have h := (isOpenMap_mk N).image_mem_nhds hK
    rwa [map_zero] at h
  have := (withSeminorms 𝕜 E F).continuousSMul
  have := IsScalarTower.continuousSMul (M := ℝ) (N := 𝕜) (α := Modulo N)
  have : LocallyConvexSpace 𝕜 (Modulo N) :=
    ⟨fun x => (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).congr
      (fun _ => and_congr_right fun _ => convex_RCLike_iff_convex_real.symm) fun _ _ => rfl⟩
  exact LocallyConvexSpace.toPolynormableSpace

end Modulo

end ProjectiveTensorProduct

namespace CompletedProjectiveTensorProduct

/-- The completed projective tensor product modulo the relations `N`: the completion of the quotient
by `N` of the projective tensor product. -/
abbrev Modulo (N : Submodule 𝕜 (ProjectiveTensorProduct 𝕜 E F)) : Type _ :=
  Completion (ProjectiveTensorProduct.Modulo N)

namespace Modulo

variable (N : Submodule 𝕜 (ProjectiveTensorProduct 𝕜 E F))

instance : PolynormableSpace 𝕜 (Modulo N) :=
  (PolynormableSpace.withSeminorms 𝕜
    (ProjectiveTensorProduct.Modulo N)).completion.toPolynormableSpace

instance : ContinuousSMul 𝕜 (Modulo N) :=
  (PolynormableSpace.withSeminorms 𝕜 (ProjectiveTensorProduct.Modulo N)).completion.continuousSMul

/-- The class of an element of the projective tensor product. -/
def of : ProjectiveTensorProduct 𝕜 E F →L[𝕜] Modulo N where
  toFun u := (ProjectiveTensorProduct.Modulo.mk N u : Completion _)
  map_add' u v := by rw [map_add, Completion.coe_add]
  map_smul' c u := by rw [map_smul, Completion.coe_smul]; rfl
  cont := (Completion.continuous_coe _).comp (ProjectiveTensorProduct.Modulo.mk N).continuous

/-- The pure tensor of `x` and `y`. -/
def tmul (x : E) (y : F) : Modulo N := of N (.tmul x y)

theorem denseRange_of : DenseRange (of N) :=
  Completion.denseRange_coe.comp (ProjectiveTensorProduct.Modulo.mk_surjective N).denseRange
    (Completion.continuous_coe _)

theorem of_eq_zero {u : ProjectiveTensorProduct 𝕜 E F} (hu : u ∈ N) : of N u = 0 :=
  (congrArg _ (ProjectiveTensorProduct.Modulo.mk_eq_zero N hu)).trans Completion.coe_zero

theorem continuous_tmul [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] :
    Continuous fun z : E × F => tmul N z.1 z.2 :=
  (of N).continuous.comp ProjectiveTensorProduct.continuous_tmul

/-- The pure tensors as a bilinear map. -/
def tmulHom : E →ₗ[𝕜] F →ₗ[𝕜] Modulo N :=
  (TensorProduct.mk 𝕜 E F).compr₂ (of N).toLinearMap

theorem tmulHom_apply (x : E) (y : F) : tmulHom N x y = tmul N x y := rfl

/-- A closed condition that is stable under addition and holds for the pure tensors always holds. -/
theorem induction_on {P : Modulo N → Prop} (t : Modulo N) (hP : IsClosed {t | P t})
    (h : ∀ x y, P (tmul N x y)) (h' : ∀ t t', P t → P t' → P (t + t')) : P t := by
  refine (denseRange_of N).induction_on t hP fun u => ?_
  induction u using ProjectiveTensorProduct.induction_on with
  | zero => simpa only [← tmulHom_apply, map_zero] using h 0 0
  | tmul x y => exact h x y
  | add u v hu hv => simpa only [map_add] using h' _ _ hu hv

/-- Continuous linear maps that agree on the pure tensors are equal. -/
theorem hom_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [T2Space G]
    {L L' : Modulo N →L[𝕜] G} (h : ∀ x y, L (tmul N x y) = L' (tmul N x y)) : L = L' :=
  ContinuousLinearMap.ext fun t => induction_on N t (isClosed_eq L.continuous L'.continuous) h
    fun t t' e e' => by rw [map_add, map_add, e, e']

section Lift

variable {N} [UniformSpace G] [IsUniformAddGroup G] [PolynormableSpace 𝕜 G] [CompleteSpace G]
  [T0Space G] [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]

/-- The continuous linear map on the completed projective tensor product of a continuous bilinear
map that respects the relations. -/
def lift (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F => B z.1 z.2)
    (hN : N ≤ LinearMap.ker (TensorProduct.lift B)) : Modulo N →L[𝕜] G :=
  have := (PolynormableSpace.withSeminorms 𝕜 G).continuousSMul
  have : UniformContinuousConstSMul 𝕜 G := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  ContinuousLinearMap.fromCompletion
    (⟨N.liftQ (TensorProduct.lift B) hN, N.isQuotientMap_mkQ.continuous_iff.2
      ((ProjectiveTensorProduct.continuous_lift_iff B).2 hB)⟩ :
        ProjectiveTensorProduct.Modulo N →L[𝕜] G)

theorem lift_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous fun z : E × F => B z.1 z.2)
    (hN : N ≤ LinearMap.ker (TensorProduct.lift B)) (x : E) (y : F) :
    lift B hB hN (tmul N x y) = B x y :=
  have := (PolynormableSpace.withSeminorms 𝕜 G).continuousSMul
  have : UniformContinuousConstSMul 𝕜 G := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  (ContinuousLinearMap.fromCompletion_apply_coe _ _).trans (TensorProduct.lift.tmul x y)

end Lift

variable {N} in
/-- Linear maps that are bounded together on the pure tensors are small together near zero. -/
theorem eventually_forall_seminorm_le [TopologicalSpace G] {ι : Type*} {r : Seminorm 𝕜 G}
    (hr : Continuous r) {L : ι → Modulo N →L[𝕜] G} {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (h : ∀ i x y, r (L i (tmul N x y)) ≤ p x * q y) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Modulo N), ∀ i, r (L i t) ≤ ε := by
  let W : Set (ProjectiveTensorProduct 𝕜 E F) := {u | tensorSeminorm p q u < ε}
  have hW : W ∈ 𝓝 0 := (ProjectiveTensorProduct.continuous_tensorSeminorm hp hq).continuousAt
    |>.eventually_lt continuousAt_const ((map_zero (tensorSeminorm p q)).trans_lt hε)
  have h1 := (ProjectiveTensorProduct.Modulo.isOpenMap_mk N).image_mem_nhds hW
  rw [map_zero] at h1
  have h2 := Completion.isDenseInducing_coe.closure_image_mem_nhds h1
  rw [Completion.coe_zero] at h2
  refine Filter.mem_of_superset h2 (closure_minimal ?_ ?_)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ i
    exact (le_tensorSeminorm (s := r.comp ((L i).comp (of N)).toLinearMap) (h i) u).trans hu.le
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hr.comp (L i).continuous) continuous_const

end Modulo

end CompletedProjectiveTensorProduct

end
