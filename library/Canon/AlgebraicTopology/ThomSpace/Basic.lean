import Canon.Topology.VectorBundle.Trivialization

open Bundle Set Filter Topology

namespace Bundle

section VectorBundleMap

variable (R : Type*) {B₁ B₂ : Type*} (F₁ : Type*) (E₁ : B₁ → Type*) (F₂ : Type*)
  (E₂ : B₂ → Type*) [Semiring R] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)]
  [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module R (E₂ b)] [TopologicalSpace B₁] [TopologicalSpace B₂]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]

structure VectorBundleMap where
  baseMap : B₁ → B₂
  fiberMap : ∀ b, E₁ b →ₗ[R] E₂ (baseMap b)
  continuous_baseMap : Continuous baseMap
  continuous_toFun : Continuous fun x : TotalSpace F₁ E₁ =>
    TotalSpace.mk' F₂ (baseMap x.proj) (fiberMap x.proj x.snd)

variable {R F₁ E₁ F₂ E₂}

def VectorBundleMap.toFun (g : VectorBundleMap R F₁ E₁ F₂ E₂) :
    TotalSpace F₁ E₁ → TotalSpace F₂ E₂ :=
  fun x => TotalSpace.mk' F₂ (g.baseMap x.proj) (g.fiberMap x.proj x.snd)

variable (R F₁ E₁) in
def VectorBundleMap.id : VectorBundleMap R F₁ E₁ F₁ E₁ where
  baseMap := _root_.id
  fiberMap _ := LinearMap.id
  continuous_baseMap := continuous_id
  continuous_toFun := continuous_id

def VectorBundleMap.comp {B₃ F₃ : Type*} {E₃ : B₃ → Type*} [∀ b, AddCommMonoid (E₃ b)]
    [∀ b, Module R (E₃ b)] [TopologicalSpace B₃] [TopologicalSpace (TotalSpace F₃ E₃)]
    (g : VectorBundleMap R F₂ E₂ F₃ E₃) (h : VectorBundleMap R F₁ E₁ F₂ E₂) :
    VectorBundleMap R F₁ E₁ F₃ E₃ where
  baseMap := g.baseMap ∘ h.baseMap
  fiberMap b := g.fiberMap (h.baseMap b) ∘ₗ h.fiberMap b
  continuous_baseMap := g.continuous_baseMap.comp h.continuous_baseMap
  continuous_toFun := g.continuous_toFun.comp h.continuous_toFun

end VectorBundleMap

def ThomSpace {B : Type*} (F : Type*) (E : B → Type*) : Type _ :=
  Option (TotalSpace F E)

variable {B : Type*} (F : Type*) (E : B → Type*) [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

def IsFiberwiseBounded (C : Set (TotalSpace F E)) : Prop :=
  ∀ b : B, ∃ W ∈ 𝓝 b, ∃ K : Set F, IsCompact K ∧
    ∀ x ∈ C, x.proj ∈ W → (trivializationAt F E b x).2 ∈ K

instance ThomSpace.instTopologicalSpace : TopologicalSpace (ThomSpace F E) where
  IsOpen U := IsOpen ((some : TotalSpace F E → ThomSpace F E) ⁻¹' U) ∧
    (none ∈ U → IsFiberwiseBounded F E ((some : TotalSpace F E → ThomSpace F E) ⁻¹' U)ᶜ)
  isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨univ, univ_mem, ∅, isCompact_empty,
    fun _ hx _ => (hx trivial).elim⟩⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h b => by
    obtain ⟨W₁, h₁, K₁, hK₁, hC₁⟩ := hU.2 h.1 b
    obtain ⟨W₂, h₂, K₂, hK₂, hC₂⟩ := hV.2 h.2 b
    refine ⟨W₁ ∩ W₂, inter_mem h₁ h₂, K₁ ∪ K₂, hK₁.union hK₂, fun x hx hW => ?_⟩
    by_cases hxU : some x ∈ U
    · exact Or.inr (hC₂ x (fun hxV => hx ⟨hxU, hxV⟩) hW.2)
    · exact Or.inl (hC₁ x hxU hW.1)⟩
  isOpen_sUnion S hS := ⟨(congrArg IsOpen (preimage_sUnion (f := some) (s := S))).mpr
      (isOpen_biUnion fun U hU => (hS U hU).1),
    fun h b => by
      obtain ⟨U, hUS, hU⟩ := mem_sUnion.1 h
      obtain ⟨W, hW, K, hK, hC⟩ := (hS U hUS).2 hU b
      exact ⟨W, hW, K, hK, fun x hx => hC x fun hxU => hx (mem_sUnion.2 ⟨U, hUS, hxU⟩)⟩⟩

@[simp]
theorem ThomSpace.isOpen_iff (U : Set (ThomSpace F E)) :
    IsOpen U ↔ IsOpen ((some : TotalSpace F E → ThomSpace F E) ⁻¹' U) ∧
      (none ∈ U → IsFiberwiseBounded F E ((some : TotalSpace F E → ThomSpace F E) ⁻¹' U)ᶜ) :=
  Iff.rfl

noncomputable def thomDiagonal [∀ b, Nonempty (E b)] :
    ContinuousMap (ThomSpace F E) (ThomSpace F (Pullback (ContinuousMap.snd : C(B × B, B)) E))
    where
  toFun := Option.map fun x => ⟨(x.proj, x.proj), x.2⟩
  continuous_toFun := by
    refine continuous_def.2 fun U ⟨hU, hUinf⟩ => ⟨hU.preimage ?_, fun h b => ?_⟩
    · refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2 ?_
      exact ((FiberBundle.continuous_proj F E).prodMk
        (FiberBundle.continuous_proj F E)).prodMk continuous_id
    · obtain ⟨W, hW, K, hK, hC⟩ := hUinf h (b, b)
      exact ⟨(fun b' => (b', b')) ⁻¹' W,
        (continuous_id.prodMk continuous_id).continuousAt.preimage_mem_nhds hW, K, hK,
        fun x hx hxW => hC _ hx hxW⟩

end Bundle
