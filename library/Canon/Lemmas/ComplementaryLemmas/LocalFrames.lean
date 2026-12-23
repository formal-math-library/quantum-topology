/-
Smooth vector bundles from local frames.
-/
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Vector bundles from local frames

Vector spaces `E b` at the points `b` of a manifold `B` with frames over open sets that cover `B`
are the fibres of a vector bundle, as smooth as the changes of frames.

* `LocalFrames`: the frames, as isomorphisms of the spaces `E b` with a fixed space `F`.
* `LocalFrames.prebundle`, `LocalFrames.isContMDiff`: the vector bundle.
* `LocalFrames.mdifferentiable_map`: a map of two such bundles is differentiable if its matrices in
  the frames are.
-/

open Set Topology Filter Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- **Local frames** of vector spaces `E b` at the points of a manifold: near every point, linear
isomorphisms of the `E b` with a fixed space `F`, such that the changes of frames are smooth. -/
structure LocalFrames {𝕜 EB HB B : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup EB]
    [NormedSpace 𝕜 EB] [TopologicalSpace HB] (IB : ModelWithCorners 𝕜 EB HB) [TopologicalSpace B]
    [ChartedSpace HB B] (n : WithTop ℕ∞) (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (E : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] where
  /-- The domain of the frame at a point. -/
  dom : B → Set B
  isOpen_dom : ∀ i, IsOpen (dom i)
  mem_dom : ∀ i, i ∈ dom i
  /-- The frame at a point. -/
  frame : ∀ i b, b ∈ dom i → (E b ≃L[𝕜] F)
  exists_change : ∀ i j, ∃ A : B → F →L[𝕜] F,
    ContMDiffOn IB 𝓘(𝕜, F →L[𝕜] F) n A (dom i ∩ dom j) ∧
      ∀ b (hi : b ∈ dom i) (hj : b ∈ dom j) v, A b v = frame j b hj ((frame i b hi).symm v)

namespace LocalFrames

variable {𝕜 EB HB B : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup EB]
  [NormedSpace 𝕜 EB] [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {n : WithTop ℕ∞} {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] (L : LocalFrames IB n F E)

open Classical in
/-- A frame as a trivialization. -/
def pretrivialization (i : B) : Pretrivialization F (π F E) where
  toFun x := (x.proj, if h : x.proj ∈ L.dom i then L.frame i x.proj h x.snd else 0)
  invFun p := ⟨p.1, if h : p.1 ∈ L.dom i then (L.frame i p.1 h).symm p.2 else 0⟩
  source := π F E ⁻¹' L.dom i
  target := L.dom i ×ˢ univ
  map_source' _ h := ⟨h, mem_univ _⟩
  map_target' _ h := h.1
  left_inv' x hx := by
    have h : x.proj ∈ L.dom i := hx
    simp [h]
  right_inv' p hp := by
    have h : p.1 ∈ L.dom i := hp.1
    simp [h]
  open_target := (L.isOpen_dom i).prod isOpen_univ
  baseSet := L.dom i
  open_baseSet := L.isOpen_dom i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The second entry of the trivialization of a frame. -/
theorem pretrivialization_apply {i b : B} (h : b ∈ L.dom i) (v : E b) :
    L.pretrivialization i ⟨b, v⟩ = (b, L.frame i b h v) :=
  Prod.ext rfl (dif_pos h)

/-- The inverse of the trivialization of a frame. -/
theorem pretrivialization_symm {i b : B} (h : b ∈ L.dom i) (v : F) :
    (L.pretrivialization i).symm b v = (L.frame i b h).symm v := by
  refine (L.frame i b h).injective ?_
  rw [(L.frame i b h).apply_symm_apply]
  have h1 := (L.pretrivialization i).apply_mk_symm (b := b) h v
  rw [pretrivialization_apply L h] at h1
  exact congrArg Prod.snd h1

/-- The trivializations of the frames are linear. -/
theorem isLinear_pretrivialization (i : B) : (L.pretrivialization i).IsLinear 𝕜 where
  linear b hb :=
    { map_add := fun x y => by
        have h : b ∈ L.dom i := hb
        rw [pretrivialization_apply L h, pretrivialization_apply L h, pretrivialization_apply L h]
        exact map_add _ _ _
      map_smul := fun c x => by
        have h : b ∈ L.dom i := hb
        rw [pretrivialization_apply L h, pretrivialization_apply L h]
        exact map_smul _ _ _ }

/-- **The vector bundle of local frames.** -/
def prebundle : VectorPrebundle 𝕜 F E where
  pretrivializationAtlas := range L.pretrivialization
  pretrivialization_linear' := by
    rintro _ ⟨i, rfl⟩
    exact L.isLinear_pretrivialization i
  pretrivializationAt := L.pretrivialization
  mem_base_pretrivializationAt := L.mem_dom
  pretrivialization_mem_atlas i := ⟨i, rfl⟩
  exists_coordChange := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨A, hA, hA'⟩ := L.exists_change i j
    refine ⟨A, hA.continuousOn, fun b hb v => ?_⟩
    rw [pretrivialization_symm L hb.1, pretrivialization_apply L hb.2]
    exact hA' b hb.1 hb.2 v
  totalSpaceMk_isInducing b := by
    have h : L.pretrivialization b ∘ TotalSpace.mk b =
        (fun v => (b, v)) ∘ L.frame b b (L.mem_dom b) :=
      funext fun v => L.pretrivialization_apply (L.mem_dom b) v
    rw [h]
    exact (isInducing_const_prod.2 IsInducing.id).comp
      (L.frame b b (L.mem_dom b)).toHomeomorph.isInducing

/-- The vector bundle of local frames is smooth. -/
theorem isContMDiff : L.prebundle.IsContMDiff IB n where
  exists_contMDiffCoordChange := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨A, hA, hA'⟩ := L.exists_change i j
    refine ⟨A, hA, fun b hb v => ?_⟩
    rw [pretrivialization_symm L hb.1, pretrivialization_apply L hb.2]
    exact hA' b hb.1 hb.2 v

section Map

variable {EB' HB' B' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B'] {F' : Type*}
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B' → Type*} [∀ b, AddCommGroup (E' b)]
  [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)] (L' : LocalFrames IB' n F' E')

/-- **A map of vector bundles is differentiable if its matrices in local frames are.** -/
theorem mdifferentiable_map {u : B → B'} (hu : MDifferentiable IB IB' u) (T : ∀ b, E b → E' (u b))
    (hT : ∀ i, ∃ A : B → F →L[𝕜] F', MDifferentiableAt IB 𝓘(𝕜, F →L[𝕜] F') A i ∧
      ∀ᶠ b in 𝓝 i, ∀ (h : b ∈ L.dom i) (h' : u b ∈ L'.dom (u i)) v,
        L'.frame (u i) (u b) h' (T b v) = A b (L.frame i b h v)) :
    letI := L.prebundle.totalSpaceTopology
    letI := L.prebundle.toFiberBundle
    letI := L'.prebundle.totalSpaceTopology
    letI := L'.prebundle.toFiberBundle
    MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F'))
      fun v : TotalSpace F E => (⟨u v.proj, T v.proj v.snd⟩ : TotalSpace F' E') := by
  let _ := L.prebundle.totalSpaceTopology
  let _ := L.prebundle.toFiberBundle
  let _ := L'.prebundle.totalSpaceTopology
  let _ := L'.prebundle.toFiberBundle
  intro x
  have h0 := (mdifferentiableAt_totalSpace (IB := IB) (IM := IB.prod 𝓘(𝕜, F)) (F := F)
    (E := E) id (x₀ := x)).1 mdifferentiableAt_id
  refine (mdifferentiableAt_totalSpace _ _).2 ⟨(hu _).comp x h0.1, ?_⟩
  obtain ⟨A, hA, hA'⟩ := hT x.proj
  have h1 : MDifferentiableAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F')
      (fun y : TotalSpace F E => A y.proj (trivializationAt F E x.proj y).2) x :=
    MDifferentiableAt.clm_apply (hA.comp x h0.1) h0.2
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ b in 𝓝 x.proj, u b ∈ L'.dom (u x.proj) :=
    (hu _).continuousAt.eventually ((L'.isOpen_dom _).mem_nhds (L'.mem_dom _))
  filter_upwards [h0.1.continuousAt.eventually hA', h0.1.continuousAt.eventually h2,
    h0.1.continuousAt.eventually ((L.isOpen_dom x.proj).mem_nhds (L.mem_dom x.proj))]
    with y h3 h4 h5
  have h6 := congrArg Prod.snd (L'.pretrivialization_apply h4 (T y.proj y.snd))
  have h7 := congrArg Prod.snd (L.pretrivialization_apply h5 y.snd)
  exact h6.trans ((h3 h5 h4 y.snd).trans (congrArg (A y.proj) h7.symm))

end Map

end LocalFrames

end ComplementaryLemmas
