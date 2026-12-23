/-
The vector bundle over a collapsed space to which a bundle with a frame descends.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FrameCoordinates
import Canon.Lemmas.KTheory.Collapse

/-!
# Collapsing a vector bundle along a frame

Let `V` be a vector bundle over a space `X` with a continuous frame over a neighbourhood of a closed
subset `A`.  When `A` is collapsed to a point, the frame identifies the fibres over `A` with each
other, and `V` descends to a vector bundle over the collapsed space `X/A`.
-/

open Bundle Set Topology KTheory
open scoped Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

section Collapse

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- A set of the collapsed space is open exactly when its preimage is. -/
theorem isOpen_collapse_iff {O : Set (Collapse X A)} :
    IsOpen O ↔ IsOpen (collapseIncl A ⁻¹' O) := by
  have h : IsQuotientMap (Quot.mk (collapseRel X A) : X ⊕ PUnit.{1} → Collapse X A) :=
    isQuotientMap_quot_mk
  exact h.isOpen_preimage.symm.trans
    (isOpen_sum_iff.trans (and_iff_left (isOpen_discrete _)))

/-- Two points have the same image in the collapsed space exactly when they are equal or both lie in
the collapsed set. -/
theorem collapseIncl_eq_iff {x y : X} :
    collapseIncl A x = collapseIncl A y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) :=
  (collapse_mk_eq_iff _ _).trans (or_congr_left Sum.inl_injective.eq_iff)

/-- A point goes to the base point exactly when it lies in the collapsed set. -/
theorem collapseIncl_eq_point_iff {x : X} : collapseIncl A x = collapsePoint A ↔ x ∈ A :=
  ⟨fun h => ((collapse_mk_eq_iff _ _).1 h).elim (fun e => by cases e) fun r => r.1,
    collapseIncl_of_mem⟩

open Classical in
/-- The point of `X` over a point of the collapsed space other than the base point. -/
def collapseIndex : Collapse X A → Option X :=
  collapseLift (fun x => if x ∈ A then none else some x) none fun _ hx => if_pos hx

/-- Over the image of a point of the collapsed set there is no distinguished point. -/
theorem collapseIndex_of_mem {x : X} (hx : x ∈ A) : collapseIndex (collapseIncl A x) = none :=
  if_pos hx

/-- Over the image of another point there is that point. -/
theorem collapseIndex_of_notMem {x : X} (hx : x ∉ A) :
    collapseIndex (collapseIncl A x) = some x :=
  if_neg hx

/-- The inclusion of the complement of a closed set in the collapsed space is an open embedding. -/
theorem isOpenEmbedding_collapseIncl (hA : IsClosed A) :
    IsOpenEmbedding fun x : ↥(Aᶜ) => collapseIncl A (x : X) := by
  refine .of_continuous_injective_isOpenMap
    ((collapseIncl A).continuous.comp continuous_subtype_val) (fun x y h => ?_) fun O hO => ?_
  · exact Subtype.ext ((collapseIncl_eq_iff.1 h).resolve_right fun h => x.2 h.1)
  · have h : collapseIncl A ⁻¹' ((fun x : ↥(Aᶜ) => collapseIncl A (x : X)) '' O) =
        Subtype.val '' O := by
      ext x
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, (collapseIncl_eq_iff.1 h).resolve_right fun h => y.2 h.1⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rw [isOpen_collapse_iff, h]
    exact hA.isOpen_compl.isOpenMap_subtype_val _ hO

end Collapse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type} [TopologicalSpace X] {A : Set X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [FiniteDimensional 𝕜 G]

variable (𝕜 A F V G) in
/-- Continuous frames of a vector bundle over an open cover: one over a neighbourhood of `A`, the
others off `A`. -/
structure FrameCover where
  /-- The open sets of the cover. -/
  U : Option X → Set X
  /-- The frames, as linear isomorphisms onto the fibres. -/
  g : Option X → ∀ x, G ≃ₗ[𝕜] V x
  isOpen_U : ∀ i, IsOpen (U i)
  subset_none : A ⊆ U none
  notMem_some : ∀ x, ∀ a ∈ A, a ∉ U (some x)
  mem_some : ∀ x ∉ A, x ∈ U (some x)
  continuousOn_g : ∀ i v, ContinuousOn (fun x => TotalSpace.mk' F x (g i x v)) (U i)

namespace FrameCover

variable (c : FrameCover 𝕜 A F V G)

/-- The change from one frame to another. -/
def change (i j : Option X) (x : X) : G →L[𝕜] G :=
  (((c.g i x).trans (c.g j x).symm).toContinuousLinearEquiv : G →L[𝕜] G)

/-- The change of frames is continuous. -/
theorem continuousOn_change (i j : Option X) : ContinuousOn (c.change i j) (c.U i ∩ c.U j) := by
  refine continuousOn_clm_apply.2 fun v x hx => ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.comp (g := fun p : TotalSpace F V => (c.g j p.proj).symm p.2)
    (f := fun x => TotalSpace.mk' F x (c.g i x v))
    (continuousAt_frame_symm (c.isOpen_U j) (c.g j) (c.continuousOn_g j) hx.2)
    ((c.continuousOn_g i v).continuousAt ((c.isOpen_U i).mem_nhds hx.1))

/-- The open sets of the collapsed space: the image of a member of the cover, with the base point
for the neighbourhood of the collapsed set. -/
def baseSet (i : Option X) : Set (Collapse X A) :=
  {y | (∃ x ∈ c.U i, collapseIncl A x = y) ∨ i = none ∧ y = collapsePoint A}

omit [CompleteSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [FiniteDimensional 𝕜 G] in
/-- The image of a point lies in the open set of a member of the cover exactly when the point lies
in that member. -/
theorem collapseIncl_mem_baseSet {i : Option X} {x : X} :
    collapseIncl A x ∈ c.baseSet i ↔ x ∈ c.U i := by
  constructor
  · rintro (⟨y, hy, h⟩ | ⟨rfl, h⟩)
    · rcases collapseIncl_eq_iff.1 h with rfl | ⟨hyA, hxA⟩
      · exact hy
      · cases i with
        | none => exact c.subset_none hxA
        | some z => exact absurd hy (c.notMem_some z y hyA)
    · exact c.subset_none (collapseIncl_eq_point_iff.1 h)
  · exact fun h => Or.inl ⟨x, h, rfl⟩

omit [CompleteSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [FiniteDimensional 𝕜 G] in
/-- The base point lies only in the open set of the neighbourhood of the collapsed set. -/
theorem collapsePoint_mem_baseSet {i : Option X} : collapsePoint A ∈ c.baseSet i ↔ i = none := by
  constructor
  · rintro (⟨x, hx, h⟩ | h)
    · cases i with
      | none => rfl
      | some z => exact absurd hx (c.notMem_some z x (collapseIncl_eq_point_iff.1 h))
    · exact h.1
  · exact fun h => Or.inr ⟨h, rfl⟩

/-- The vector bundle over the collapsed space given by frames: over the image of a member of the
cover it has the frame of that member. -/
def core (hA : IsClosed A) : VectorBundleCore 𝕜 (Collapse X A) G (Option X) where
  baseSet := c.baseSet
  isOpen_baseSet i := by
    have h : collapseIncl A ⁻¹' c.baseSet i = c.U i := ext fun x => c.collapseIncl_mem_baseSet
    rw [isOpen_collapse_iff, h]
    exact c.isOpen_U i
  indexAt := collapseIndex
  mem_baseSet_at := by
    refine collapse_cases (fun x => ?_) (c.collapsePoint_mem_baseSet.2 rfl)
    by_cases hx : x ∈ A
    · rw [collapseIndex_of_mem hx, c.collapseIncl_mem_baseSet]
      exact c.subset_none hx
    · rw [collapseIndex_of_notMem hx, c.collapseIncl_mem_baseSet]
      exact c.mem_some x hx
  coordChange i j y := (collapseIndex y).elim (ContinuousLinearMap.id 𝕜 G) (c.change i j)
  coordChange_self i y _ v := by
    cases collapseIndex y with
    | none => rfl
    | some x => exact (c.g i x).symm_apply_apply v
  continuousOn_coordChange i j := by
    by_cases hij : i = none ∧ j = none
    · obtain ⟨rfl, rfl⟩ := hij
      refine (continuousOn_const (c := ContinuousLinearMap.id 𝕜 G)).congr fun y _ => ?_
      cases collapseIndex y with
      | none => rfl
      | some x => exact ContinuousLinearMap.ext fun v => (c.g none x).symm_apply_apply v
    · refine fun y hy => ContinuousAt.continuousWithinAt ?_
      revert hy
      refine collapse_cases (motive := fun y => y ∈ c.baseSet i ∩ c.baseSet j → ContinuousAt _ y)
        (fun x hx => ?_) (fun h => absurd
          ⟨c.collapsePoint_mem_baseSet.1 h.1, c.collapsePoint_mem_baseSet.1 h.2⟩ hij) y
      rw [mem_inter_iff, c.collapseIncl_mem_baseSet, c.collapseIncl_mem_baseSet] at hx
      have hxA : x ∉ A := fun h => hij
        ⟨c.collapsePoint_mem_baseSet.1 (collapseIncl_of_mem h ▸ c.collapseIncl_mem_baseSet.2 hx.1),
          c.collapsePoint_mem_baseSet.1 (collapseIncl_of_mem h ▸ c.collapseIncl_mem_baseSet.2 hx.2)⟩
      refine ((isOpenEmbedding_collapseIncl hA).continuousAt_iff (x := ⟨x, hxA⟩)).1 ?_
      have h : ContinuousAt (c.change i j) x :=
        (c.continuousOn_change i j).continuousAt (((c.isOpen_U i).inter (c.isOpen_U j)).mem_nhds hx)
      refine ContinuousAt.congr (f := c.change i j ∘ Subtype.val)
        (ContinuousAt.comp (x := (⟨x, hxA⟩ : ↥(Aᶜ))) h continuous_subtype_val.continuousAt)
        (Filter.Eventually.of_forall fun z => ?_)
      change _ = (collapseIndex (collapseIncl A (z : X))).elim _ _
      rw [collapseIndex_of_notMem z.2]
      rfl
  coordChange_comp i j k y _ v := by
    cases collapseIndex y with
    | none => rfl
    | some x => exact congrArg (c.g k x).symm ((c.g j x).apply_symm_apply (c.g i x v))

/-- The linear isomorphism of each fibre onto a fibre of the bundle over the collapsed space. -/
def fiberEquiv (hA : IsClosed A) (x : X) : V x ≃ₗ[𝕜] (c.core hA).Fiber (collapseIncl A x) :=
  (c.g (collapseIndex (collapseIncl A x)) x).symm

/-- In the frame of a member of the cover the isomorphism of fibres gives the coordinates of a
vector in that frame. -/
theorem coordChange_fiberEquiv (hA : IsClosed A) {i : Option X} {x : X} (hx : x ∈ c.U i)
    (v : V x) :
    (c.core hA).coordChange ((c.core hA).indexAt (collapseIncl A x)) i (collapseIncl A x)
      (c.fiberEquiv hA x v) = (c.g i x).symm v := by
  change (collapseIndex (collapseIncl A x)).elim (ContinuousLinearMap.id 𝕜 G)
    (c.change (collapseIndex (collapseIncl A x)) i)
      ((c.g (collapseIndex (collapseIncl A x)) x).symm v) = _
  by_cases hxA : x ∈ A
  · have hi : i = none := c.collapsePoint_mem_baseSet.1
      (collapseIncl_of_mem hxA ▸ c.collapseIncl_mem_baseSet.2 hx)
    rw [collapseIndex_of_mem hxA, hi]
    rfl
  · rw [collapseIndex_of_notMem hxA]
    exact congrArg (c.g i x).symm ((c.g (some x) x).apply_symm_apply v)

/-- The map of total spaces given by the isomorphisms of fibres is continuous. -/
theorem continuous_fiberEquiv (hA : IsClosed A) :
    Continuous fun p : TotalSpace F V =>
      TotalSpace.mk' G (E := (c.core hA).Fiber) (collapseIncl A p.proj)
        (c.fiberEquiv hA p.proj p.2) := by
  refine continuous_iff_continuousAt.2 fun p => (FiberBundle.continuousAt_totalSpace G _).2
    ⟨((collapseIncl A).continuous.comp (FiberBundle.continuous_proj F V)).continuousAt, ?_⟩
  have hp : p.proj ∈ c.U (collapseIndex (collapseIncl A p.proj)) :=
    c.collapseIncl_mem_baseSet.1 ((c.core hA).mem_baseSet_at (collapseIncl A p.proj))
  refine (continuousAt_frame_symm (c.isOpen_U _) _ (c.continuousOn_g _) hp).congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
    ((c.isOpen_U _).mem_nhds hp)] with r hr
  exact c.coordChange_fiberEquiv hA hr r.2

open Classical in
/-- A frame over a neighbourhood of the collapsed set, completed by the local trivialisations. -/
def ofFrame (hA : IsClosed A) (e : G ≃L[𝕜] F) {U : Set X} (hU : IsOpen U) (hAU : A ⊆ U)
    (g : ∀ x, G ≃ₗ[𝕜] V x) (hg : ∀ v, ContinuousOn (fun x => TotalSpace.mk' F x (g x v)) U) :
    FrameCover 𝕜 A F V G where
  U i := i.elim U fun x => (trivializationAt F V x).baseSet \ A
  g i := i.elim g fun x y => if h : y ∈ (trivializationAt F V x).baseSet then
    e.toLinearEquiv.trans ((trivializationAt F V x).linearEquivAt 𝕜 y h).symm else g y
  isOpen_U := by
    rintro (_ | x)
    · exact hU
    · exact (trivializationAt F V x).open_baseSet.sdiff hA
  subset_none := hAU
  notMem_some _ _ ha h := h.2 ha
  mem_some x hx := ⟨mem_baseSet_trivializationAt F V x, hx⟩
  continuousOn_g := by
    rintro (_ | x) v
    · exact hg v
    · let t := trivializationAt F V x
      have h : ContinuousOn (fun y => TotalSpace.mk' F y (t.symm y (e v))) (t.baseSet \ A) :=
        t.continuousOn_symm.comp (f := fun y => (y, e v)) (by fun_prop)
          fun y hy => ⟨hy.1, mem_univ _⟩
      refine h.congr fun y hy => congrArg (TotalSpace.mk' F y) ?_
      exact DFunLike.congr_fun (dif_pos hy.1) v

end FrameCover

end ComparisonTheorems.FramingNumber
