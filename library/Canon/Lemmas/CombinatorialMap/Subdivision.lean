import Canon.Lemmas.CombinatorialMap.FaceSetInvariance
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.CombinatorialMap.Renaming
import Canon.Lemmas.CombinatorialMap.VertexErasureWalk
import Canon.Lemmas.StringNet.Mirror

/-!
# Edges cut in two by new vertices

A combinatorial map is a subdivision of another one when some of the edges of the latter are cut in
two by a new vertex.  New vertices have valency two, and no edge is cut more than once.

## Main definitions

* `CombinatorialMapB.IsSubdivision`: the relation between the two maps.

## Main results

* `CombinatorialMapB.IsSubdivision.mirror`: a subdivision seen from the other side.
* `CombinatorialMapB.IsSubdivision.exists_isVertexErasure`: a new vertex can be erased, and the
  other new vertices are left.
* `CombinatorialMapB.IsVertexErasure.hasGenus_iff`: the erasure of a vertex keeps the surface.
-/

universe u

namespace CombinatorialMapB

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']

/-- The erasure of a vertex keeps the genus. -/
theorem IsVertexErasure.hasGenus_iff {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (g : ℕ) : M'.HasGenus g ↔ M.HasGenus g := by
  obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
  have h1 := connected_iff_of_component M M' ι σ hσ
  simp only [HasGenus, ← and_assoc, h1, h.card_sub_card_add_card]

/-- The map `M` is the map `M'` with some edges cut in two by a new vertex, at most one on an edge.
The darts of `M'` are those of `M` that do not start at a new vertex, by `ι`. -/
structure IsSubdivision (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F')
    (ι : D' → D) : Prop where
  injective : Function.Injective ι
  rot_apply : ∀ x, ι (M'.rot x) = M.rot (ι x)
  rot_rot : ∀ y ∉ Set.range ι, M.rot (M.rot y) = y
  rot_ne : ∀ y ∉ Set.range ι, M.rot y ≠ y
  flip_mem : ∀ y ∉ Set.range ι, M.flip y ∈ Set.range ι
  flip_apply : ∀ x, M.flip (ι x) ∈ Set.range ι → ι (M'.flip x) = M.flip (ι x)
  flip_apply_of_notMem : ∀ x, M.flip (ι x) ∉ Set.range ι →
    ι (M'.flip x) = M.flip (M.rot (M.flip (ι x)))

namespace IsSubdivision

variable {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  (h : M.IsSubdivision M' ι)
include h

/-- The darts commute with the inverse rotation. -/
theorem rot_symm_apply (x : D') : ι (M'.rot.symm x) = M.rot.symm (ι x) := by
  rw [Equiv.eq_symm_apply, ← h.rot_apply, Equiv.apply_symm_apply]

/-- The darts at a new vertex are rotated to one another. -/
theorem rot_mem_range {y : D} : M.rot y ∈ Set.range ι ↔ y ∈ Set.range ι := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨M'.rot.symm x, by rw [h.rot_symm_apply, hx, Equiv.symm_apply_apply]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨M'.rot x, h.rot_apply x⟩

/-- At a new vertex the two senses of rotation agree. -/
theorem rot_symm_of_notMem {y : D} (hy : y ∉ Set.range ι) : M.rot.symm y = M.rot y := by
  rw [Equiv.symm_apply_eq, h.rot_rot y hy]

/-- Both ends of an edge of `M'` see the new vertex. -/
theorem flip_mem_range_iff (x : D') :
    M.flip (ι (M'.flip x)) ∈ Set.range ι ↔ M.flip (ι x) ∈ Set.range ι := by
  by_cases hx : M.flip (ι x) ∈ Set.range ι
  · rw [h.flip_apply x hx, M.flip_flip]
    exact iff_of_true ⟨x, rfl⟩ hx
  · rw [h.flip_apply_of_notMem x hx, M.flip_flip, h.rot_mem_range]

/-- Along an edge that is not cut, the boundary walks agree. -/
theorem faceStep_apply {x : D'} (hx : M.flip (ι x) ∈ Set.range ι) :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) (ι x) :=
  (h.rot_symm_apply _).trans (congrArg M.rot.symm (h.flip_apply x hx))

/-- The walk along a cut edge comes to the new vertex. -/
theorem faceStep_eq {x : D'} (hx : M.flip (ι x) ∉ Set.range ι) :
    (M.rot⁻¹ * M.flip) (ι x) = M.flip (ι (M'.flip x)) := by
  rw [h.flip_apply_of_notMem x hx, M.flip_flip]
  exact h.rot_symm_of_notMem hx

/-- The dart after a side along a cut edge starts at the new vertex. -/
theorem faceStep_notMem {x : D'} (hx : M.flip (ι x) ∉ Set.range ι) :
    (M.rot⁻¹ * M.flip) (ι x) ∉ Set.range ι := by
  rw [h.faceStep_eq hx, h.flip_mem_range_iff]
  exact hx

/-- Along a cut edge, the boundary walk takes two steps. -/
theorem faceStep_faceStep {x : D'} (hx : M.flip (ι x) ∉ Set.range ι) :
    ι ((M'.rot⁻¹ * M'.flip) x) = (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (ι x)) := by
  rw [h.faceStep_eq hx]
  refine (h.rot_symm_apply _).trans (congrArg M.rot.symm ?_)
  exact (M.flip_flip _).symm

/-- The boundary walk of a face of `M`: the sides along cut edges are replaced by two sides. -/
theorem iterate_faceStep_eq_flatMap (c : D' → Bool)
    (hc : ∀ y, c y = true ↔ M.flip (ι y) ∉ Set.range ι) (x : D') :
    List.iterate (M.rot⁻¹ * M.flip) (ι x) (Function.minimalPeriod (M.rot⁻¹ * M.flip) (ι x)) =
      (List.iterate (M'.rot⁻¹ * M'.flip) x
        (Function.minimalPeriod (M'.rot⁻¹ * M'.flip) x)).flatMap
        fun y => List.iterate (M.rot⁻¹ * M.flip) (ι y) (cond (c y) 1 0 + 1) := by
  have hf : ∀ y, c y = false → M.flip (ι y) ∈ Set.range ι := fun y hy => by
    by_contra h'
    rw [(hc y).2 h'] at hy
    cases hy
  refine iterate_eq_flatMap_of_firstReturn (M.rot⁻¹ * M.flip) (M'.rot⁻¹ * M'.flip) ι h.injective
    (fun y => cond (c y) 1 0) (fun y => ?_) (fun y m hm => ?_) x
  · cases hb : c y with
    | true => exact h.faceStep_faceStep ((hc y).1 hb)
    | false => exact h.faceStep_apply (hf y hb)
  · cases hb : c y with
    | true =>
      rw [hb] at hm
      obtain rfl : m = 0 := by simpa using hm
      exact h.faceStep_notMem ((hc y).1 hb)
    | false =>
      rw [hb] at hm
      simp at hm

/-- The faces of `M` are those of `M'`. -/
theorem face_eq_iff (x y : D') : M'.face x = M'.face y ↔ M.face (ι x) = M.face (ι y) := by
  rw [M'.face_eq_iff, M.face_eq_iff]
  refine sameCycle_iff_of_firstReturn (M.rot⁻¹ * M.flip) (M'.rot⁻¹ * M'.flip) ι h.injective
    (fun x => ?_) x y
  by_cases hx : M.flip (ι x) ∈ Set.range ι
  · exact ⟨0, h.faceStep_apply hx, fun m hm => absurd hm m.not_lt_zero⟩
  · refine ⟨1, h.faceStep_faceStep hx, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    exact h.faceStep_notMem hx

/-- Every face of `M` has a side that starts at an old vertex. -/
theorem exists_face_eq (f : F) : ∃ x, M.face (ι x) = f := by
  obtain ⟨y, rfl⟩ := M.face_surjective f
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  · obtain ⟨x, hx⟩ := h.flip_mem y hy
    refine ⟨M'.rot.symm x, ?_⟩
    rw [h.rot_symm_apply, hx, ← M.face_flip_eq, M.flip_flip]

/-- A subdivision seen from the other side. -/
theorem mirror : M.mirror.IsSubdivision M'.mirror ι where
  injective := h.injective
  rot_apply := h.rot_symm_apply
  rot_rot y hy := by
    change M.rot.symm (M.rot.symm y) = y
    rw [h.rot_symm_of_notMem hy, Equiv.symm_apply_apply]
  rot_ne y hy := by
    change M.rot.symm y ≠ y
    rw [h.rot_symm_of_notMem hy]
    exact h.rot_ne y hy
  flip_mem := h.flip_mem
  flip_apply := h.flip_apply
  flip_apply_of_notMem x hx := by
    refine (h.flip_apply_of_notMem x hx).trans (congrArg M.flip ?_)
    exact (h.rot_symm_of_notMem hx).symm

/-- Without new vertices the two maps are isomorphic. -/
theorem isRenaming (hι : Function.Surjective ι) : M.IsRenaming M' ι where
  bijective := ⟨h.injective, hι⟩
  flip_apply x := h.flip_apply x (hι _)
  rot_apply := h.rot_apply

/-- A new vertex can be erased, and the other new vertices are left. -/
theorem exists_isVertexErasure {d : D} (hd : d ∉ Set.range ι) :
    ∃ (D₁ V₁ E₁ F₁ : Type u) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (κ : D₁ → D)
      (ι₁ : D' → D₁), M.IsVertexErasure M₁ κ d ∧ M₁.IsSubdivision M' ι₁ ∧
        (∀ x, κ (ι₁ x) = ι x) ∧ Nat.card D₁ < Nat.card D := by
  have hr : M.rot d ∉ Set.range ι := fun h' => hd (h.rot_mem_range.1 h')
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, κ, hκ⟩ := M.exists_isVertexErasure (h.rot_rot d hd)
    (h.rot_ne d hd) fun e => hr (e ▸ h.flip_mem d hd)
  have hι : ∀ x, ∃ y, κ y = ι x := fun x =>
    hκ.exists_eq (fun e => hd ⟨x, e⟩) fun e => hr ⟨x, e⟩
  choose ι₁ hι₁ using hι
  have hmem : ∀ y, κ y ∈ Set.range ι ↔ y ∈ Set.range ι₁ := fun y => by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hκ.injective ((hι₁ x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hι₁ x).symm⟩
  have hflip : ∀ y, y ∉ Set.range ι₁ → κ (M₁.flip y) = M.flip (κ y) := fun y hy =>
    hκ.flip_apply y (fun e => hy ((hmem y).1 (e ▸ h.flip_mem d hd)))
      fun e => hy ((hmem y).1 (e ▸ h.flip_mem _ hr))
  have hflip' : ∀ x, M.flip (κ (ι₁ x)) = d ∨ M.flip (κ (ι₁ x)) = M.rot d →
      ι (M'.flip x) = κ (M₁.flip (ι₁ x)) := fun x hx => by
    have hx' : M.flip (ι x) ∉ Set.range ι := by
      rw [← hι₁]
      rcases hx with e | e <;> rwa [e]
    rw [h.flip_apply_of_notMem x hx', ← hι₁]
    rcases hx with e | e
    · rw [e, hκ.flip_apply_flip (ι₁ x) (by rw [← e, M.flip_flip])]
    · rw [e, h.rot_rot d hd, hκ.flip_apply_flip_rot (ι₁ x) (by rw [← e, M.flip_flip])]
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, κ, ι₁, hκ, ⟨fun x y e => h.injective ?_, fun x =>
    hκ.injective ?_, fun y hy => hκ.injective ?_, fun y hy e => ?_, fun y hy => ?_, fun x hx =>
    hκ.injective ?_, fun x hx => hκ.injective ?_⟩, hι₁, ?_⟩
  · rw [← hι₁, ← hι₁, e]
  · rw [hι₁, h.rot_apply, hκ.rot_apply, hι₁]
  · rw [hκ.rot_apply, hκ.rot_apply, h.rot_rot _ (mt (hmem y).1 hy)]
  · exact h.rot_ne _ (mt (hmem y).1 hy) (by rw [← hκ.rot_apply, e])
  · rw [← hmem, hflip y hy]
    exact h.flip_mem _ (mt (hmem y).1 hy)
  · rw [hι₁]
    by_cases e : M.flip (κ (ι₁ x)) = d ∨ M.flip (κ (ι₁ x)) = M.rot d
    · exact hflip' x e
    · have h' := hκ.flip_apply (ι₁ x) (fun e' => e (Or.inl (by rw [e', M.flip_flip])))
        fun e' => e (Or.inr (by rw [e', M.flip_flip]))
      rw [h', hι₁]
      refine h.flip_apply x ?_
      rw [← hι₁, ← h', hmem]
      exact hx
  · rw [hι₁]
    by_cases e : M.flip (κ (ι₁ x)) = d ∨ M.flip (κ (ι₁ x)) = M.rot d
    · refine absurd ?_ hx
      rw [← hmem, ← hflip' x e]
      exact ⟨_, rfl⟩
    · have h' := hκ.flip_apply (ι₁ x) (fun e' => e (Or.inl (by rw [e', M.flip_flip])))
        fun e' => e (Or.inr (by rw [e', M.flip_flip]))
      have hx' : M.flip (ι x) ∉ Set.range ι := by rwa [← hι₁, ← h', hmem]
      have hr' : M₁.rot (M₁.flip (ι₁ x)) ∉ Set.range ι₁ := by
        rw [← hmem, hκ.rot_apply, h.rot_mem_range, hmem]
        exact hx
      rw [h.flip_apply_of_notMem x hx', hflip _ hr', hκ.rot_apply, h', hι₁]
  · rw [← Nat.card_range_of_injective hκ.injective, Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h' => by
      obtain ⟨y, hy⟩ := h' (Set.mem_univ d)
      exact hκ.ne_left y hy⟩

end IsSubdivision

end CombinatorialMapB
