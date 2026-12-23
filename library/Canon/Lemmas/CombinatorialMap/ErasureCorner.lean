/-
The corners between which an erased edge runs.
-/
import Canon.Lemmas.CombinatorialMap.Move
import Canon.Lemmas.StringNet.Mirror

/-!
# The corners at an erased edge

An edge that is erased from a combinatorial map runs across a face of the coarser map, from one
corner to another one.

## Main definitions

* `CombinatorialMapB.IsEdgeErasure.corner`: the corner at which the erased dart starts.

* `CombinatorialMapB.IsEdgeErasure.dartEquiv`: the darts of the finer map.

## Main results

* `CombinatorialMapB.IsEdgeErasure.faceStep_apply`, `faceStep_erased`: the steps along the faces of
  the finer map.
-/

universe u

namespace CombinatorialMapB.IsEdgeErasure

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The other dart of an erased edge is erased too. -/
theorem flip (h : M.IsEdgeErasure M' ι d) : M.IsEdgeErasure M' ι (M.flip d) where
  vert_ne := by rw [M.flip_flip]; exact h.vert_ne.symm
  face_ne := by rw [M.flip_flip]; exact h.face_ne.symm
  injective := h.injective
  range_eq := by rw [M.flip_flip, Set.pair_comm]; exact h.range_eq
  flip_apply := h.flip_apply
  rot_apply x := by rw [M.flip_flip, Set.pair_comm]; exact h.rot_apply x

/-- The erased dart is not alone at its vertex. -/
theorem rot_ne (h : M.IsEdgeErasure M' ι d) : M.rot d ≠ d := fun hd => by
  obtain ⟨x, hx⟩ := h.vert_surjective (M.vert d)
  exact h.ne_left x (((M.vert_eq_iff _ _).1 hx).symm.eq_of_left
    (Function.mem_fixedPoints_iff.2 hd)).symm

/-- An erased dart starts at a corner of the coarser map. -/
theorem exists_rot_eq (h : M.IsEdgeErasure M' ι d) : ∃ x, M.rot (ι x) = d := by
  obtain ⟨x, hx⟩ := h.exists_eq (y := M.rot.symm d)
    (fun e => h.rot_ne (by conv_lhs => rw [← e, Equiv.apply_symm_apply]))
    fun e => h.vert_ne (by
      have h₁ := M.vert_rot_eq (M.rot.symm d)
      rwa [Equiv.apply_symm_apply, e] at h₁)
  exact ⟨x, by rw [hx, Equiv.apply_symm_apply]⟩

/-- The corner at which the erased dart starts, by the dart before it. -/
noncomputable def corner (h : M.IsEdgeErasure M' ι d) : D' :=
  h.exists_rot_eq.choose

/-- The erased dart follows its corner. -/
theorem rot_corner (h : M.IsEdgeErasure M' ι d) : M.rot (ι h.corner) = d :=
  h.exists_rot_eq.choose_spec

/-- The corner is determined by the erased dart. -/
theorem eq_corner (h : M.IsEdgeErasure M' ι d) {x : D'} (hx : M.rot (ι x) = d) : x = h.corner :=
  h.injective (M.rot.injective (hx.trans h.rot_corner.symm))

/-- The corner of the other dart of the other dart. -/
theorem corner_flip_flip (h : M.IsEdgeErasure M' ι d) : h.flip.flip.corner = h.corner :=
  h.eq_corner (h.flip.flip.rot_corner.trans (M.flip_flip d))

/-- The two corners are different. -/
theorem corner_ne (h : M.IsEdgeErasure M' ι d) : h.corner ≠ h.flip.corner := fun e =>
  M.flip_ne d (by rw [← h.flip.rot_corner, ← e, h.rot_corner])

/-- After the erased dart comes the old successor of the corner. -/
theorem rot_erased (h : M.IsEdgeErasure M' ι d) : M.rot d = ι (M'.rot h.corner) := by
  obtain ⟨n, hn, hm⟩ := h.rot_apply h.corner
  rcases n with - | n
  · rw [zero_add, Function.iterate_one, h.rot_corner] at hn
    exact absurd hn (h.ne_left _)
  · rcases n with - | n
    · rw [hn, Function.iterate_succ_apply', Function.iterate_one, h.rot_corner]
    · have h₁ := hm 1 (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_one, h.rot_corner] at h₁
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ h.rot_ne
      · exact absurd (by rw [← h₁, M.vert_rot_eq]) h.vert_ne

/-- Away from the two corners the rotation is the old one. -/
theorem rot_apply_of_ne (h : M.IsEdgeErasure M' ι d) {x : D'} (h₁ : x ≠ h.corner)
    (h₂ : x ≠ h.flip.corner) : M.rot (ι x) = ι (M'.rot x) := by
  obtain ⟨n, hn, hm⟩ := h.rot_apply x
  rcases n with - | n
  · exact hn.symm
  · rcases hm 0 (by omega) with h₃ | h₃
    · exact absurd (h.eq_corner h₃) h₁
    · exact absurd (h.flip.eq_corner h₃) h₂

/-- The next side after a kept one. -/
theorem faceStep_apply [DecidableEq D'] (h : M.IsEdgeErasure M' ι d) (x : D') :
    (M.rot⁻¹ * M.flip) (ι x) = if (M'.rot⁻¹ * M'.flip) x = h.corner then d
      else if (M'.rot⁻¹ * M'.flip) x = h.flip.corner then M.flip d
      else ι ((M'.rot⁻¹ * M'.flip) x) := by
  have hx : M'.flip x = M'.rot ((M'.rot⁻¹ * M'.flip) x) := by simp
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, ← h.flip_apply, hx]
  split_ifs with h₁ h₂
  · rw [h₁, h.rot_erased]
  · rw [h₂, h.flip.rot_erased]
  · exact (h.rot_apply_of_ne h₁ h₂).symm

/-- The side after the erased dart is the other corner. -/
theorem faceStep_erased (h : M.IsEdgeErasure M' ι d) :
    (M.rot⁻¹ * M.flip) d = ι h.flip.corner := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h.flip.rot_corner]

/-- The side after the other erased dart is the first corner. -/
theorem faceStep_flip_erased (h : M.IsEdgeErasure M' ι d) :
    (M.rot⁻¹ * M.flip) (M.flip d) = ι h.corner := by
  rw [h.flip.faceStep_erased, h.corner_flip_flip]

/-- The two corners belong to one face of the coarser map. -/
theorem face_corner (h : M.IsEdgeErasure M' ι d) :
    M'.face h.corner = M'.face h.flip.corner := by
  refine (h.face_eq_iff _ _).2 (Or.inr ⟨Or.inr ?_, Or.inl ?_⟩)
  · rw [M.face_eq_iff]
    exact ⟨1, by rw [zpow_one, h.faceStep_flip_erased]⟩
  · rw [M.face_eq_iff]
    exact ⟨1, by rw [zpow_one, h.faceStep_erased]⟩

/-- The two corners lie at different vertices. -/
theorem vert_corner_ne (h : M.IsEdgeErasure M' ι d) :
    M'.vert h.corner ≠ M'.vert h.flip.corner := fun e => h.vert_ne (by
  have h₁ := M.vert_rot_eq (ι h.corner)
  have h₂ := M.vert_rot_eq (ι h.flip.corner)
  rw [h.rot_corner] at h₁
  rw [h.flip.rot_corner] at h₂
  rw [h₁, h₂, (h.vert_eq_iff _ _).1 e])

/-- The darts of the finer map: those of the coarser one and the two erased ones. -/
noncomputable def dartEquiv (h : M.IsEdgeErasure M' ι d) : D' ⊕ Bool ≃ D :=
  Equiv.ofBijective (Sum.elim ι fun b => bif b then M.flip d else d) <| by
    constructor
    · rintro (x | (_ | _)) (y | (_ | _)) hxy
      · exact congrArg Sum.inl (h.injective hxy)
      · exact absurd hxy (h.ne_left x)
      · exact absurd hxy (h.ne_right x)
      · exact absurd hxy.symm (h.ne_left y)
      · rfl
      · exact absurd hxy.symm (M.flip_ne d)
      · exact absurd hxy.symm (h.ne_right y)
      · exact absurd hxy (M.flip_ne d)
      · rfl
    · intro y
      by_cases h₁ : y = d
      · exact ⟨Sum.inr false, h₁.symm⟩
      by_cases h₂ : y = M.flip d
      · exact ⟨Sum.inr true, h₂.symm⟩
      obtain ⟨x, rfl⟩ := h.exists_eq h₁ h₂
      exact ⟨Sum.inl x, rfl⟩

/-- The other end of an edge of the finer map. -/
theorem flip_dartEquiv (h : M.IsEdgeErasure M' ι d) (z : D' ⊕ Bool) :
    M.flip (h.dartEquiv z) = h.dartEquiv (Sum.map M'.flip not z) := by
  rcases z with x | (_ | _)
  · exact (h.flip_apply x).symm
  · rfl
  · exact M.flip_flip d

open Classical in
/-- The next side in the finer map. -/
noncomputable def next (h : M.IsEdgeErasure M' ι d) : D' ⊕ Bool → D' ⊕ Bool
  | Sum.inl x =>
    if (M'.rot⁻¹ * M'.flip) x = h.corner then Sum.inr false
    else if (M'.rot⁻¹ * M'.flip) x = h.flip.corner then Sum.inr true
    else Sum.inl ((M'.rot⁻¹ * M'.flip) x)
  | Sum.inr false => Sum.inl h.flip.corner
  | Sum.inr true => Sum.inl h.corner

/-- The steps along the faces of the finer map. -/
theorem faceStep_dartEquiv (h : M.IsEdgeErasure M' ι d) (z : D' ⊕ Bool) :
    (M.rot⁻¹ * M.flip) (h.dartEquiv z) = h.dartEquiv (h.next z) := by
  classical
  rcases z with x | (_ | _)
  · refine (h.faceStep_apply x).trans ?_
    rw [next]
    split_ifs <;> rfl
  · exact h.faceStep_erased
  · exact h.faceStep_flip_erased

/-- The edge is erased from the mirror image too. -/
theorem mirror (h : M.IsEdgeErasure M' ι d) : M.mirror.IsEdgeErasure M'.mirror ι d where
  vert_ne := h.vert_ne
  face_ne := h.flip.face_ne
  injective := h.injective
  range_eq := h.range_eq
  flip_apply := h.flip_apply
  rot_apply x := by
    obtain ⟨x, rfl⟩ := M'.rot.surjective x
    change ∃ n : ℕ, ι (M'.rot.symm (M'.rot x)) = (⇑M.rot.symm)^[n + 1] (ι (M'.rot x)) ∧
      ∀ m < n, (⇑M.rot.symm)^[m + 1] (ι (M'.rot x)) ∈ ({d, M.flip d} : Set D)
    rw [Equiv.symm_apply_apply]
    by_cases h₁ : x = h.corner
    · refine ⟨1, ?_, fun m hm => Or.inl ?_⟩
      · rw [h₁, ← h.rot_erased, Function.iterate_succ_apply', Function.iterate_one,
          Equiv.symm_apply_apply, Equiv.eq_symm_apply, h.rot_corner]
      · obtain rfl : m = 0 := by omega
        rw [h₁, ← h.rot_erased, zero_add, Function.iterate_one, Equiv.symm_apply_apply]
    by_cases h₂ : x = h.flip.corner
    · refine ⟨1, ?_, fun m hm => Or.inr ?_⟩
      · rw [h₂, ← h.flip.rot_erased, Function.iterate_succ_apply', Function.iterate_one,
          Equiv.symm_apply_apply, Equiv.eq_symm_apply, h.flip.rot_corner]
      · obtain rfl : m = 0 := by omega
        rw [h₂, ← h.flip.rot_erased, zero_add, Function.iterate_one, Equiv.symm_apply_apply]
        rfl
    · refine ⟨0, ?_, fun m hm => absurd hm (by omega)⟩
      rw [zero_add, Function.iterate_one, Equiv.eq_symm_apply, h.rot_apply_of_ne h₁ h₂]

end CombinatorialMapB.IsEdgeErasure
