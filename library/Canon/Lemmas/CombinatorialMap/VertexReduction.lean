import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.MoveExistence

/-!
# Reducing a vertex of a combinatorial map to a new vertex of valency two

A property of a vertex of a map that does not change when an edge is erased, that passes to the map
with another vertex of valency two erased, and that holds of every vertex of valency two that can
be erased holds of every vertex of every map, of any genus. At a vertex with three darts or more,
the edges of two consecutive darts are cut by new vertices, these are joined by a chord across the
corner and the first of the two edges is erased, which takes a dart away from the vertex. At a
vertex with one dart its edge is cut and doubled, and at a vertex with two darts one edge is cut,
so that the vertex can be erased.

## Main results

* `CombinatorialMapB.vertex_induction`: the induction principle.
-/

universe u

namespace CombinatorialMapB

open Equiv

namespace IsVertexErasure

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- No dart of the new map lies at the erased vertex. -/
theorem vert_apply_ne (h : M.IsVertexErasure M' ι d) (x : D') : M.vert (ι x) ≠ M.vert d := by
  rw [← h.vertMap_vert x]
  exact Set.ext_iff.1 h.range_vertMap _ |>.1 ⟨_, rfl⟩

/-- The darts at a vertex that is kept are darts of the new map at that vertex. -/
theorem exists_eq_of_vert_eq (h : M.IsVertexErasure M' ι d) {z : D} {x : D'}
    (hz : M.vert z = M.vert (ι x)) : ∃ y, ι y = z ∧ M'.vert y = M'.vert x := by
  obtain ⟨y, rfl⟩ := h.exists_eq (y := z) (fun e => h.vert_apply_ne x (by rw [← hz, e]))
    fun e => h.vert_apply_ne x (by rw [← hz, e, M.vert_rot_eq])
  exact ⟨y, rfl, (h.vert_eq_iff _ _).2 hz⟩

/-- The new vertex made by cutting an edge consists of the two new darts. -/
theorem rot_inr_false {V₂ E₂ F₂ : Type u} {M₂ : CombinatorialMapB (D' ⊕ Bool) V₂ E₂ F₂}
    (h : M₂.IsVertexErasure M' Sum.inl (Sum.inr false)) :
    M₂.rot (Sum.inr false) = Sum.inr true := by
  rcases hc : M₂.rot (Sum.inr false) with x | (_ | _)
  · exact absurd hc.symm (h.ne_right x)
  · exact absurd hc h.rot_ne
  · rfl

end IsVertexErasure

/-- **Reduction of a vertex.** A property of vertices of maps that an edge erasure does not change,
that a vertex erasure carries to the new map at the vertices it keeps, and that holds of every
vertex that can be erased holds of every vertex of every map. -/
theorem vertex_induction
    {P : ∀ {D V E F : Type u} [Finite D], CombinatorialMapB D V E F → V → Prop}
    (hedge : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D),
      M.IsEdgeErasure M' ι d → ∀ x, (P M (M.vert (ι x)) ↔ P M' (M'.vert x)))
    (hvert : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D),
      M.IsVertexErasure M' ι d → ∀ x, P M (M.vert (ι x)) → P M' (M'.vert x))
    (hbase : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D),
      M.IsVertexErasure M' ι d → P M (M.vert d))
    {D V E F : Type u} [Finite D] (M : CombinatorialMapB D V E F) (p : V) : P M p := by
  classical
  obtain ⟨a, rfl⟩ := M.vert_surjective p
  suffices key : ∀ (n : ℕ) {D V E F : Type u} [Finite D] (M : CombinatorialMapB D V E F) (a : D),
      {z | M.vert z = M.vert a}.ncard = n → P M (M.vert a) from key _ M a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D V E F _ M a hn
  -- the edge of `a` is cut
  obtain ⟨V₂, E₂, F₂, M₂, h2, hfa⟩ := M.exists_isVertexErasure_inl a
  have hr2 : M₂.rot (Sum.inl a) = Sum.inl (M.rot a) := (h2.rot_apply a).symm
  have hva : M₂.vert (Sum.inr true) = M₂.vert (Sum.inr false) := by
    rw [← h2.rot_inr_false, M₂.vert_rot_eq]
  refine hvert _ _ _ _ h2 a ?_
  by_cases h1 : M.rot a = a
  · -- one dart: the cut edge is doubled
    have hφ : (M₂.rot⁻¹ * M₂.flip) (Sum.inl a) = Sum.inr false := by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hfa, h2.rot_inr_false]
    have hf : M₂.face (Sum.inl a) = M₂.face (Sum.inr false) := by
      rw [M₂.face_eq_iff, ← hφ]
      exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    have hv := h2.vert_apply_ne a
    have h3 := M₂.chordMap_isEdgeErasure hf hv
    set M₃ := M₂.chordMap (Sum.inl a) (Sum.inr false)
    have e1 : M₃.rot (Sum.inl (Sum.inl a)) = Sum.inr false :=
      M₂.chordRot_inl_left fun e => Sum.inl_ne_inr e
    have e2 : M₃.rot (Sum.inr false) = Sum.inl (Sum.inl a) :=
      M₂.chordRot_inr_false.trans (congrArg Sum.inl (hr2.trans (by rw [h1])))
    obtain ⟨D₄, V₄, E₄, F₄, _, M₄, ι, h4⟩ := M₃.exists_isVertexErasure
      (d := Sum.inl (Sum.inl a)) (by rw [e1, e2]) (by rw [e1]; exact Sum.inr_ne_inl)
      (by rw [e1, ← h3.flip_apply]; exact Sum.inr_ne_inl)
    exact (hedge _ _ _ _ h3 _).1 (hbase _ _ _ _ h4)
  by_cases h12 : M.rot (M.rot a) = a
  · -- two darts: the vertex can be erased
    obtain ⟨D₄, V₄, E₄, F₄, _, M₄, ι, h4⟩ := M₂.exists_isVertexErasure (d := Sum.inl a)
      (by rw [hr2, ← h2.rot_apply, h12])
      (by rw [hr2]; exact fun e => h1 (Sum.inl_injective e))
      (by rw [hr2, hfa]; exact Sum.inl_ne_inr)
    exact hbase _ _ _ _ h4
  -- three darts or more: the edge of the next dart is cut and the two new vertices are joined
  obtain ⟨V₃, E₃, F₃, M₃, h3, hfb⟩ := M₂.exists_isVertexErasure_inl (Sum.inl (M.rot a))
  refine hvert _ _ _ _ h3 (Sum.inl a) ?_
  set a₃ : (D ⊕ Bool) ⊕ Bool := Sum.inl (Sum.inl a)
  set b₃ : (D ⊕ Bool) ⊕ Bool := Sum.inl (Sum.inl (M.rot a))
  have hvb : M₃.vert (Sum.inr true) = M₃.vert (Sum.inr false) := by
    rw [← h3.rot_inr_false, M₃.vert_rot_eq]
  have hrb : M₃.rot a₃ = b₃ := (h3.rot_apply _).symm.trans (congrArg Sum.inl hr2)
  have hflb : M₃.flip (Sum.inr true) = b₃ := by rw [← hfb, M₃.flip_flip]
  have hne : b₃ ≠ a₃ := fun e => h1 (Sum.inl_injective (Sum.inl_injective e))
  have hfa₃ : M₃.flip a₃ = Sum.inl (Sum.inr true) := by
    refine ((h3.flip_apply _ (fun e => ?_) fun e => hne ?_).symm).trans (congrArg Sum.inl hfa)
    · have h' := h3.flip_apply_flip _ e
      rw [h3.rot_inr_false, hflb, hfa] at h'
      exact Sum.inr_ne_inl (Sum.inl_injective h')
    · rwa [h3.rot_inr_false, hflb, eq_comm] at e
  set x := (M₃.rot⁻¹ * M₃.flip) a₃ with hx
  set y : (D ⊕ Bool) ⊕ Bool := Sum.inr true
  have hφy : (M₃.rot⁻¹ * M₃.flip) y = a₃ := by
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hflb, hrb]
  have hfxy : M₃.face x = M₃.face y := by
    refine ((M₃.face_eq_iff _ _).2 ?_).symm
    rw [hx, ← hφy]
    exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  have hxv : M₃.vert x = M₃.vert (Sum.inl (Sum.inr true)) := by
    rw [← M₃.vert_rot_eq x, hx, Perm.mul_apply, Perm.inv_def, apply_symm_apply, hfa₃]
  have hax : M₃.vert a₃ ≠ M₃.vert x := by
    rw [hxv, Ne, ← h3.vert_eq_iff, hva]
    exact h2.vert_apply_ne a
  have hay : M₃.vert a₃ ≠ M₃.vert y := by rw [hvb]; exact h3.vert_apply_ne _
  have hxy : M₃.vert x ≠ M₃.vert y := by rw [hxv, hvb]; exact h3.vert_apply_ne _
  have hxy' : x ≠ y := fun e => hxy (by rw [e])
  have h4 := M₃.chordMap_isEdgeErasure hfxy hxy
  set M₄ := M₃.chordMap x y
  refine (hedge _ _ _ _ h4 a₃).1 ?_
  -- the triangle at the corner of `a`
  have hS : Set.MapsTo (M₄.rot⁻¹ * M₄.flip) ({Sum.inl a₃, Sum.inr false, Sum.inl y} : Set _)
      {Sum.inl a₃, Sum.inr false, Sum.inl y} := by
    rintro z (rfl | rfl | rfl)
    · rw [M₃.chordMap_faceStep_inl hxy', if_pos hx.symm]
      simp
    · rw [M₃.chordMap_faceStep_inr_false]
      simp
    · rw [M₃.chordMap_faceStep_inl hxy', hφy, if_neg fun e => hax (by rw [e]),
        if_neg fun e => hay (by rw [e])]
      simp
  have hfl₄ : M₄.flip (Sum.inl a₃) = Sum.inl (Sum.inl (Sum.inr true)) :=
    (h4.flip_apply a₃).symm.trans (congrArg Sum.inl hfa₃)
  have hv₄ : M₄.vert (Sum.inl a₃) ≠ M₄.vert (M₄.flip (Sum.inl a₃)) := by
    rw [hfl₄, Ne, ← h4.vert_eq_iff, ← hxv]
    exact hax
  have hf₄ : M₄.face (Sum.inl a₃) ≠ M₄.face (M₄.flip (Sum.inl a₃)) := fun e => by
    have h' := mem_of_sameCycle_of_mapsTo hS (Set.mem_insert _ _) ((M₄.face_eq_iff _ _).1 e)
    rw [hfl₄] at h'
    simp [a₃, y] at h'
  obtain ⟨D₅, V₅, E₅, F₅, _, M₅, ι, h5⟩ := M₄.exists_isEdgeErasure hv₄ hf₄
  obtain ⟨z, hz⟩ := h5.exists_eq (y := Sum.inl b₃) (fun e => hne (Sum.inl_injective e))
    (by rw [hfl₄]; simp [b₃])
  have hab : M₄.vert (Sum.inl a₃) = M₄.vert (ι z) := by
    rw [hz, ← h4.vert_eq_iff, ← hrb, M₃.vert_rot_eq]
  rw [hab]
  refine (hedge _ _ _ _ h5 z).2 (ih _ ?_ M₅ z rfl)
  -- one dart has left the vertex
  have hsub : {w | M₄.vert w = M₄.vert (ι z)} ⊆
      (fun c => Sum.inl (Sum.inl (Sum.inl c))) '' {c | M.vert c = M.vert a} := by
    intro w hw
    have hw' := vert_eq_of_chordMap_vert_eq M₃ hxy' (hw.trans hab.symm)
    rcases w with w | (_ | _)
    · obtain ⟨w₂, rfl, hw₂⟩ := h3.exists_eq_of_vert_eq hw'
      obtain ⟨c, rfl, hc⟩ := h2.exists_eq_of_vert_eq hw₂
      exact ⟨c, hc, rfl⟩
    · exact absurd hw'.symm hax
    · exact absurd hw'.symm hay
  rw [← Set.ncard_image_of_injective _ h5.injective, ← hn]
  refine lt_of_lt_of_le (Set.ncard_lt_ncard ⟨?_, fun hsup => ?_⟩)
    ((Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (Set.toFinite _)))
  · rintro _ ⟨w, hw, rfl⟩
    exact (h5.vert_eq_iff _ _).1 hw
  · obtain ⟨w, -, hw⟩ := hsup (show Sum.inl a₃ ∈ _ from hab)
    exact h5.ne_left w hw

end CombinatorialMapB
