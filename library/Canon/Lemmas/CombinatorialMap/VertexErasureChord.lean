import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.Move

/-!
# Erasing a vertex between two ends at different vertices

When the far ends of the two edges at a vertex of valency two lie at two different vertices, a
new edge between them, across the face on one side of the erased vertex, makes the two faces at
that vertex different. So the erasure of the vertex is a new edge, then an erasure of the vertex
between two different faces, then the erasure of the new edge, whether or not the two faces at
the vertex were different.

## Main results

* `CombinatorialMapB.IsVertexErasure.exists_composite`: the three moves.
-/

universe u

namespace CombinatorialMapB

namespace IsVertexErasure

open Equiv

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- When the far ends of the two edges at the erased vertex lie at different vertices, erasing
the vertex is the inverse of an edge erasure, then a vertex erasure with two different faces at
the vertex, then an edge erasure, with the same names of the darts. -/
theorem exists_composite (h : M.IsVertexErasure M' ι d)
    (hv : M.vert (M.flip d) ≠ M.vert (M.flip (M.rot d))) :
    ∃ (V₂ E₂ F₂ V₃ E₃ F₃ : Type u) (M₂ : CombinatorialMapB (D ⊕ Bool) V₂ E₂ F₂)
      (M₃ : CombinatorialMapB (D' ⊕ Bool) V₃ E₃ F₃),
      M₂.IsEdgeErasure M Sum.inl (Sum.inr false) ∧
        M₂.IsVertexErasure M₃ (Sum.map ι id) (Sum.inl d) ∧
        M₂.face (Sum.inl d) ≠ M₂.face (M₂.rot (Sum.inl d)) ∧
        M₃.IsEdgeErasure M' Sum.inl (Sum.inr false) := by
  classical
  obtain ⟨x', hx⟩ := h.exists_eq_flip
  set x := M.flip d with hx_def
  set y' := M'.rot⁻¹ (M'.flip x') with hy'_def
  set y := M.rot⁻¹ (M.flip (M.rot d)) with hy_def
  have hy : ι y' = y := by
    rw [hy'_def, hy_def, Perm.inv_def, h.rot_symm_apply, h.flip_apply_flip x' hx, Perm.inv_def]
  have hs : M.rot⁻¹ d = M.rot d := by
    rw [Perm.inv_eq_iff_eq, h.rot_rot]
  have hstep : (M.rot⁻¹ * M.flip) x = M.rot d := by
    rw [Perm.mul_apply, hx_def, M.flip_flip, hs]
  have hstep' : (M.rot⁻¹ * M.flip) (M.rot d) = y := rfl
  have hvy : M.vert y = M.vert (M.flip (M.rot d)) := by
    rw [M.vert_eq_iff, hy_def]
    refine Perm.sameCycle_apply_left.1 ?_
    rw [Perm.inv_def, Equiv.apply_symm_apply]
  have hvxy : M.vert x ≠ M.vert y := by rw [hvy]; exact hv
  have hxy : x ≠ y := fun e => hvxy (by rw [e])
  have hxy' : x' ≠ y' := fun e => hxy (by rw [← hx, ← hy, e])
  have hf : M.face x = M.face y := by
    rw [M.face_eq_iff, ← hstep', ← hstep]
    exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  have hf' : M'.face x' = M'.face y' := by
    rw [M'.face_eq_iff, hy'_def, ← Perm.mul_apply]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hvxy' : M'.vert x' ≠ M'.vert y' := by
    rw [Ne, h.vert_eq_iff, hx, hy]
    exact hvxy
  have hdx : d ≠ x := fun e => h.ne_left x' (hx.trans e.symm)
  have hdy : d ≠ y := fun e => h.ne_left y' (hy.trans e.symm)
  have hex : M.rot d ≠ x := fun e => h.ne_right x' (hx.trans e.symm)
  have hey : M.rot d ≠ y := fun e => h.ne_right y' (hy.trans e.symm)
  have hd : (chordMap M x y).rot (Sum.inl d) = Sum.inl (M.rot d) :=
    chordRot_inl_of_ne M hdx hdy
  refine ⟨_, _, _, _, _, _, chordMap M x y, chordMap M' x' y', chordMap_isEdgeErasure M hf hvxy,
    ?_, ?_, chordMap_isEdgeErasure M' hf' hvxy'⟩
  · refine ⟨?_, ?_, ?_, h.injective.sumMap Function.injective_id, ?_, ?_, ?_, ?_⟩
    · rw [hd]
      exact (chordRot_inl_of_ne M hex hey).trans (by rw [h.rot_rot])
    · rw [hd]
      exact fun e => h.rot_ne (Sum.inl_injective e)
    · rw [hd]
      exact fun e => h.rot_ne_flip (Sum.inl_injective e)
    · rw [hd]
      ext (z | i)
      · have h1 : z ∈ Set.range ι ↔ z ∈ ({d, M.rot d}ᶜ : Set D) := by rw [h.range_eq]
        simpa using h1
      · simp
    · rintro (z | (_ | _))
      · change Sum.map ι id (chordRot M' x' y' (Sum.inl z)) = chordRot M x y (Sum.inl (ι z))
        by_cases h1 : z = x'
        · rw [h1, hx, chordRot_inl_left M' hxy', chordRot_inl_left M hxy]
          rfl
        · by_cases h2 : z = y'
          · rw [h2, hy, chordRot_inl_right, chordRot_inl_right]
            rfl
          · rw [chordRot_inl_of_ne M' h1 h2, chordRot_inl_of_ne M
              (fun e => h1 (h.injective (e.trans hx.symm)))
              (fun e => h2 (h.injective (e.trans hy.symm))), Sum.map_inl, h.rot_apply]
      · change Sum.map ι id (chordRot M' x' y' (Sum.inr false)) = chordRot M x y (Sum.inr false)
        rw [chordRot_inr_false, chordRot_inr_false, Sum.map_inl, h.rot_apply, hx]
      · change Sum.map ι id (chordRot M' x' y' (Sum.inr true)) = chordRot M x y (Sum.inr true)
        rw [chordRot_inr_true M' hxy', chordRot_inr_true M hxy, Sum.map_inl, h.rot_apply, hy]
    · rintro (z | i)
      · rw [hd]
        exact fun h1 h2 => congrArg Sum.inl
          (h.flip_apply z (fun e => h1 (congrArg Sum.inl e)) fun e => h2 (congrArg Sum.inl e))
      · exact fun _ _ => rfl
    · rintro (z | i) e
      · rw [hd]
        exact congrArg Sum.inl (h.flip_apply_flip z (Sum.inl_injective e))
      · exact absurd e Sum.inr_ne_inl
  · rw [hd]
    intro e
    have hS : Set.MapsTo ((chordMap M x y).rot⁻¹ * (chordMap M x y).flip)
        ({Sum.inl x, Sum.inl (M.rot d), Sum.inr true} : Set (D ⊕ Bool))
        {Sum.inl x, Sum.inl (M.rot d), Sum.inr true} := by
      rintro z (rfl | rfl | rfl)
      · rw [chordMap_faceStep_inl M hxy, hstep, if_neg hex, if_neg hey]
        exact Or.inr (Or.inl rfl)
      · rw [chordMap_faceStep_inl M hxy, hstep', if_neg (Ne.symm hxy), if_pos rfl]
        exact Or.inr (Or.inr rfl)
      · rw [chordMap_faceStep_inr_true M hxy]
        exact Or.inl rfl
    rcases mem_of_sameCycle_of_mapsTo hS (Or.inr (Or.inl rfl))
      (((chordMap M x y).face_eq_iff _ _).1 e.symm) with h' | h' | h'
    · exact hdx (Sum.inl_injective h')
    · exact h.rot_ne (Sum.inl_injective h').symm
    · exact Sum.inl_ne_inr h'

end IsVertexErasure

end CombinatorialMapB
