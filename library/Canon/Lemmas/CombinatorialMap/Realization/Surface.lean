/-
The surface of a combinatorial map.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.Realization.Basic

/-!
# The surface of a combinatorial map

The surface of a combinatorial map is glued from the triangles of its barycentric subdivision.
Each dart has a triangle on its left and one on its right; the corners of these are the vertex at
which the dart starts, the middle of its edge and the centre of the face on the side of the
triangle.

## Main definitions

* `CombinatorialMapB.flagChange`: the triangles that have a side in common.
* `CombinatorialMapB.Realization`: the surface.
* `CombinatorialMapB.closedFace`: the closed faces in it.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- The triangles on the left (`true`) and on the right (`false`) of the first halves of the darts
are exchanged in three ways: with the triangle at the other end of the edge in the same face, with
the triangle at the next edge at the same corner of the face, and with the triangle on the other
side of the dart. The triangles exchanged by the first, the second or the third differ in the
vertex, in the edge or in the face. -/
def flagChange : Fin 3 → Equiv.Perm (D × Bool)
  | 0 => Function.Involutive.toPerm (fun x => (M.flip x.1, !x.2)) fun x => by
      simp [M.flip_flip]
  | 1 => Function.Involutive.toPerm
      (fun x => if x.2 then (M.rot x.1, false) else (M.rot.symm x.1, true)) fun x => by
      obtain ⟨d, _ | _⟩ := x <;> simp
  | 2 => Function.Involutive.toPerm (fun x => (x.1, !x.2)) fun x => by simp

/-- The surface of a combinatorial map: the triangles of the barycentric subdivision, glued along
their sides. -/
abbrev Realization : Type _ :=
  FlagSpace M.flagChange

/-- The cells at the corners of a triangle: a vertex, an edge and a face. -/
def flagFace (x : D × Bool) : F :=
  if x.2 then M.face x.1 else M.face (M.flip x.1)

/-- The closed face `f` of the surface: the triangles around its centre. -/
def closedFace (f : F) : Set M.Realization :=
  {p | ∃ x t, M.flagFace x = f ∧ FlagSpace.mk M.flagChange x t = p}

variable {M}

theorem flagChange_zero (x : D × Bool) : M.flagChange 0 x = (M.flip x.1, !x.2) :=
  rfl

theorem flagChange_one_true (d : D) : M.flagChange 1 (d, true) = (M.rot d, false) :=
  rfl

theorem flagChange_one_false (d : D) : M.flagChange 1 (d, false) = (M.rot.symm d, true) :=
  rfl

theorem flagChange_two (x : D × Bool) : M.flagChange 2 x = (x.1, !x.2) :=
  rfl

/-- Two neighbours have the same cells at their common corners. -/
theorem flagFace_flagChange {i : Fin 3} (hi : i ≠ 2) (x : D × Bool) :
    M.flagFace (M.flagChange i x) = M.flagFace x := by
  obtain ⟨d, b⟩ := x
  fin_cases i
  · show M.flagFace (M.flip d, !b) = _
    cases b <;> simp [flagFace, M.flip_flip]
  · cases b
    · show M.face (M.rot.symm d) = M.face (M.flip d)
      rw [face_flip_eq]
    · show M.face (M.flip (M.rot d)) = M.face d
      rw [face_flip_eq, Equiv.symm_apply_apply]
  · exact absurd rfl hi

theorem vert_flagChange {i : Fin 3} (hi : i ≠ 0) (x : D × Bool) :
    M.vert (M.flagChange i x).1 = M.vert x.1 := by
  obtain ⟨d, b⟩ := x
  fin_cases i
  · exact absurd rfl hi
  · cases b
    · show M.vert (M.rot.symm d) = M.vert d
      rw [← vert_rot_eq M (M.rot.symm d), Equiv.apply_symm_apply]
    · exact vert_rot_eq M d
  · rfl

theorem edge_flagChange {i : Fin 3} (hi : i ≠ 1) (x : D × Bool) :
    M.edge (M.flagChange i x).1 = M.edge x.1 := by
  fin_cases i
  · exact edge_flip_eq M x.1
  · exact absurd rfl hi
  · rfl

/-- Neighbours lie on different sides of their darts. -/
theorem snd_flagChange (i : Fin 3) (x : D × Bool) : (M.flagChange i x).2 = !x.2 := by
  obtain ⟨d, b⟩ := x
  fin_cases i
  · rfl
  · cases b <;> rfl
  · rfl

theorem flagChange_flagChange (i : Fin 3) (x : D × Bool) :
    M.flagChange i (M.flagChange i x) = x := by
  obtain ⟨d, b⟩ := x
  fin_cases i
  · show (M.flip (M.flip d), !!b) = _
    rw [M.flip_flip, Bool.not_not]
  · cases b
    · show (M.rot (M.rot.symm d), false) = _
      rw [Equiv.apply_symm_apply]
    · show (M.rot.symm (M.rot d), true) = _
      rw [Equiv.symm_apply_apply]
  · show (d, !!b) = _
    rw [Bool.not_not]

end CombinatorialMapB
