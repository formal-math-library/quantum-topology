/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Pattern
import Canon.Lemmas.StateSum.AssignSum
import Canon.Lemmas.StateSum.LabelModel

/-!
# The state sum of a glued system

In a glued system of tetrahedra the edges, faces and vertices are the points of their middles.  A
label of an edge is one of the degree of the edge run from its last to its first vertex, a state
of a face is one of the states of the labels around it.

## Main definitions

* `DefectTQFT.TetraSystem.faceCentre`, `DefectTQFT.TetraSystem.faceCentres`,
  `DefectTQFT.TetraSystem.vertexPoints`: the middles of faces and the vertices.
* `DefectTQFT.SurgeryHQFT.systemSum`: the state sum.

## Main results

* `DefectTQFT.SurgeryHQFT.colourDeg_edgeCentre`, `DefectTQFT.SurgeryHQFT.stateSet_faceCentre`:
  the degrees of edges and the states of faces do not depend on the tetrahedron.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace DefectTQFT

namespace TetraSystem

/-- The middle of the face opposite a vertex. -/
def faceMiddle (j : Fin 4) : stdSimplex ℝ (Fin 4) :=
  stdSimplex.map j.succAbove stdSimplex.barycenter

theorem faceMiddle_eq_zero_iff (j i : Fin 4) : faceMiddle j i = 0 ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ stdSimplex.map_succAbove_apply_self j _⟩
  by_contra hij
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
  exact (show (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).1 l ≠ 0 by simp)
    ((stdSimplex.map_succAbove_apply j _ l).symm.trans h)

theorem card_faceMiddle_eq_zero (j : Fin 4) :
    (Finset.univ.filter fun i => faceMiddle j i = 0).card ≤ 1 :=
  Finset.card_le_one.2 fun a ha b hb => by
    rw [(faceMiddle_eq_zero_iff j a).1 (Finset.mem_filter.1 ha).2,
      (faceMiddle_eq_zero_iff j b).1 (Finset.mem_filter.1 hb).2]

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The point in the middle of a face of a tetrahedron. -/
def faceCentre (t : Fin T.card) (j : Fin 4) : W :=
  T.cell t (faceMiddle j)

/-- The middles of the faces. -/
def faceCentres : Finset W :=
  Finset.univ.image fun a : Fin T.card × Fin 4 => T.faceCentre a.1 a.2

/-- The vertices. -/
def vertexPoints : Finset W :=
  Finset.univ.image fun a : Fin T.card × Fin 4 => T.cell a.1 (stdSimplex.vertex a.2)

theorem mem_faceCentres {x : W} : x ∈ T.faceCentres ↔ ∃ t j, T.faceCentre t j = x := by
  simp [faceCentres]

theorem mem_vertexPoints {x : W} :
    x ∈ T.vertexPoints ↔ ∃ t i, T.cell t (stdSimplex.vertex i) = x := by
  simp [vertexPoints]

/-- Faces with one middle are equal or glued. -/
theorem eq_or_mate_of_faceCentre_eq {a b : Fin T.card × Fin 4}
    (h : T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2) : a = b ∨ T.mate a = some b := by
  rcases T.cell_injective a.1 b.1 _ _ (card_faceMiddle_eq_zero a.2) h with
    ⟨ht, hj⟩ | ⟨j, j', hm, hj, hj', -⟩
  · refine Or.inl (Prod.ext ht ((faceMiddle_eq_zero_iff b.2 a.2).1 ?_))
    exact hj ▸ (faceMiddle_eq_zero_iff a.2 a.2).2 rfl
  · rw [faceMiddle_eq_zero_iff] at hj hj'
    subst hj hj'
    exact Or.inr hm

/-- Equal middles of faces have equal middles of edges. -/
theorem edgeCentre_eq_of_faceCentre_eq {a b : Fin T.card × Fin 4}
    (h : T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2) (i l : Fin 3) :
    T.edgeCentre a.1 (a.2.succAbove i) (a.2.succAbove l) =
      T.edgeCentre b.1 (b.2.succAbove i) (b.2.succAbove l) := by
  rcases T.eq_or_mate_of_faceCentre_eq h with rfl | hm
  · rfl
  · rw [edgeCentre, edgeCentre, ← map_edgeMiddle, ← map_edgeMiddle]
    exact T.cell_face a b hm _

end TetraSystem

namespace SurgeryHQFT

open TetraSystem StateSum

variable {W : Type} [TopologicalSpace W] {B : Set W} {G : Type w'} [Group G]
  (ρ : PathDegree W G) (T : TetraSystem W B)

/-- The degree of the label of an edge, by its middle: the degree of the edge run backwards. -/
def colourDeg (p : W) : G :=
  (ρ.centreValue T id p)⁻¹

/-- The degree of a label is that of the edge run backwards, in every tetrahedron. -/
theorem colourDeg_edgeCentre (hT : T.IsGlued) {t : Fin T.card} {a b : Fin 4} (hab : a < b) :
    colourDeg ρ T (T.edgeCentre t a b) = ρ.deg (T.edge t b a) := by
  rw [colourDeg, ρ.centreValue_eq id hT hab]
  exact inv_eq_of_mul_eq_one_right (by rw [id, ← ρ.deg_edge_trans, ρ.deg_edge_self])

variable {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k)

/-- The states of a face, by its middle, for labels on the middles of the edges. -/
def stateSet (χ : W → J) (x : W) : Finset I₀ :=
  if h : ∃ t j, T.faceCentre t j = x then
    st (χ (T.edgeCentre h.choose (h.choose_spec.choose.succAbove 1) (h.choose_spec.choose.succAbove 2)))
      (χ (T.edgeCentre h.choose (h.choose_spec.choose.succAbove 0) (h.choose_spec.choose.succAbove 2)))
      (χ (T.edgeCentre h.choose (h.choose_spec.choose.succAbove 0) (h.choose_spec.choose.succAbove 1)))
  else ∅

/-- The states of a face are those of its labels, in either tetrahedron. -/
theorem stateSet_faceCentre (χ : W → J) (t : Fin T.card) (j : Fin 4) :
    stateSet T st χ (T.faceCentre t j) =
      st (χ (T.edgeCentre t (j.succAbove 1) (j.succAbove 2)))
        (χ (T.edgeCentre t (j.succAbove 0) (j.succAbove 2)))
        (χ (T.edgeCentre t (j.succAbove 0) (j.succAbove 1))) := by
  have h : ∃ t' j', T.faceCentre t' j' = T.faceCentre t j := ⟨t, j, rfl⟩
  rw [stateSet, dif_pos h]
  have he := T.edgeCentre_eq_of_faceCentre_eq (a := (h.choose, h.choose_spec.choose)) (b := (t, j))
    h.choose_spec.choose_spec
  simp only at he
  simp only [he]

/-- The weight of a tetrahedron for labels on the middles of edges and states on those of faces. -/
def cellWeight (t : Fin T.card) (χ : W → J) (s : W → I₀) : k :=
  (if T.positive t then gp else gn) (χ (T.edgeCentre t 0 1)) (χ (T.edgeCentre t 0 2))
    (χ (T.edgeCentre t 1 2)) (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 1 3))
    (χ (T.edgeCentre t 0 3)) (s (T.faceCentre t 0)) (s (T.faceCentre t 1)) (s (T.faceCentre t 2))
    (s (T.faceCentre t 3))

/-- **The state sum of a glued system**: over the labels of the edges of their degrees and the
states of the faces, the products of the weights of the tetrahedra and of the edges, divided by
`c` to the number of vertices. -/
def systemSum [Nonempty J] [Nonempty I₀] : k :=
  c⁻¹ ^ T.vertexPoints.card *
    assignSum (fun p => col (colourDeg ρ T p)) T.edgeCentres (fun _ => Classical.arbitrary J)
      fun χ => (∏ p ∈ T.edgeCentres, d (χ p)) *
        assignSum (stateSet T st χ) T.faceCentres (fun _ => Classical.arbitrary I₀) fun s =>
          ∏ t, cellWeight T gp gn t χ s

end SurgeryHQFT

end DefectTQFT

end
