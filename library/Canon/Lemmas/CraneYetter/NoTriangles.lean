/-
Complexes without triangles have no 4-simplices.
-/
import Canon.Lemmas.StateSum.Examples
import Canon.SimplicialComplex.OrdFourSimplex

/-!
# Complexes without triangles

* `CraneYetter.isEmpty_ordTriangle_of_card_le_two`: a complex whose faces have at most two
  vertices has no ordered triangle; `CraneYetter.isEmpty_ordTriangle_skeleton_one`: the
  skeleton of dimension one has none.
* `CraneYetter.uniqueOrdEdgeSegment`: the segment has exactly one ordered edge.
* `CraneYetter.isEmpty_ordFourSimplex_of_isEmpty_ordTriangle`: a complex without ordered
  triangles has no ordered 4-simplices, since a face of a face of a face of a 4-simplex is a
  triangle.
-/

namespace CraneYetter

open PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- A complex whose faces have at most two vertices has no ordered triangle. -/
theorem isEmpty_ordTriangle_of_card_le_two (h : ∀ s ∈ K.faces, s.card ≤ 2) :
    IsEmpty K.OrdTriangle :=
  ⟨fun t => by
    have h1 := h _ t.2.2.2
    rw [Finset.card_eq_three.mpr ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩]
      at h1
    omega⟩

/-- The skeleton of dimension one has no ordered triangle. -/
theorem isEmpty_ordTriangle_skeleton_one : IsEmpty (skeleton V 1).OrdTriangle :=
  isEmpty_ordTriangle_of_card_le_two fun _ hs => hs.2

/-- The segment, the skeleton of dimension one of the simplex with two vertices, has exactly
one ordered edge. -/
@[reducible] def uniqueOrdEdgeSegment : Unique (skeleton (Fin 2) 1).OrdEdge where
  default := ⟨(0, 1), by decide, Finset.insert_nonempty _ _, Finset.card_le_two⟩
  uniq e := by
    obtain ⟨⟨x, y⟩, hxy, -⟩ := e
    refine Subtype.ext ?_
    have key : ∀ x y : Fin 2, x < y → (x, y) = ((0 : Fin 2), (1 : Fin 2)) := by decide
    exact key x y hxy

/-- A complex without ordered triangles has no ordered 4-simplices. -/
theorem isEmpty_ordFourSimplex_of_isEmpty_ordTriangle [IsEmpty K.OrdTriangle] :
    IsEmpty K.OrdFourSimplex :=
  ⟨fun ξ => isEmptyElim ξ.face0.face0⟩

end CraneYetter
