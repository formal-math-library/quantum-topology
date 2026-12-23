import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory

/-!
# Brackets are natural in cells of simplices

A cell between two simplices of a pinned space gives a cell between each pair of corresponding
edges, and these fit together by pasting. Consequently the bracket of a triangle, which compares
its long side with the chosen composite of its short sides in the homotopy bicategory of a marked
space, is natural in cells between triangles, and is compatible with horizontal composition.

## Main results

* `CobordismLurie.paste_face`: the faces of a cell of simplices paste.
* `CobordismLurie.face_comp_bracket`: naturality of brackets.
* `CobordismLurie.face_comp_bracket_horCell`: naturality with both short sides moving.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- The edge between two vertices of a simplex is its image under the map of the two vertices. -/
theorem levelMap_mkOfLe {N : ℕ} (ω : levelPoint W N) (i j : Fin (N + 1)) :
    levelMap (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left) ω = edgeOf W ω i j :=
  rfl

/-- The cell between two edges of simplices induced by a cell between the simplices. -/
noncomputable def edgeFace (hW : IsPinned W) {N : ℕ} {ω ω' : levelPoint W N}
    (w : hW.Cell ω ω') (i j : Fin (N + 1)) : hW.Cell (edgeOf W ω i j) (edgeOf W ω' i j) :=
  hW.face (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left) (levelMap_mkOfLe ω i j)
    (levelMap_mkOfLe ω' i j) w

/-- The faces of a cell of simplices paste: the cell between the long sides of two corresponding
triangles is the horizontal composite of the cells between their short sides. -/
theorem paste_face (hW : IsPinned W) {N : ℕ} {ω ω' : levelPoint W N} (w : hW.Cell ω ω')
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    paste hW hij hjk hij hjk (edgeFace hW w i j) (edgeFace hW w j k) = edgeFace hW w i k := by
  have e : ∀ x : levelPoint W N, levelMap (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k)
      le_sup_left le_sup_left) x = triangleOf W x i j k := fun x => rfl
  rw [paste_eq_face hW (hW.face (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k)
      le_sup_left le_sup_left) (e ω) (e ω') w)]
  all_goals
    apply HoPoint.arrow_injective
    simp only [edgeFace]
    rw [IsPinned.arrow_face, IsPinned.arrow_face, IsPinned.arrow_face, HoArrow.map_map,
      ← Functor.map_comp, ← op_comp]
    congr 3
    ext q
    fin_cases q <;>
      simp [SimplexCategory.δ, SimplexCategory.mkOfLeComp, SimplexCategory.mkOfLe,
        sup_of_le_right hij, sup_of_le_right hjk, sup_of_le_right (hij.trans hjk)] <;>
      rfl

variable {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {f f' : MarkedArr h a b} {g g' : MarkedArr h b c}

/-- Brackets are natural in cells between simplices. -/
theorem face_comp_bracket {N : ℕ} {ω ω' : levelPoint W N} (w : h.isPinned.Cell ω ω')
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (α : h.isPinned.Cell (edgeOf W ω' i j) f.edge)
    (β : h.isPinned.Cell (edgeOf W ω' j k) g.edge) :
    edgeFace h.isPinned w i k ≫ bracket hij hjk α β =
      bracket hij hjk (edgeFace h.isPinned w i j ≫ α) (edgeFace h.isPinned w j k ≫ β) := by
  rw [← paste_face h.isPinned w hij hjk, paste_bracket]

/-- The comparisons of the long sides of two simplices with chosen composites intertwine the
cell between the long sides and the horizontal composite of cells between the short sides, as
soon as the latter agree with the cell of simplices. -/
theorem face_comp_bracket_horCell {N : ℕ} {ω ω' : levelPoint W N} (w : h.isPinned.Cell ω ω')
    {i j k : Fin (N + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (α : h.isPinned.Cell (edgeOf W ω i j) f.edge)
    (β : h.isPinned.Cell (edgeOf W ω j k) g.edge)
    (α' : h.isPinned.Cell (edgeOf W ω' i j) f'.edge)
    (β' : h.isPinned.Cell (edgeOf W ω' j k) g'.edge) (φ : f.point ⟶ f'.point)
    (ψ : g.point ⟶ g'.point) (hφ : edgeFace h.isPinned w i j ≫ α' = α ≫ φ)
    (hψ : edgeFace h.isPinned w j k ≫ β' = β ≫ ψ) :
    edgeFace h.isPinned w i k ≫ bracket hij hjk α' β' = bracket hij hjk α β ≫ horCell φ ψ := by
  rw [face_comp_bracket w hij hjk α' β', bracket_horCell, hφ, hψ]

end CobordismLurie
