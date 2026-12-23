import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes

/-!
# The corner of a cancelling pair

The lower right box with the cut of its top edge is the part of the old data of a pair that sees
whether a cap is universal: it is the square together with the triangle of the two short edges and
the long one.  Its boundary is that triangle and the other three sides, so the corner is the
cobase change of the boundary of the unit cell.  Below it are the sides without the long edge,
which are local in the boundary, and those without the right short edge.

## Main definitions

* `CobordismLow.Local.within a b`: the faces with vertices in given sets.
* `CobordismLow.Local.pairCorner`, `cornerBoundary`, `cornerSides`, `cornerLeft`: the corner and
  parts of its boundary.
* `CobordismLow.Local.cornerVertices`: the vertices of its square.

## Main results

* `CobordismLow.Local.exists_isPushout_pairCorner`: the corner is a square attached to its boundary.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

/-- The faces with vertices in given sets. -/
def within (a : Finset (Fin ((pairIndex 0).len + 1))) (b : Finset (Fin ((pairIndex 1).len + 1))) :
    LowerSet (Face 1 pairIndex) where
  carrier := {G | G.1 0 ⊆ a ∧ G.1 1 ⊆ b}
  lower' _ _ hle h := ⟨(hle.1 0).trans h.1, (hle.1 1).trans h.2⟩

/-- The corner: the lower right box and the triangle on its top edge. -/
def pairCorner : LowerSet (Face 1 pairIndex) :=
  within ({1, 2, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) ⊓
    avoiding (k := pairIndex) ({2} : Finset (Fin 4)) ({0} : Finset (Fin 3))

/-- The corner without its square. -/
def cornerBoundary : LowerSet (Face 1 pairIndex) :=
  pairCorner ⊓ avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3))

/-- The sides of the corner without the long top edge: the two short edges and the other three
sides. -/
def cornerSides : LowerSet (Face 1 pairIndex) :=
  cornerBoundary ⊓ avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({1} : Finset (Fin 3))

/-- The sides without the right short edge. -/
def cornerLeft : LowerSet (Face 1 pairIndex) :=
  cornerSides ⊓ avoiding (k := pairIndex) ({2, 3} : Finset (Fin 4)) ({1} : Finset (Fin 3))

/-- The boundary is part of the corner. -/
theorem cornerBoundary_le : cornerBoundary ≤ pairCorner :=
  inf_le_left

/-- The short edges and the other sides are part of the boundary. -/
theorem cornerSides_le : cornerSides ≤ cornerBoundary :=
  inf_le_left

/-- The left part is part of the sides. -/
theorem cornerLeft_le : cornerLeft ≤ cornerSides :=
  inf_le_left

/-- The corner lies in the data outside the upper left box. -/
theorem pairCorner_le_old : pairCorner ≤ pairOld := by
  rintro G ⟨⟨h0, h1⟩, h2⟩
  have nb : ∀ {s : Finset (Fin 3)}, (2 : Fin 3) ∈ s → ¬ s ⊆ G.1 1 := fun hs h ↦
    (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (h1 (h hs))
  have na : ∀ {s : Finset (Fin 4)}, (0 : Fin 4) ∈ s → ¬ s ⊆ G.1 0 := fun hs h ↦
    (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (h0 (h hs))
  have hc : ∀ {s : Finset (Fin 3)}, (0 : Fin 3) ∈ s →
      ¬ (0 ∈ G.2 ∧ ({2} : Finset (Fin 4)) ⊆ G.1 0 ∧ s ⊆ G.1 1) := fun hs h ↦
    h2 ⟨h.1, h.2.1, Finset.singleton_subset_iff.2 (h.2.2 hs)⟩
  refine ⟨⟨⟨⟨⟨⟨hc ?_, hc ?_⟩, fun h ↦ nb ?_ h.2.2⟩, fun h ↦ nb ?_ h.2.2⟩,
    fun h ↦ na ?_ h.2.1⟩, fun h ↦ na ?_ h.2.1⟩, fun h ↦ na ?_ h.2.1⟩ <;> decide

/-- The vertices of the square of the corner. -/
abbrev cornerVertices :
    ∀ i : Fin 2, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  boxVertices 1 3 (by decide) 0 1 (by decide)

/-- **The corner is its square attached to its boundary.** -/
theorem exists_isPushout_pairCorner :
    ∃ (w : (part (boundary 1 unitIndex)).toDiagram ⟶ (part cornerBoundary).toDiagram)
      (c : corep (Index.mk 1 unitIndex) ⟶ (part pairCorner).toDiagram),
      w ≫ (part cornerBoundary).ι = (part (boundary 1 unitIndex)).ι ≫
          faceMap cornerVertices (Function.Embedding.refl (Fin 1)) ∧
        c ≫ (part pairCorner).ι = faceMap cornerVertices (Function.Embedding.refl (Fin 1)) ∧
        IsPushout w (part (boundary 1 unitIndex)).ι
          (Sub.homOfLE (part_mono cornerBoundary_le)) c := by
  have h : embFace cornerVertices (Function.Embedding.refl (Fin 1)) (topFace 1 unitIndex) ∈
      pairCorner := by
    have e₀ : (Finset.univ : Finset (Fin 2)).map (cornerVertices 0).toEmbedding =
        ({1, 3} : Finset (Fin 4)) := rfl
    have e₁ : (Finset.univ : Finset (Fin 2)).map (cornerVertices 1).toEmbedding =
        ({0, 1} : Finset (Fin 3)) := rfl
    exact ⟨⟨e₀.subset.trans (by decide : ({1, 3} : Finset (Fin 4)) ⊆ {1, 2, 3}), e₁.subset⟩,
      fun h' ↦
      (by decide : ¬ ({2} : Finset (Fin 4)) ⊆ {1, 3}) (h'.2.1.trans e₀.subset)⟩
  have hcov : ∀ G ∈ pairCorner,
      G ∉ avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) →
      ∀ i, G.1 i ⊆ (Finset.univ : Finset (Fin 2)).map (cornerVertices i).toEmbedding := by
    intro G hG hn i
    obtain ⟨⟨h0, h1⟩, h2⟩ := hG
    obtain ⟨hl, h13, h01⟩ := not_not.1 hn
    intro x hx
    match i, x, hx with
    | 0, x, hx =>
      rcases (by decide : ∀ y : Fin 4, y ∈ ({1, 2, 3} : Finset (Fin 4)) → y = 1 ∨ y = 2 ∨ y = 3)
        x (h0 hx) with rfl | rfl | rfl
      · exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
      · exact absurd ⟨hl, Finset.singleton_subset_iff.2 hx,
          Finset.singleton_subset_iff.2 (h01 (Finset.mem_insert_self _ _))⟩ h2
      · exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩
    | 1, x, hx =>
      rcases (by decide : ∀ y : Fin 3, y ∈ ({0, 1} : Finset (Fin 3)) → y = 0 ∨ y = 1)
        x (h1 hx) with rfl | rfl
      · exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
      · exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩
  obtain ⟨w, hw, sq⟩ := isPushout_box (v := cornerVertices) cornerBoundary_le rfl h rfl rfl hcov
  exact ⟨w, _, hw, Sub.lift_ι _ _ _, sq⟩

end CobordismLow.Local
