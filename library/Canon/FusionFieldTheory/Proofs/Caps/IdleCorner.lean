import Canon.FusionFieldTheory.Proofs.Caps.CornerOfAdjunction

/-!
# Caps over boundaries with idle sides

Let the bottom and the two columns of a boundary of the corner be idle at one point. Then an
adjunction between pinned edges over the short edges of the top, with the pins of that point at
both outer ends, bounds a universal cap whose square carries the unit: followed by the bracket it
is the unit after an invertible cell.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_isUnitCorner_of_idle`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The idle pinned column at a pinned point. -/
abbrev idleColumn (p : levelPoint (pinned (diagramCells Z)) 0) :
    ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
  rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) p

/-- The ends of an idle column are its point. -/
theorem map_idleColumn (p : levelPoint (pinned (diagramCells Z)) 0) (r : Fin 2) :
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌)
        (idleColumn p) = p := by
  change ((pinned (diagramCells Z) _⦋0⦌).map _).app (op ⦋0⦌)
    (((pinned (diagramCells Z) _⦋0⦌).map _).app (op ⦋0⦌) p) = p
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌), op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- **Caps over idle sides.** When the bottom and the columns are idle at the point of `p` and the
top is pinned by `p` at both outer ends, the unit of an adjunction between its short edges is the
square of a universal cap: followed by the bracket of the short edges, the square is the unit
after an invertible cell. -/
theorem exists_isUnitCorner_of_idle (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    (p : levelPoint (pinned (diagramCells Z)) 0)
    (hbottom : cellValue β (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_cornerBoundary (by decide) (by decide)
          (Or.inl (by decide)) (Or.inr (Or.inr (by decide)))) =
      Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) (mapPoint (pinnedι (diagramCells Z)) p))
    (hcolumns : ∀ i : Fin 2, cellValue β (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
        (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
          (Or.inl (by fin_cases i <;> decide))
          (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))) =
      rowAt (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (mapPoint (pinnedι (diagramCells Z)) p))
    {L : levelPoint (pinned (diagramCells Z)) 2}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = boundaryTop β)
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L = p)
    {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    (ha : markOf (pinnedMark (diagramCells Z)) p = a.mark) {f : a ⟶ b} {g : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 1 2) g.edge) [IsIso i₁₂]
    (adj : f ⊣ g) :
    ∃ (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌)
      (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells Z)) (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p) 0 1)
          (edgeOf (pinned (diagramCells Z)) L 0 2)),
      (cornerBoundaryMap Z).app (op ⦋0⦌) y = β ∧
        imageAt (pinnedι (diagramCells Z)) k = cornerBox y ∧
        (squareColumns (pinned (diagramCells Z)) (op ⦋1⦌)).app (op ⦋0⦌) k =
          (idleColumn p, idleColumn p) ∧
        HoPoint.arrow w = HoArrow.ofEdge k ∧
        IsUnitCorner y hZ ∧
        ∃ φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
            (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
              (edgeOf (pinned (diagramCells Z)) (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p)
                0 1) (idArr a).edge,
          IsIso φ ∧ w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide)
              i₀₁ i₁₂ = φ ≫ adj.unit := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  let t := Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p
  let φ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) t 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk ((edgeOf_self t).trans
      ((congrArg (Bridge.levelMap _) (levelMap_const_self p).symm).trans
        (levelMap_σ_vertex p 0)))) ≫
      unitCell (a := a) p 0 ((congrArg (markOf _) (levelMap_const_self p)).trans ha)
  have ht : mapPoint (pinnedι (diagramCells Z)) t =
      Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) (mapPoint (pinnedι (diagramCells Z)) p) :=
    (levelMap_mapPoint (pinnedι (diagramCells Z)) _ p).symm
  have hpv : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t = p := fun i =>
    (IsPinned.levelMap_levelMap (by decide +revert) p).trans (levelMap_const_self p)
  obtain ⟨y, k, w, hy, hk, hkc, hwk, hw, hU⟩ := exists_isUnitCorner_of_adjunction hF hZ β (L := L)
    (t := t) (c := fun _ => idleColumn p) hL (ht.trans hbottom.symm)
    (fun i => (rowAt_imageAt (pinnedι (diagramCells Z)) _ p).symm.trans (hcolumns i).symm)
    (fun i => (hpv i).trans (map_idleColumn p 0).symm)
    (fun i => (hLp i).trans (map_idleColumn p 1).symm) i₀₁ i₁₂ φ adj
  exact ⟨y, k, w, hy, hk, Prod.ext (hkc 0) (hkc 1), hwk, hU, φ, inferInstance, hw⟩

end CobordismLow.DimensionTwo.DualPart
