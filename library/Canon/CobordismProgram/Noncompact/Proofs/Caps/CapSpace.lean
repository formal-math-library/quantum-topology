import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSpace
import Canon.CobordismProgram.Noncompact.Proofs.Caps.UnitPins

/-!
# Comparing universal caps over given left sides, for every target

The comparison of the right short edges of corners with the same left sides, of which the first
has a universal cap, without asking the target for adjoints.

## Main results

* `CobordismProgram.Noncompact.existsUnique_rightCell`, `isIso_rightCell`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Bicategory
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

namespace CobordismProgram.Noncompact

section Pins

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
  {L L' : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
  {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}

/-- **The comparison of right edges.**  From a universal cap at given pins there is exactly one
cell of right edges with the identity on the left ones which carries its square to a given cell
onto the long side of a triangle with the same left edge. -/
theorem existsUnique_rightCell (hy : IsUnitCorner y hZ)
    (hF : Canon.IsInjectivelyFibrant Z)
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (idArr a).edge) [IsIso φ]
    (h01 : edgeOf (pinned (diagramCells Z)) L' 0 1 = edgeOf (pinned (diagramCells Z)) L 0 1)
    (w' : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L' 0 2)) :
    ∃! θ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2)
        (edgeOf (pinned (diagramCells Z)) L' 1 2),
      w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := (by decide : (1 : Fin 3) ≤ 2))
        (hij' := (by decide : (0 : Fin 3) ≤ 1)) (hjk' := (by decide : (1 : Fin 3) ≤ 2))
        (eqToHom (congrArg HoPoint.mk h01.symm)) θ = w' := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  let σ := pinnedMark (diagramCells Z)
  have ends : ∀ {M : levelPoint (pinned (diagramCells Z)) 2}
      (v : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) M 0 2)),
      markAt σ M 0 = a.mark ∧ markAt σ M 2 = a.mark := by
    intro M v
    obtain ⟨h₁, h₂⟩ := markOf_eq_of_cell (h := h) v
    obtain ⟨e₁, e₂⟩ := IsPinned.levelMap_edge_vertex M (by decide : (0 : Fin 3) ≤ 2)
    obtain ⟨p₁, p₂⟩ := markOf_eq_of_cell (h := h) φ
    exact ⟨(congrArg (markOf σ) e₁).symm.trans (h₁.symm.trans (p₁.trans (idArr a).start_eq)),
      (congrArg (markOf σ) e₂).symm.trans (h₂.symm.trans (p₂.trans (idArr a).end_eq))⟩
  obtain ⟨e₀, e₁⟩ := IsPinned.levelMap_edge_vertex L (by decide : (0 : Fin 3) ≤ 1)
  obtain ⟨e₁', e₂⟩ := IsPinned.levelMap_edge_vertex L (by decide : (1 : Fin 3) ≤ 2)
  obtain ⟨e₁'', e₂'⟩ := IsPinned.levelMap_edge_vertex L' (by decide : (1 : Fin 3) ≤ 2)
  let b : MarkedBicat h := ⟨markAt σ L 1⟩
  have hb : markAt σ L' 1 = b.mark :=
    (congrArg (markOf σ)
      (IsPinned.levelMap_edge_vertex L' (by decide : (0 : Fin 3) ≤ 1)).2).symm.trans
      ((congrArg (fun e => markOf σ (endOf e)) h01).trans (congrArg (markOf σ) e₁))
  let f : a ⟶ b := ⟨edgeOf (pinned (diagramCells Z)) L 0 1,
    (congrArg (markOf σ) e₀).trans (ends w).1, congrArg (markOf σ) e₁⟩
  let g : b ⟶ a := ⟨edgeOf (pinned (diagramCells Z)) L 1 2,
    congrArg (markOf σ) e₁', (congrArg (markOf σ) e₂).trans (ends w).2⟩
  let g' : b ⟶ a := ⟨edgeOf (pinned (diagramCells Z)) L' 1 2,
    (congrArg (markOf σ) e₁'').trans hb, (congrArg (markOf σ) e₂').trans (ends w').2⟩
  let one : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge := 𝟙 _
  let one' : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2) g.edge := 𝟙 _
  have : IsIso one := IsIso.id _
  have : IsIso one' := IsIso.id _
  obtain ⟨adj, hη⟩ := exists_adjunction_of_isUnitCorner hy hF hL hk hw (f := f) (g := g) one one' φ
  let α : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L' 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk h01)
  let β : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L' 1 2) g'.edge := 𝟙 _
  have : IsIso β := IsIso.id _
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) α β
  let B := bracket (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide) α β
  have key : ∀ θ, (w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2))
      (eqToHom (congrArg HoPoint.mk h01.symm)) θ) ≫ B = capMap w one g' θ := fun θ => by
    rw [Category.assoc, capMap]
    refine congrArg (w ≫ ·) ((paste_bracket _ θ α β).trans ?_)
    rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  obtain ⟨θ, hθ, huniq⟩ :=
    ((isCap_of_unit one' φ adj hη) g').existsUnique (w' ≫ B)
  exact ⟨θ, (cancel_mono B).1 ((key θ).trans hθ),
    fun θ' hθ' => huniq θ' ((key θ').symm.trans (congrArg (· ≫ B) hθ'))⟩

/-- Between two universal caps the comparison of right edges is invertible. -/
theorem isIso_rightCell (hy : IsUnitCorner y hZ) (hy' : IsUnitCorner y' hZ)
    (hF : Canon.IsInjectivelyFibrant Z)
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    (hL' : mapPoint (pinnedι (diagramCells Z)) L' = cornerTop y')
    (hk' : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k' = cornerBox y')
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (idArr a).edge) [IsIso φ]
    (h01 : edgeOf (pinned (diagramCells Z)) L' 0 1 = edgeOf (pinned (diagramCells Z)) L 0 1)
    {w' : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L' 0 2)}
    (hw' : HoPoint.arrow w' = HoArrow.ofEdge k')
    {θ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2)
        (edgeOf (pinned (diagramCells Z)) L' 1 2)}
    (hθ : w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2))
      (eqToHom (congrArg HoPoint.mk h01.symm)) θ = w') : IsIso θ := by
  obtain ⟨θ', hθ', -⟩ := existsUnique_rightCell hy' hF hL' hk' hw' φ h01.symm w
  refine ⟨θ', ?_, ?_⟩
  · refine (existsUnique_rightCell hy hF hL hk hw φ rfl w).unique ?_ ?_
    · conv_rhs => rw [← hθ', ← hθ]
      rw [Category.assoc, paste_comp, eqToHom_trans]
    · rw [eqToHom_refl, paste_id, Category.comp_id]
  · refine (existsUnique_rightCell hy' hF hL' hk' hw' φ rfl w').unique
      ?_ ?_
    · conv_rhs => rw [← hθ, ← hθ']
      rw [Category.assoc, paste_comp, eqToHom_trans]
    · rw [eqToHom_refl, paste_id, Category.comp_id]

end Pins

end CobordismProgram.Noncompact
