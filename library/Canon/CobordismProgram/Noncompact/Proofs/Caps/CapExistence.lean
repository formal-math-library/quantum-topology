import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence
import Canon.CobordismProgram.Noncompact.Proofs.Caps.LeftAdjointEdge

/-!
# Existence of universal caps, for every target

Left sides with idle bottom have a universal cap as soon as their short edge is a left adjoint;
further adjoints are not needed.

## Main results

* `CobordismProgram.Noncompact.exists_isUnitCorner`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

namespace CobordismProgram.Noncompact

variable {Z : Local.Diagram 2}

/-- A short edge which is a left adjoint lifts to an arrow of marked pins out of a given pin of its
start, with a right adjoint. -/
theorem exists_pinned_shortEdge (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {p : levelPoint (pinned (diagramCells Z)) 0}
    (hp : mapPoint (pinnedι (diagramCells Z)) p = cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (columnFace_mem_cornerLeft 0 (by decide)))
    (hpm : markOf (pinnedMark (diagramCells Z)) p = a.mark)
    (hadj : IsLeftAdjointEdge (diagramCells Z) (leftEdge o)) :
    ∃ (b : MarkedBicat _) (f : a ⟶ b) (g : b ⟶ a), Nonempty (Bicategory.Adjunction f g) ∧
      mapPoint (pinnedι (diagramCells Z)) f.edge = leftEdge o ∧
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) f.edge = p := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  obtain ⟨y₁, hy₁⟩ := exists_pinned_vertex (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) (leftEdge o))
  obtain ⟨F, hF', hFv⟩ := exists_pinned_point (leftEdge o) ![p, y₁] fun i => by
    fin_cases i
    exacts [hp.trans (Eq.trans (cellValue_congr o (h' :=
        (congrArg (fun θ : ⦋0⦌ ⟶ ⦋3⦌ => Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
          (pairFace θ _) ∈ Local.cornerLeft) (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫
            SimplexCategory.mkOfLe (n := 3) 1 2 _ =
              SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)).mpr (columnFace_mem_cornerLeft 0 (by decide)))
        (show SimplexCategory.const ⦋0⦌ ⦋3⦌ ((![1, 3] : Fin 2 → Fin 4) 0) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)
            by decide) rfl) (map_fst_cellValue o _).symm), hy₁]
  let b : MarkedBicat h := ⟨markOf (pinnedMark (diagramCells Z)) y₁⟩
  let f : a ⟶ b := ⟨F, (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark _) (Bridge.levelMap θ F))
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
        ((congrArg (markOf _) (hFv 0)).trans hpm),
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark _) (Bridge.levelMap θ F))
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
        (congrArg (markOf _) (hFv 1))⟩
  obtain ⟨g, ⟨adj⟩⟩ := exists_rightAdjoint (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌)) f (hF'.symm ▸ hadj)
  exact ⟨b, f, g, ⟨adj⟩, hF', hFv 0⟩

/-- **Existence.** Left sides with idle bottom and a short edge which is a left adjoint have a
universal cap. -/
theorem exists_isUnitCorner (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {x : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (leftBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsLeftAdjointEdge (diagramCells Z) (leftEdge o)) :
    ∃ y, (cornerLeftMap Z).app (op ⦋0⦌) y = o ∧ IsUnitCorner y hZ := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  obtain ⟨a, t, φ, c, hφ, ht, hc, hcb, htop, htopm⟩ := exists_pinned_leftColumns hF hZ o hbottom
  let top : Fin 2 → levelPoint (pinned (diagramCells Z)) 0 := fun i =>
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (c i)
  obtain ⟨b, f, g, ⟨adj⟩, hf, hf₀⟩ :=
    exists_pinned_shortEdge hZ o (htop 0) (htopm 0) hadj
  -- a triangle of the two, moved over the left sides
  obtain ⟨s, hs₁, hs₂⟩ := h.exists_two f.edge g.edge (f.end_eq.trans g.start_eq.symm)
  have hse : markOf (pinnedMark (diagramCells Z))
      (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) s) =
        markOf (pinnedMark (diagramCells Z)) (top 1) :=
    ((congrArg (markOf _)
      (IsPinned.levelMap_edge_vertex s (i := 1) (j := 2) (by decide)).2).symm.trans
      ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hs₂)).trans g.end_eq)).trans
        (htopm 1).symm
  have := (h.row (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have := (h.row (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ hs₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq _ (h.π₀_eq_of_mark_eq hse)
  obtain ⟨β, Γ, hβ, hΓ₁, hΓ₀, hΓa, hΓb⟩ := exists_extend_left hF hZ o
    (mapPoint (pinnedι _) s) (imageAt (pinnedι _) e₁.edge) (imageAt (pinnedι _) e₂.edge)
    ((SSet.δ_naturality_apply _ 1 e₁.edge).symm.trans ((congrArg (mapPoint _) e₁.src_eq).trans
      ((IsPinned.mapPoint_edgeOf _ s 0 1).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ =>
        Bridge.levelMap θ (mapPoint (pinnedι _) s)) (by decide)))))
    ((SSet.δ_naturality_apply _ 0 e₁.edge).symm.trans ((congrArg (mapPoint _) e₁.tgt_eq).trans hf))
    ((SSet.δ_naturality_apply _ 1 e₂.edge).symm.trans ((congrArg (mapPoint _) e₂.src_eq).trans
      (levelMap_mapPoint _ _ s).symm))
    ((SSet.δ_naturality_apply _ 0 e₂.edge).symm.trans
      ((congrArg (mapPoint _) e₂.tgt_eq).trans (htop 1)))
  obtain ⟨L, hL, hL₀₁, hL₂, hπ⟩ :=
    exists_pinned_triangle_end hΓ₁ hΓa hΓb e₁.src_eq e₂.src_eq
  have hL₀₁' : edgeOf (pinned (diagramCells Z)) L 0 1 = f.edge := hL₀₁.trans e₁.tgt_eq
  obtain ⟨hv₀, hv₁⟩ := IsPinned.levelMap_edge_vertex L (i := (0 : Fin 3)) (j := 1) (by decide)
  let g' : b ⟶ a := ⟨edgeOf (pinned (diagramCells Z)) L 1 2,
    (congrArg (markOf _) ((IsPinned.levelMap_edge_vertex L (i := 1) (j := 2) (by decide)).1.trans
      hv₁.symm)).trans ((congrArg (fun e => markOf (pinnedMark _) (endOf e)) hL₀₁').trans f.end_eq),
    (congrArg (markOf _) ((IsPinned.levelMap_edge_vertex L (i := 1) (j := 2) (by decide)).2.trans
      (hL₂.trans e₂.tgt_eq))).trans (htopm 1)⟩
  obtain ⟨ig⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := g.point) (q := g'.point) (hs₂.symm.trans (IsMarked.π₀_levelMap_eq _ hπ))
  let adj' := adj.ofIsoRight (isoOfCell ig)
  let i₀₁ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk hL₀₁')
  let i₁₂ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2) g'.edge := 𝟙 _
  let m : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 2) (compArr f g').edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g') (by decide) (by decide) i₀₁ i₁₂
  have : IsIso m := isIso_bracket _ _
  let u : h.isPinned.Cell (idArr a).edge (compArr f g').edge := adj'.unit
  let φ' : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) t 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (edgeOf_self t)) ≫ φ
  -- the square
  have hrest : ∀ {p q : ℕ} {α : ⦋p⦌ ⟶ ⦋3⦌} {γ : ⦋q⦌ ⟶ ⦋2⦌} (h₁ h₂),
      cellValue o α γ h₁ = cellValue β α γ h₂ := fun {p q α γ} h₁ h₂ =>
    (congrArg (fun z => cellValue z α γ h₁) hβ.symm).trans rfl
  obtain ⟨y, k, hy, hLk, hk, hw⟩ := exists_corner_of_cell hF hZ β (L := L) (t := t) (c := c)
    (hL.trans hΓ₀) (ht.trans (hrest _ _)) (fun i => (hc i).trans (hrest _ _)) hcb (fun i => by
      fin_cases i
      · exact (hv₀.symm.trans (congrArg startOf hL₀₁')).trans
          ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Bridge.levelMap θ f.edge) (by decide :
            SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans hf₀)
      · exact hL₂.trans e₂.tgt_eq) (φ' ≫ u ≫ inv m)
  refine ⟨y, ?_, L, t, k, φ' ≫ u ≫ inv m, a, b, f, g', i₀₁, i₁₂, φ', adj', hLk, hk, hw,
    inferInstance, inferInstance, inferInstance, ?_⟩
  · refine Eq.trans ?_ ((congrArg (fun z => (boundaryLeftMap Z).app (op ⦋0⦌) z) hy).trans hβ)
    rfl
  · show (φ' ≫ u ≫ inv m) ≫ m = φ' ≫ u
    simp only [φ', Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end CobordismProgram.Noncompact
