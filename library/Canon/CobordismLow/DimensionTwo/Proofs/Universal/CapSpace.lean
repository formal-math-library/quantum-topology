import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapExistence
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins

/-!
# Corners with given left sides

Pins of one corner give pins of another with the same left sides, and when the first has a
universal cap there is one cell between their right short edges which carries the square of the
first to that of the second; between two universal caps it is invertible.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_pins_of_left`: common pins.
* `CobordismLow.DimensionTwo.DualPart.IsUnitCorner.existsUnique_rightCell`: the comparison of
  the right edges, with `IsUnitCorner.isIso_rightCell`.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Bicategory
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

/-- Corners with the same left sides have the same values there. -/
theorem cellValue_eq_of_left {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
    (e : (cornerLeftMap Z).app (op ⦋0⦌) y = (cornerLeftMap Z).app (op ⦋0⦌) y') {a b : ℕ}
    {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.cornerLeft)
    {h'} : cellValue y α β h' = cellValue y' α β h' :=
  congrArg (fun o => cellValue o α β h) e

/-- The vertices of the triangle on the top lie in the left sides. -/
theorem topVertex_mem_cornerLeft (v : Fin 3) :
    Local.face (d := Local.Index.mk 1 (cellIndex 0 0)) (pairFace
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ Local.cornerLeft := by
  refine pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary ?_ (by decide)
    (Or.inr (by decide)) (Or.inr (Or.inl (by decide)))) ?_ ?_
  · fin_cases v <;> decide
  · fin_cases v
    exacts [Or.inl (Or.inr (by decide)), Or.inl (Or.inl (by decide)), Or.inl (Or.inl (by decide))]
  · fin_cases v
    exacts [Or.inl (Or.inl (by decide)), Or.inl (Or.inr (by decide)), Or.inl (Or.inl (by decide))]

/-- The left short edge lies in the left sides. -/
theorem firstEdge_mem_cornerLeft :
    Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace
      (SimplexCategory.δ (2 : Fin 3) ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈ Local.cornerLeft :=
  pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
    (Or.inr (by decide)) (Or.inl (Or.inr (by decide)))) (Or.inl (Or.inr (by decide)))
    (Or.inl (Or.inr (by decide)))

/-- The bottom lies in the left sides. -/
theorem bottom_mem_cornerLeft :
    Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3))) ∈ Local.cornerLeft :=
  pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
    (Or.inl (by decide)) (Or.inr (Or.inr (by decide)))) (Or.inr (by decide)) (Or.inr (by decide))

/-- The columns of the square lie in the left sides. -/
theorem column_mem_cornerLeft (i : Fin 2) :
    Local.face (d := Local.Index.mk 1 (cellIndex 0 1)) (pairFace
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3))) ∈ Local.cornerLeft := by
  have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) =
      SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i) := by revert i; decide
  rw [e]
  exact columnFace_mem_cornerLeft i (by decide)

/-- The left sides are part of the corner. -/
theorem cornerLeft_le_pairCorner : Local.cornerLeft ≤ Local.pairCorner :=
  (Local.cornerLeft_le.trans Local.cornerSides_le).trans Local.cornerBoundary_le

/-- Two vertices of an edge of a triangle. -/
theorem levelMap_edgeOf_vertex {W : SimplicialObject (SimplicialObject SSet.{0})}
    (L : levelPoint W 2) (i j : Fin 3) (hij : i ≤ j) (v : Fin 2) :
    Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (edgeOf W L i j) =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![i, j] v)) L := by
  refine IsPinned.levelMap_levelMap ?_ L
  ext q
  fin_cases q
  fin_cases v <;> simp [SimplexCategory.mkOfLe, sup_of_le_right hij]

section Pins

variable {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
  {L L' : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
  {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}

/-- **Common pins.**  Pins of one corner give pins of another with the same left sides: the same
bottom, columns and vertices. -/
theorem exists_pins_of_left
    (e : (cornerLeftMap Z).app (op ⦋0⦌) y = (cornerLeftMap Z).app (op ⦋0⦌) y')
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    (hs : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) P 0 1)
    (ht : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) L 0 2) :
    ∃ (L' : levelPoint (pinned (diagramCells Z)) 2)
      (k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌),
      mapPoint (pinnedι (diagramCells Z)) L' = cornerTop y' ∧
      (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k' = cornerBox y' ∧
      (∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L' =
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L) ∧
      (∀ i, (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k' =
        (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k) ∧
      edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = edgeOf (pinned (diagramCells Z)) P 0 1 ∧
      edgeTarget (pinned (diagramCells Z) _⦋1⦌) k' = edgeOf (pinned (diagramCells Z)) L' 0 2 ∧
      edgeOf (pinned (diagramCells Z)) L' 0 1 = edgeOf (pinned (diagramCells Z)) L 0 1 := by
  have hpt : ∀ v, mapPoint (pinnedι (diagramCells Z))
      (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L) =
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) (cornerTop y') := fun v => by
    rw [← levelMap_mapPoint, hL]
    have hv : ∀ z : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌,
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) (cornerTop z) = cellValue z _ _
          (cornerLeft_le_pairCorner (topVertex_mem_cornerLeft v)) := fun z => map_fst_cellValue z _
    rw [hv, hv]
    exact cellValue_eq_of_left e (topVertex_mem_cornerLeft v)
  obtain ⟨L', hL', hv'⟩ := exists_pinned_point (cornerTop y') _ hpt
  have hcol : ∀ i, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k) =
        (Bridge.vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) (cornerBox y') := by
    intro i
    refine (pinnedι_fstMap _ k).trans ?_
    rw [hk]
    have hv : ∀ z : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌,
        (Bridge.vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) (cornerBox z) =
          cellValue z _ _ (cornerLeft_le_pairCorner (column_mem_cornerLeft i)) :=
      fun z => map_fst_cellValue z _
    refine ((hv y).trans ?_).trans (hv y').symm
    exact cellValue_eq_of_left e (column_mem_cornerLeft i)
  obtain ⟨k', hk', hc'⟩ := exists_pinned_grid (cornerBox y') _ hcol
  have hvert : ∀ (j v : Fin 2),
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
          k') =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
          k) :=
    fun j v => (vertexApp_sndMap _ v k').trans ((congrArg _ (hc' v)).trans
      (vertexApp_sndMap _ v k).symm)
  refine ⟨L', k', hL', hk', hv', hc', ?_, ?_, ?_⟩
  · refine (pinned_point_ext ?_ fun v => hvert 0 v).trans hs
    refine (pinnedι_sndMap _ k').trans (Eq.trans ?_ (pinnedι_sndMap _ k).symm)
    rw [hk, hk']
    refine (map_snd_cellValue y' _ (h' := cornerLeft_le_pairCorner bottom_mem_cornerLeft)).trans
      (Eq.trans ?_ (map_snd_cellValue y _
        (h' := cornerLeft_le_pairCorner bottom_mem_cornerLeft)).symm)
    exact (cellValue_eq_of_left e bottom_mem_cornerLeft).symm
  · refine pinned_point_ext ?_ fun v => ?_
    · refine (pinnedι_sndMap _ k').trans ?_
      rw [hk', IsPinned.mapPoint_edgeOf, hL']
      exact edgeTarget_cornerBox y'
    · refine (hvert 1 v).trans ((congrArg (Bridge.levelMap _) ht).trans ?_)
      exact (levelMap_edgeOf_vertex L 0 2 (by decide) v).trans
        ((hv' _).symm.trans (levelMap_edgeOf_vertex L' 0 2 (by decide) v).symm)
  · refine pinned_point_ext ?_ fun v => (levelMap_edgeOf_vertex L' 0 1 (by decide) v).trans
      ((hv' _).trans (levelMap_edgeOf_vertex L 0 1 (by decide) v).symm)
    rw [IsPinned.mapPoint_edgeOf, IsPinned.mapPoint_edgeOf, hL', hL]
    have h : ∀ z : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌,
        edgeOf (diagramCells Z) (cornerTop z) 0 1 = cellValue z _ _
          (cornerLeft_le_pairCorner firstEdge_mem_cornerLeft) := fun z =>
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => Bridge.levelMap θ (cornerTop z))
        (by decide : _ = SimplexCategory.δ (2 : Fin 3))).trans (map_fst_cellValue z _)
    rw [h, h]
    exact (cellValue_eq_of_left e firstEdge_mem_cornerLeft).symm

/-- **The comparison of right edges.**  From a universal cap at given pins there is exactly one
cell of right edges with the identity on the left ones which carries its square to a given cell
onto the long side of a triangle with the same left edge. -/
theorem IsUnitCorner.existsUnique_rightCell (hy : IsUnitCorner y hZ)
    (hF : Canon.IsInjectivelyFibrant Z)
    (hadj : IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z) (cornerTop y) 0 1))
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
  obtain ⟨adj, hη⟩ := hy.exists_adjunction hF hadj hL hk hw (f := f) (g := g) one one' φ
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
theorem IsUnitCorner.isIso_rightCell (hy : IsUnitCorner y hZ) (hy' : IsUnitCorner y' hZ)
    (hF : Canon.IsInjectivelyFibrant Z)
    (hadj : IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z) (cornerTop y) 0 1))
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
  have hadj' : IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z) (cornerTop y') 0 1) := by
    rwa [← hL', ← IsPinned.mapPoint_edgeOf, h01, IsPinned.mapPoint_edgeOf, hL]
  obtain ⟨θ', hθ', -⟩ := hy'.existsUnique_rightCell hF hadj' hL' hk' hw' φ h01.symm w
  refine ⟨θ', ?_, ?_⟩
  · refine (hy.existsUnique_rightCell hF hadj hL hk hw φ rfl w).unique ?_ ?_
    · conv_rhs => rw [← hθ', ← hθ]
      rw [Category.assoc, paste_comp, eqToHom_trans]
    · rw [eqToHom_refl, paste_id, Category.comp_id]
  · refine (hy'.existsUnique_rightCell hF hadj' hL' hk' hw' φ rfl w').unique
      ?_ ?_
    · conv_rhs => rw [← hθ, ← hθ']
      rw [Category.assoc, paste_comp, eqToHom_trans]
    · rw [eqToHom_refl, paste_id, Category.comp_id]

end Pins

end CobordismLow.DimensionTwo.DualPart
