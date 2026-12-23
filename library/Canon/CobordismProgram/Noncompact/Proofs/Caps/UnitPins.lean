import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins
import Canon.CobordismProgram.Noncompact.Proofs.Caps.LeftAdjointEdge

/-!
# Universal caps are units at all pins, for every target

In a target without duals the corner with a universal cap itself says that its left short edge
has a right adjoint, so no adjointability is needed to read it as a unit at any pins.

## Main results

* `CobordismProgram.Noncompact.exists_adjunction_of_isUnitSquare`,
  `exists_adjunction_of_isUnitCorner`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Noncompact

section Paths

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hY in
/-- **A unit square is a unit at every pins** when the columns are strict and the rows at edges and
triangles are complete: its left short edge already has a right adjoint. -/
theorem exists_adjunction_of_isUnitSquare {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 2}
    (hU : IsUnitSquare hrows hcols U z) (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {L : levelPoint (pinned Y) 2} {P : levelPoint (pinned Y) 1}
    {k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌} (hL : mapPoint (pinnedι Y) L = z)
    (hk : imageAt (pinnedι Y) k = U)
    {w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1)
      (edgeOf (pinned Y) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (α : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 1) f.edge) [IsIso α]
    (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 1 2) g.edge) [IsIso β]
    (φ : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) P 0 1) (idArr a).edge)
    [IsIso φ] : ∃ adj : Bicategory.Adjunction f g, capMap w α g β = φ ≫ adj.unit := by
  have hadj := isLeftAdjointEdge_of_isUnitSquare hU hc₁
  obtain ⟨L₀, P₀, k₀, w₀, a₀, b₀, f₀, g₀, α₀, β₀, φ₀, adj₀, hL₀, hk₀, hw₀, hα₀, hβ₀, hφ₀, hη⟩ :=
    hU
  let hr' := isSegalSpace_pathCells_row hrows
  let hc' := isSegalSpace_pathCells_column hcols
  let h' := isMarked_pinned hr' hc'
  let F := fun i => pinnedMarkMap (pathCellsEv Y i) hr' hc' hrows hcols
  let ws : ∀ i : Fin 2, (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (![P₀, P] i) 0 1) (edgeOf (pinned Y) (![L₀, L] i) 0 2) :=
    Fin.cases w₀ fun i => Fin.cases w finZeroElim i
  obtain ⟨L', P', k', w', hw', hm₀, hm₂, him⟩ :=
    exists_path_square hrows hcols hY (U := U) (z := z) ![L₀, L] ![P₀, P] ![k₀, k] ws
      (Fin.forall_fin_two.2 ⟨hL₀, hL⟩)
      (Fin.forall_fin_two.2 ⟨hk₀, hk⟩) (Fin.forall_fin_two.2 ⟨hw₀, hw⟩)
  obtain ⟨eL₀, eP₀, ek₀⟩ := him 0
  obtain ⟨eL, eP, ek⟩ := him 1
  subst eL₀ eP₀ ek₀ eL eP ek
  have image : ∀ i (x : (isMarked_pinned hrows hcols).isPinned.Cell
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) P') 0 1)
      (edgeOf (pinned Y) (mapPoint (pinnedMap (pathCellsEv Y i)) L') 0 2)),
      HoPoint.arrow x = HoArrow.ofEdge (imageAt (pinnedMap (pathCellsEv Y i)) k') →
      h'.isPinned.mapCell (isMarked_pinned hrows hcols).isPinned (pinnedMap (pathCellsEv Y i))
        (IsPinned.mapPoint_edgeOf _ P' 0 1) (IsPinned.mapPoint_edgeOf _ L' 0 2) w' = x := by
    intro i x hx
    refine HoPoint.arrow_injective ?_
    rw [h'.isPinned.arrow_mapCell, hw', HoArrow.map_ofEdge]
    exact hx.symm
  obtain ⟨ea₀, eb₀⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α₀
  obtain ⟨-, ec₀⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β₀
  obtain ⟨ea, eb⟩ := markAt_eq_of_cell (by decide : (0 : Fin 3) ≤ 1) α
  obtain ⟨-, ec⟩ := markAt_eq_of_cell (by decide : (1 : Fin 3) ≤ 2) β
  let a' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 0⟩
  let b' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 1⟩
  let c' : MarkedBicat h' := ⟨markAt (pinnedMark (pathCells Y)) L' 2⟩
  have obj : ∀ i (v : Fin 3) (d : MarkedBicat (isMarked_pinned hrows hcols)),
      markAt (pinnedMark Y) (mapPoint (F i).space L') v = d.mark →
      d = (F i).obj ⟨markAt (pinnedMark (pathCells Y)) L' v⟩ := by
    rintro i v ⟨d⟩ e
    exact congrArg MarkedBicat.mk (e.symm.trans ((F i).markAt_mapPoint
      (a := ⟨markAt (pinnedMark (pathCells Y)) L' v⟩) rfl))
  obtain rfl := obj 0 0 a₀ ea₀
  obtain rfl := obj 0 1 b₀ eb₀
  obtain rfl := obj 1 0 a ea
  obtain rfl := obj 1 1 b eb
  let f' : MarkedArr h' a' b' := ⟨edgeOf (pinned (pathCells Y)) L' 0 1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).1,
    congrArg (markOf _) (IsPinned.levelMap_edge_vertex L' (by decide)).2⟩
  let α' : h'.isPinned.Cell (edgeOf (pinned (pathCells Y)) L' 0 1) f'.edge := 𝟙 _
  have hF := fun i a b => isWeakEquivalence_pathCellsEv (Y := Y) i a b
  have : IsIso α' := IsIso.id _
  have hi₀ : IsIso ((F 0).toArr α') := (F 0).isIso_toArr α'
  have hi₁ : IsIso ((F 1).toArr α') := (F 1).isIso_toArr α'
  -- a cap at the old pins, hence in paths, hence at the new pins
  have old : IsCap w₀ ((F 0).toArr α') ((F 0).obj c') :=
    (congrArg (IsCap w₀ ((F 0).toArr α')) (obj 0 2 _ ec₀)).mp
      ((isCap_of_unit β₀ φ₀ adj₀ hη).of_iso hα₀ hi₀)
  have mid : IsCap w' α' c' := fun g' => by
    refine (bijective_capMap_iff hrows hcols hr' hc' (hF 0) w' α' g' rfl hm₀ hm₂).2 ?_
    rw [image 0 w₀ hw₀]
    exact old _
  have new : IsCap w α ((F 1).obj a') := (congrArg (IsCap w α) (obj 1 2 _ ec)).mpr <| by
    refine IsCap.of_iso hi₁ (fun g'' => ?_) ‹IsIso α›
    obtain ⟨g', ⟨e⟩⟩ := exists_arr_iso hrows hcols hr' hc' (hF 1) g''
    refine bijective_capMap_of_iso ((F 1).toArr α') ((F 1).toArr α') e ?_
    rw [← image 1 w hw]
    exact (bijective_capMap_iff hrows hcols hr' hc' (hF 1) w' α' g' rfl hm₀ hm₂).1 (mid g')
  obtain ⟨g₁, ⟨adj⟩⟩ := exists_rightAdjoint hrows hcols hc₂ f
    (hadj.congr ((congrArg SSet.π₀.mk ((congrArg (edgeOf Y · 0 1) hL.symm).trans
      (IsPinned.mapPoint_edgeOf (pinnedι Y) _ 0 1).symm)).trans
        (π₀_mapPoint_eq_of_iso hrows hcols hc₁ (asIso α))))
  exact new.exists_adjunction β φ adj


end Paths

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}

/-- **A universal cap is a unit at every pins.** -/
theorem exists_adjunction_of_isUnitCorner (hy : IsUnitCorner y hZ)
    (hF : Canon.IsInjectivelyFibrant Z)
    {L : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
    {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {f : a ⟶ b} {g : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) L 1 2) g.edge) [IsIso i₁₂]
    (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) P 0 1) (idArr a).edge) [IsIso φ] :
    ∃ adj : Bicategory.Adjunction f g,
      w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) (by decide) (by decide) i₀₁ i₁₂ =
        φ ≫ adj.unit :=
  exists_adjunction_of_isUnitSquare (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (fun _ => rlp_map_column hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _))
    hy (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌))
    hL hk hw i₀₁ i₁₂ φ

end CobordismProgram.Noncompact
