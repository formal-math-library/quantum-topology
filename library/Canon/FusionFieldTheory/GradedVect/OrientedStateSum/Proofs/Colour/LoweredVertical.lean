/-
Vertical edges of the undercategory with squares as boxes.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LineUnit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.VerticalRealised
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LineHorizontal

/-!
# Vertical edges with squares as boxes

An edge of the undercategory with degenerate horizontal side, placed on the point of the strict
line, has as undercategory part over the point of the grid the edge itself, pushed constantly
along the grid. When its vertical side is a square between the unit and an object, with constant
paths, this is the line of the corresponding arrow of arrows.

## Main results

* `FusionFieldTheory.CosliceTwo.pointUnder_linePointAt`: **the undercategory part.**
* `FusionFieldTheory.CosliceTwo.pointUnder_linePointAt_eq_homLines`: **edges over squares.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (total decalage decalageMap diagramMap lineIndex pairIndex pairHom
  horEdge verEdge toLevels decalageCell shiftLevels rowLevels pointIndex shiftTail shiftHead)
open FusionFieldTheory.Colour (linePointAt)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The point of the strict line goes to the top line along the operator of the point. -/
theorem mapPoint_pointToTop (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (r : ℕ) {n : ℕ} (a : levelPoint (lineCells T (r : SegalGamma) 1) n) :
    mapPoint (pointToTop T r) (lowerPoint a) =
      (((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).map linePointHom.op).app (op ⦋0⦌) a := by
  change ((constSpaceMap (((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).map linePointHom.op) ≫
    constMap ((lineCells T (r : SegalGamma) 0).obj (op ⦋n⦌))).app (op ⦋0⦌)).app (op ⦋0⦌) a = _
  exact congrArg (fun f ↦ f.app (op ⦋0⦌)
      ((((T.obj (op ⦋n⦌)).obj (r : SegalGamma)).map linePointHom.op).app (op ⦋0⦌) a))
    (constMap_app_zero ((lineCells T (r : SegalGamma) 0).obj (op ⦋n⦌)))

variable (Z : Canon.GammaSpace.{0} 3) (r : ℕ) {K : SSet.{0}}

/-- A point of the strict line with parameters, moved to the top line, as a point of the levels. -/
theorem lineEdge_mapPoint_pointToTop (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    {y : K ⟶ ((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op pointGridIndex)} (t : K _⦋0⦌) :
    lineEdge T (r : SegalGamma) 0
        (mapPoint (pointToTop T r) (lowerPoint (linePointAt (T := T) (r := r) (n := 1) y t))) =
      (((T.obj (op ⦋1⦌)).obj (r : SegalGamma)).map linePointHom.op).app (op ⦋0⦌)
        (y.app (op ⦋0⦌) t) :=
  mapPoint_pointToTop T r (linePointAt (T := T) (r := r) (n := 1) y t)

-- The undercategory levels unfold to total spaces through several functor categories.
set_option maxHeartbeats 800000 in
/-- A point of the strict line with parameters, read at the grid of the top line. -/
theorem pointUnder_eq_underEdge
    (y : K ⟶ (((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op pointGridIndex))
    (t : K _⦋0⦌) :
    pointUnder r (linePointAt (T := levels Z) (r := r) (n := 1) (by with_reducible exact y) t) =
      ((diagramMap (decalageMap ((gridPower Z).map linePointHom.op))).app
        (lineIndex r ⦋1⦌)).app (op ⦋0⦌) (underEdge Z r pointGridIndex (y.app (op ⦋0⦌) t)) := by
  have h1 := lineEdge_mapPoint_pointToTop r (levels Z) (y := by with_reducible exact y) t
  have h2 := underPart_eq_underEdge Z r (mapPoint (pointToTop (levels Z) r)
    (lowerPoint (linePointAt (T := levels Z) (r := r) (n := 1) (by with_reducible exact y) t)))
  refine Eq.trans (?_ : _ = (underPart Z r ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) _) (h2.trans ?_)
  · unfold pointUnder underPart
    rfl
  refine Eq.trans ?_ (underEdge_map Z r linePointHom (y.app (op ⦋0⦌) t))
  with_reducible exact congrArg (underEdge Z r (topPlace ⦋0⦌)) h1

/-- Pushing to the point and on to the grid of the top line is pushing constantly along it. -/
theorem diagramMap_pointGridMap_linePointHom :
    (diagramMap (decalageMap (pointGridMap Z))).app (lineIndex r ⦋1⦌) ≫
        (diagramMap (decalageMap ((gridPower Z).map linePointHom.op))).app (lineIndex r ⦋1⦌) =
      (diagramMap (decalageMap (gridConst Z (topPlace ⦋0⦌)))).app (lineIndex r ⦋1⦌) := by
  let U := Codiagonal.underFunctor
  have hl : linePointHom ≫ toZero pointGridIndex = toZero (topPlace ⦋0⦌) := hom_zeroIndex_ext _ _
  have hg : pointGridMap Z ≫ (gridPower Z).map linePointHom.op =
      gridConst Z (topPlace ⦋0⦌) := by
    rw [gridConst, Category.assoc, ← Functor.map_comp, ← op_comp, hl]
  rw [← hg]
  exact (congrArg (fun f : U.obj _ ⟶ _ ↦
    (f.app (r : SegalGamma)).app (op (Codiagonal.lineFunctor.obj ⦋1⦌)))
      (U.map_comp (pointGridMap Z) ((gridPower Z).map linePointHom.op))).symm

/-- The undercategory part of a cell on the point of the strict line, at the point of the grid. -/
theorem underEdge_linePoint (e : K ⟶ (total (decalage (firstTwo.obj Z)) r).obj (op ⦋1⦌))
    (t : K _⦋0⦌) :
    underEdge Z r pointGridIndex ((by with_reducible exact e ≫ linePoint Z r ⦋1⦌ :
        K ⟶ (((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op pointGridIndex)).app
          (op ⦋0⦌) t) =
      (e ≫ (diagramMap (decalageMap (pointGridMap Z))).app (lineIndex r ⦋1⦌)).app (op ⦋0⦌) t := by
  delta underEdge
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) (e.app (op ⦋0⦌) t)) (linePoint_underAt Z r ⦋1⦌)

/-- **The undercategory part at the point of the grid.** -/
theorem pointUnder_linePointAt (e : K ⟶ (total (decalage (firstTwo.obj Z)) r).obj (op ⦋1⦌))
    (t : K _⦋0⦌) :
    pointUnder r (linePointAt (T := levels Z) (r := r) (n := 1)
        (by with_reducible exact e ≫ linePoint Z r ⦋1⦌) t) =
      (e ≫ (diagramMap (decalageMap (gridConst Z (topPlace ⦋0⦌)))).app
        (lineIndex r ⦋1⦌)).app (op ⦋0⦌) t := by
  have h₁ := pointUnder_eq_underEdge Z r (by with_reducible exact e ≫ linePoint Z r ⦋1⦌) t
  have h₂ := congrArg (((diagramMap (decalageMap ((gridPower Z).map linePointHom.op))).app
    (lineIndex r ⦋1⦌)).app (op ⦋0⦌)) (underEdge_linePoint Z r e t)
  have h₃ := congrArg (fun f ↦ (e ≫ f).app (op ⦋0⦌) t) (diagramMap_pointGridMap_linePointHom Z r)
  exact h₁.trans (h₂.trans h₃)

/-- An edge with degenerate horizontal side over a cell pushed to a cell of the vertical line. -/
theorem edge_diagramMap_eq_vertical {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ C')
    (r : ℕ) {K : SSet.{0}} {e : K ⟶ (total C r).obj (op ⦋1⦌)}
    {v : K ⟶ (C.obj (r : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    {x : K ⟶ (C'.obj (r : SegalGamma)).obj (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌))}
    (hh : e ≫ horEdge C r = (v ≫ (C.obj (r : SegalGamma)).map
      (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) ≫
        (toLevels C r).app _)
    (hv : e ≫ verEdge C r = v ≫ (toLevels C r).app _)
    (hx : v ≫ (α.app (r : SegalGamma)).app _ = verticalSide r x) :
    e ≫ (diagramMap α).app (lineIndex r ⦋1⦌) =
      Codiagonal.edgeOfSides r _ _ (verticalStart_meet r x) := by
  refine Codiagonal.eq_edgeOfSides r _ _ _ ?_ ?_
  · refine (Codiagonal.comp_diagramMap_restrict r α _ _ _ hh).trans (congrArg (· ≫ _) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) ((α.app (r : SegalGamma)).naturality _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hx)
  · exact (Codiagonal.comp_diagramMap_restrict r α _ _ _ hv).trans (congrArg (· ≫ _) hx)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The index of an edge of squares over the index of a shifted edge of the vertical line. -/
def shiftedHom : linePlace ⦋1⦌ ⦋1⦌ ⦋0⦌ ⟶
    (appendZeroFunctor 2 1).obj (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) :=
  triple (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌)

/-- The square of a shifted edge. -/
abbrev shiftedSquare
    (x : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌) :
    levelPoint (entryCells Z m ⦋1⦌) 1 :=
  (Z.map (placeMap m shiftedHom)).app (op ⦋0⦌) x

/-- The object of a cell whose index has no steps. -/
abbrev objectOf (p : Fin 2 → SimplexCategory)
    (z : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op p)) _⦋0⦌) : (levelSpace Z m).Obj :=
  (Z.map (placeMap m (show zeroIndex 3 ⟶ (appendZeroFunctor 2 1).obj p from
    fun _ ↦ SimplexCategory.const _ _ 0))).app (op ⦋0⦌) z

theorem gridConst_eq_constCell (q : Fin 2 → SimplexCategory) {p : Fin 2 → SimplexCategory}
    (hp : ∀ {l : Fin 3 → SimplexCategory} (f g : l ⟶ (appendZeroFunctor 2 1).obj p), f = g)
    (z : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op p)) _⦋0⦌) :
    (((gridConst Z q).app (m : SegalGamma)).app (op p)).app (op ⦋0⦌) z =
      constCell Z m p q (objectOf Z m p z) := by
  refine congrArg ((((gridConst Z q).app (m : SegalGamma)).app (op p)).app (op ⦋0⦌)) ?_
  let g : zeroIndex 3 ⟶ (appendZeroFunctor 2 1).obj p := fun _ ↦ SimplexCategory.const _ _ 0
  change z = (Z.map (placeMap m g) ≫ Z.map (placeMap m (toZero _))).app (op ⦋0⦌) z
  rw [← Z.map_comp, show placeMap m g ≫ placeMap m (toZero ((appendZeroFunctor 2 1).obj p)) = 𝟙 _
    from Prod.ext (Category.comp_id _) (congrArg Quiver.Hom.op (hp _ _)), Z.map_id]
  rfl

/-- The sources of squares of shifted edges at the unit. -/
theorem endsLeg_shiftedSquare
    (x : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌)
    (y : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌)
    (p : (((firstTwo.obj Z).obj ((0 : ℕ) : SegalGamma)).obj (op pointIndex)) _⦋0⦌)
    (ht : (((firstTwo.obj Z).obj (m : SegalGamma)).map (shiftTail.app _).op).app (op ⦋0⦌) x =
      (((firstTwo.obj Z).obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app _).op).app (op ⦋0⦌) y)
    (hh : (((firstTwo.obj Z).obj (m : SegalGamma)).map (shiftHead.app _).op).app (op ⦋0⦌) x =
      ((Codiagonal.unitColumn (firstTwo.obj Z)).app
        (CobordismLow.Local.Index.mk m (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌) p) :
    mapPoint (endsLeg Z m) (shiftedSquare Z m x) =
      ((degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (unitObjectAt Z m (objectOf Z 0 pointIndex p)),
        degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (objectOf Z m _ y)) : _ × _) := by
  have hr : ∀ {l : Fin 3 → SimplexCategory}
      (f g : l ⟶ (appendZeroFunctor 2 1).obj (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌))), f = g :=
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  have hq : ∀ {l : Fin 3 → SimplexCategory}
      (f g : l ⟶ (appendZeroFunctor 2 1).obj pointIndex), f = g :=
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  have hpath : ∀ {l : Fin 3 → SimplexCategory} {d : Fin 2 → SimplexCategory}
      (g : d ⟶ shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) (v : l ⟶ linePlace ⦋1⦌ ⦋1⦌ ⦋0⦌)
      (f : l ⟶ (appendZeroFunctor 2 1).obj d), v ≫ shiftedHom = f ≫ (appendZeroFunctor 2 1).map g →
      (Z.map (placeMap m v)).app (op ⦋0⦌) (shiftedSquare Z m x) =
        (Z.map (placeMap m f)).app (op ⦋0⦌)
          ((((firstTwo.obj Z).obj (m : SegalGamma)).map g.op).app (op ⦋0⦌) x) := fun g v f e ↦ by
    change (Z.map (placeMap m shiftedHom) ≫ Z.map (placeMap m v)).app (op ⦋0⦌) x =
      (Z.map (placeMap m ((appendZeroFunctor 2 1).map g)) ≫ Z.map (placeMap m f)).app (op ⦋0⦌) x
    rw [← Z.map_comp, ← Z.map_comp]
    refine congrArg (fun t ↦ (Z.map t).app (op ⦋0⦌) x) (Prod.ext rfl ?_)
    exact congrArg Quiver.Hom.op e
  refine Prod.ext ?_ ?_
  · refine (hpath (shiftHead.app _) (squareEndPlace 0 ⦋1⦌ ⦋0⦌)
      (triple (𝟙 ⦋0⦌) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌)) (triple_ext ?_ ?_ ?_)).trans ?_
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k; rfl))
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rw [hh]
      let uh := Bridge.toCanonGamma.map (SegalGamma.unitHom (m : SegalGamma))
      let f : linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌ ⟶ (appendZeroFunctor 2 1).obj
        (Codiagonal.colLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) := triple (𝟙 ⦋0⦌) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌)
      let c : Codiagonal.colLevels.obj (pairIndex ⦋0⦌ ⦋1⦌) ⟶ pointIndex := fun i ↦
        SimplexCategory.const _ (pointIndex i) (Fin.last _)
      let g₀ : zeroIndex 3 ⟶ (appendZeroFunctor 2 1).obj pointIndex :=
        fun _ ↦ SimplexCategory.const _ _ 0
      let uhAt : ∀ l, placeIndex 0 l ⟶ placeIndex m l := fun _ ↦ (uh, 𝟙 _)
      change ((Z.map (uhAt ((appendZeroFunctor 2 1).obj pointIndex)) ≫
          Z.map (placeMap m ((appendZeroFunctor 2 1).map c))) ≫ Z.map (placeMap m f)).app (op ⦋0⦌) p =
        (Z.map (placeMap 0 g₀) ≫ Z.map (uhAt (zeroIndex 3)) ≫
          Z.map (placeMap m (toZero (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌)))).app (op ⦋0⦌) p
      rw [← Z.map_comp, ← Z.map_comp, ← Z.map_comp, ← Z.map_comp]
      refine congrArg (fun t ↦ (Z.map t).app (op ⦋0⦌) p) (Prod.ext ?_ ?_)
      · simp [uhAt, placeMap]
      · exact congrArg Quiver.Hom.op (hq _ _)
  · refine (hpath (shiftTail.app _) (squareEndPlace 1 ⦋1⦌ ⦋0⦌)
      (triple (𝟙 ⦋0⦌) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌)) (triple_ext ?_ ?_ ?_)).trans ?_
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k; rfl))
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · rw [ht]
      let g₀ : zeroIndex 3 ⟶ (appendZeroFunctor 2 1).obj (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) :=
        fun _ ↦ SimplexCategory.const _ _ 0
      let f : linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌ ⟶ (appendZeroFunctor 2 1).obj (pairIndex ⦋0⦌ ⦋1⦌) :=
        triple (𝟙 ⦋0⦌) (𝟙 ⦋1⦌) (𝟙 ⦋0⦌)
      change (Z.map (placeMap m ((appendZeroFunctor 2 1).map (Codiagonal.rowCollapse.app
          (pairIndex ⦋0⦌ ⦋1⦌)))) ≫ Z.map (placeMap m f)).app (op ⦋0⦌) y =
        (Z.map (placeMap m g₀) ≫ Z.map (placeMap m (toZero (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌)))).app (op ⦋0⦌) y
      rw [← Z.map_comp, ← Z.map_comp]
      exact congrArg (fun t ↦ (Z.map t).app (op ⦋0⦌) y)
        (Prod.ext rfl (congrArg Quiver.Hom.op (hr _ _)))

/-- A shifted edge constant along the grid is its square among the shifted cells. -/
theorem gridConst_shifted
    (x : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌) :
    (((gridConst Z (topPlace ⦋0⦌)).app (m : SegalGamma)).app _).app (op ⦋0⦌) x =
      ((((gridPower Z).obj (op (topPlace ⦋0⦌))).obj (m : SegalGamma)).map
        (shiftLevels.map (verSlice.app ⦋1⦌)).op).app (op ⦋0⦌)
          (mapPoint (squareCells Z m) (shiftedSquare Z m x)) := by
  refine eq_of_const_eq (gridCell_ext Z m (K := Δ[0]) fun k u w ↦ ?_)
  refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) x) (gridConst_gridCellValue Z m u w)).trans (Eq.symm ?_)
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (mapPoint (squareCells Z m) (shiftedSquare Z m x)))
    (map_gridCellValue Z m (shiftLevels.map (verSlice.app ⦋1⦌)) u w)).trans ?_
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (shiftedSquare Z m x))
    (gridPull_gridCellValue Z m (shiftPair ⦋1⦌ ⦋0⦌) _ w)).trans ?_
  let v := (shiftPair ⦋1⦌ ⦋0⦌).hom k
    (u ≫ (appendZeroFunctor 2 1).map (shiftLevels.map (verSlice.app ⦋1⦌))) w
  change (Z.map (placeMap m shiftedHom) ≫ Z.map (placeMap m v)).app (op ⦋0⦌) x = _
  rw [← Z.map_comp]
  refine congrArg (fun t ↦ (Z.map t).app (op ⦋0⦌) x) (Prod.ext (Category.comp_id _)
    (congrArg Quiver.Hom.op ?_))
  exact triple_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by
    change ((shiftLevels.map (verSlice.app ⦋1⦌)) 0).toOrderHom ((u 0).toOrderHom j) = _
    generalize (u 0).toOrderHom j = a
    fin_cases a <;> rfl))) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
      (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A square with degenerate ends lies over the row at the object. -/
theorem squareCells_tail {e : (levelSpace Z 0).Obj} {y : (levelSpace Z m).Obj}
    {s : levelPoint (entryCells Z m ⦋1⦌) 1}
    (hs : mapPoint (endsLeg Z m) s =
      ((degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (unitObjectAt Z m e),
        degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) y) : _ × _)) :
    let C := (gridPower Z).obj (op (topPlace ⦋0⦌))
    (SSet.const (mapPoint (squareCells Z m) s) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (shiftTail.app lineArrowIndex).op =
      (SSet.const (constCell Z m (rowLevels.obj lineArrowIndex) (topPlace ⦋0⦌) y) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app lineArrowIndex).op := by
  intro C
  refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) s) (shiftPair_tail Z m ⦋1⦌ ⦋0⦌)).trans ?_
  refine (congrArg ((gridPull Z m (endPair ⦋1⦌ ⦋0⦌)).app (op ⦋0⦌)) (congrArg Prod.snd hs)).trans ?_
  exact (gridPull_degenerate Z m (endPair ⦋1⦌ ⦋0⦌) y).trans (map_constCell Z m _ y).symm

/-- A square with degenerate ends has the unit as first column. -/
theorem squareCells_head {e : (levelSpace Z 0).Obj} {y : (levelSpace Z m).Obj}
    {s : levelPoint (entryCells Z m ⦋1⦌) 1}
    (hs : mapPoint (endsLeg Z m) s =
      ((degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (unitObjectAt Z m e),
        degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) y) : _ × _)) :
    let C := (gridPower Z).obj (op (topPlace ⦋0⦌))
    (SSet.const (mapPoint (squareCells Z m) s) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (shiftHead.app lineArrowIndex).op =
      (SSet.const (constCell Z 0 pointIndex (topPlace ⦋0⦌) e) :
          Δ[0] ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)) ≫
        (Codiagonal.unitColumn C).app (CobordismLow.Local.Index.mk m lineArrowIndex) := by
  intro C
  refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) s) (shiftPair_head Z m ⦋1⦌ ⦋0⦌)).trans ?_
  refine (congrArg ((gridPull Z m (colPair ⦋1⦌ ⦋0⦌)).app (op ⦋0⦌)) (congrArg Prod.fst hs)).trans ?_
  refine (gridPull_degenerate Z m (colPair ⦋1⦌ ⦋0⦌) _).trans (Eq.symm ?_)
  exact (congrArg _ (label_constCell Z 0 (SegalGamma.unitHom (m : SegalGamma)) e)).trans
    (map_constCell Z m _ _)

variable {Z m}

/-- **An edge with degenerate start over a square with constant paths** is, at the point of the
grid, the line of the square as an arrow of arrows. -/
theorem pointUnder_linePointAt_eq_homLines
    {e : (Δ[0] : SSet.{0}) ⟶ (total (decalage (firstTwo.obj Z)) m).obj (op ⦋1⦌)}
    {x : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌}
    {y : (((firstTwo.obj Z).obj (m : SegalGamma)).obj (op (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)))) _⦋0⦌}
    {p : (((firstTwo.obj Z).obj ((0 : ℕ) : SegalGamma)).obj (op pointIndex)) _⦋0⦌}
    (ht : (SSet.const x : Δ[0] ⟶ _) ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map (shiftTail.app _).op =
      SSet.const y ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app _).op)
    (hh : (SSet.const x : Δ[0] ⟶ _) ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map (shiftHead.app _).op =
      SSet.const p ≫ (Codiagonal.unitColumn (firstTwo.obj Z)).app
        (CobordismLow.Local.Index.mk m (pairIndex ⦋0⦌ ⦋1⦌)))
    {v : (Δ[0] : SSet.{0}) ⟶ ((decalage (firstTwo.obj Z)).obj (m : SegalGamma)).obj
      (op (pairIndex ⦋0⦌ ⦋1⦌))}
    (hv : v = decalageCell (SSet.const x) (SSet.const y) (SSet.const p) ht hh)
    (hhor : e ≫ horEdge (decalage (firstTwo.obj Z)) m =
      (v ≫ ((decalage (firstTwo.obj Z)).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op) ≫
          (toLevels (decalage (firstTwo.obj Z)) m).app _)
    (hver : e ≫ verEdge (decalage (firstTwo.obj Z)) m =
      v ≫ (toLevels (decalage (firstTwo.obj Z)) m).app _) :
    ∃ hs, pointUnder m (linePointAt (T := levels Z) (r := m) (n := 1)
        (by with_reducible exact e ≫ linePoint Z m ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      mapPoint (linesToUnder Z m) (mapPoint (homLines Z m (objectOf Z 0 pointIndex p) (objectOf Z m _ y))
        (exactSquare Z m (objectOf Z 0 pointIndex p) (objectOf Z m _ y) (shiftedSquare Z m x) hs)) := by
  have hs := endsLeg_shiftedSquare Z m x y p
    (eq_of_const_eq ((SSet.const_comp _ _).symm.trans (ht.trans (SSet.const_comp _ _))))
    (eq_of_const_eq ((SSet.const_comp _ _).symm.trans (hh.trans (SSet.const_comp _ _))))
  refine ⟨hs, ?_⟩
  rw [linesToUnder_exactSquare Z m _ _ _ hs (squareCells_tail Z m hs) (squareCells_head Z m hs),
    pointUnder_linePointAt]
  refine congrArg SSet.yonedaEquiv
    (edge_diagramMap_eq_vertical (decalageMap (gridConst Z (topPlace ⦋0⦌))) m hhor hver ?_)
  let γ := gridConst Z (topPlace ⦋0⦌)
  have hp : ∀ {l : Fin 3 → SimplexCategory}
      (f g : l ⟶ (appendZeroFunctor 2 1).obj pointIndex), f = g :=
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  have hr : ∀ {l : Fin 3 → SimplexCategory}
      (f g : l ⟶ (appendZeroFunctor 2 1).obj (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌))), f = g :=
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _
  rw [hv, verticalSide]
  let G := (gridPower Z).obj (op (topPlace ⦋0⦌))
  have hx₁ : (SSet.const x : Δ[0] ⟶ _) ≫ (γ.app (m : SegalGamma)).app _ =
      SSet.const (mapPoint (squareCells Z m) (shiftedSquare Z m x)) ≫
        (G.obj (m : SegalGamma)).map (shiftLevels.map (verSlice.app ⦋1⦌)).op :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const (gridConst_shifted Z m x)).trans
      (SSet.const_comp _ _).symm)
  have hy₁ : (SSet.const y : Δ[0] ⟶ _) ≫ (γ.app (m : SegalGamma)).app _ =
      SSet.const (constCell Z m (rowLevels.obj lineArrowIndex) (topPlace ⦋0⦌) (objectOf Z m _ y)) ≫
        (G.obj (m : SegalGamma)).map (rowLevels.map (verSlice.app ⦋1⦌)).op :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const
      ((gridConst_eq_constCell Z m _ hr y).trans (map_constCell Z m _ _).symm)).trans
        (SSet.const_comp _ _).symm)
  have hp₁ : (SSet.const p : Δ[0] ⟶ _) ≫ (γ.app ((0 : ℕ) : SegalGamma)).app _ =
      SSet.const (constCell Z 0 pointIndex (topPlace ⦋0⦌) (objectOf Z 0 pointIndex p)) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (gridConst_eq_constCell Z 0 _ hp p))
  have ht₁ := Codiagonal.shiftTail_map (squareCells_tail Z m hs) (verSlice.app ⦋1⦌)
  have hh₁ := Codiagonal.shiftHead_map (squareCells_head Z m hs) (verSlice.app ⦋1⦌)
  refine (Codiagonal.decalageCell_decalageMap _ _ _ _ _ γ (ht' := ?_) (hh' := ?_)).trans
    ((Codiagonal.decalageCell_congr _ _ _ _ _ hx₁ hy₁ hp₁).trans
      (Codiagonal.decalageCell_map _ _ _ _ _ _ (ht' := ht₁) (hh' := hh₁)).symm)
  · exact (congrArg (· ≫ _) hx₁).trans (ht₁.trans (congrArg (· ≫ _) hy₁).symm)
  · exact (congrArg (· ≫ _) hx₁).trans (hh₁.trans (congrArg (· ≫ _) hp₁).symm)

end FusionFieldTheory.CosliceTwo

end
