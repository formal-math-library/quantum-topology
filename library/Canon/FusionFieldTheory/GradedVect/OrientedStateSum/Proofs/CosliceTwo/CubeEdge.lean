import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridCellExt

/-!
# Edges over a vertical grid from slabs

A slab over a square, closed by a triangle of squares, is an edge of the undercategory of the
power by the grid with one vertical step: the slab, read along the grid, is its horizontal box and
the triangle, read along the collapse of a square onto a triangle, its vertical box. At the two
vertices of the grid it restricts to the edges at the two ends of the slab.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.gridEdge`: **the edge over the grid.**
* `FusionFieldTheory.CosliceTwo.gridEdge_vertex`: its restrictions to the vertices of the grid.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)
open FusionFieldTheory.Codiagonal (CubeCells pairIndex pairHom shiftLevels rowLevels colLevels
  shiftTail shiftHead unitColumn decalageCell pointIndex edgeOfSides total)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {K : SSet.{0}}
  {p p' : Fin 2 → SimplexCategory} {l : Fin 3 → SimplexCategory}

/-- Values after an operator. -/
theorem comp_map_placeMap (x : K ⟶ ((firstTwo.obj Z).obj (m : SegalGamma)).obj (op p))
    (g : p' ⟶ p) (v : l ⟶ (appendZeroFunctor 2 1).obj p') :
    (x ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map g.op) ≫ Z.map (placeMap m v) =
      x ≫ Z.map (placeMap m (v ≫ (appendZeroFunctor 2 1).map g)) :=
  (Category.assoc _ _ _).trans (congrArg (x ≫ ·) ((Z.map_comp _ _).symm.trans
    (congrArg Z.map (Prod.ext (Category.comp_id _) rfl))))

/-- The values of the unit in the first columns are one. -/
theorem unitColumn_placeMap {q q' : Fin 2 → SimplexCategory}
    (x : K ⟶ ((firstTwo.obj Z).obj (0 : ℕ)).obj (op pointIndex))
    (v : l ⟶ (appendZeroFunctor 2 1).obj (colLevels.obj q))
    (v' : l ⟶ (appendZeroFunctor 2 1).obj (colLevels.obj q')) :
    (x ≫ (unitColumn (firstTwo.obj Z)).app (Index.mk m q)) ≫ Z.map (placeMap m v) =
      (x ≫ (unitColumn (firstTwo.obj Z)).app (Index.mk m q')) ≫ Z.map (placeMap m v') := by
  have h : ∀ (k : Fin 2 → SimplexCategory)
      (w : l ⟶ (appendZeroFunctor 2 1).obj (colLevels.obj k)),
      (x ≫ (unitColumn (firstTwo.obj Z)).app (Index.mk m k)) ≫ Z.map (placeMap m w) =
        (x ≫ (unitColumn (firstTwo.obj Z)).app (Index.mk m (zeroIndex 2))) ≫
          Z.map (placeMap m (w ≫ (appendZeroFunctor 2 1).map (colLevels.map (toZero k)))) :=
    fun k w ↦ ((congrArg (· ≫ _) ((congrArg (x ≫ ·)
      (Codiagonal.unitColumn_map (colLevels.map (toZero k))).symm).trans
        (Category.assoc _ _ _).symm)).trans (comp_map_placeMap _ _ w))
  refine (h q v).trans (Eq.trans ?_ (h q' v').symm)
  refine congrArg (fun t ↦ _ ≫ Z.map (placeMap m t)) (funext fun i ↦ ?_)
  fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The values of a pulled back cell after an operator. -/
theorem gridPull_map_value {q : Fin 2 → SimplexCategory} {k : Fin 3 → SimplexCategory}
    (x : K ⟶ Z.obj (placeIndex m k)) (ψ : PairedPlace p q k) (g : p' ⟶ p)
    (u : l ⟶ (appendZeroFunctor 2 1).obj p') (w : l ⟶ gridIndex.obj q) :
    ((x ≫ gridPull Z m ψ) ≫ (((gridPower Z).obj (op q)).obj (m : SegalGamma)).map g.op) ≫
        gridCellValue Z m u w =
      x ≫ Z.map (placeMap m (ψ.hom l (u ≫ (appendZeroFunctor 2 1).map g) w)) := by
  rw [Category.assoc, map_gridCellValue, Category.assoc, gridPull_gridCellValue]

/-- The values of a constant cell after an operator. -/
theorem gridConst_map_value {q : Fin 2 → SimplexCategory}
    (x : K ⟶ ((firstTwo.obj Z).obj (m : SegalGamma)).obj (op p)) (g : p' ⟶ p)
    (u : l ⟶ (appendZeroFunctor 2 1).obj p') (w : l ⟶ gridIndex.obj q) :
    ((x ≫ ((gridConst Z q).app (m : SegalGamma)).app (op p)) ≫
        (((gridPower Z).obj (op q)).obj (m : SegalGamma)).map g.op) ≫ gridCellValue Z m u w =
      x ≫ Z.map (placeMap m (u ≫ (appendZeroFunctor 2 1).map g)) := by
  rw [Category.assoc, map_gridCellValue, Category.assoc, gridConst_gridCellValue]

/-- The grid with one vertical step. -/
abbrev vertGrid : Fin 2 → SimplexCategory :=
  pairIndex ⦋0⦌ ⦋1⦌

/-- A place of a slab over a cell and the vertical grid. -/
def sidePlane (p : Fin 2 → SimplexCategory) (f : p 0 ⟶ shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌) 0) :
    PairedPlace p vertGrid
      ((appendZeroFunctor 2 1).obj (shiftLevels.obj (pairIndex ⦋1⦌ ⦋1⦌))) where
  hom _ u w := triple (u 0 ≫ f) (w 1) (u 2)
  comp_hom v u _ := triple_ext (Category.assoc (v 0) (u 0) f).symm rfl rfl

/-- The place of a triangle of squares over a square of the cell and the vertical grid. -/
def collapsePlane : PairedPlace (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) vertGrid
    ((appendZeroFunctor 2 1).obj (shiftLevels.obj (pairIndex ⦋0⦌ ⦋2⦌))) where
  hom _ u w := triple (u 0) (collapsePoint (w 1) (u 1)) (u 2)
  comp_hom _ _ _ := triple_ext rfl rfl rfl

variable (c : CubeCells (firstTwo.obj Z) m K)

/-- The horizontal box over the grid. -/
abbrev gridHorBox :
    K ⟶ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).obj
      (op (shiftLevels.obj (pairIndex ⦋1⦌ ⦋0⦌))) :=
  c.cube ≫ gridPull Z m (sidePlane _ (𝟙 _))

/-- The row under the horizontal box over the grid. -/
abbrev gridHorRow :
    K ⟶ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).obj
      (op (rowLevels.obj (pairIndex ⦋1⦌ ⦋0⦌))) :=
  c.cube ≫ gridPull Z m (sidePlane _ (SimplexCategory.δ (0 : Fin 3)))

/-- The vertical box over the grid. -/
abbrev gridVerBox :
    K ⟶ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).obj
      (op (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌))) :=
  c.triangle ≫ gridPull Z m collapsePlane

/-- The column under the vertical box over the grid. -/
abbrev gridVerRow :
    K ⟶ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).obj
      (op (rowLevels.obj (pairIndex ⦋0⦌ ⦋1⦌))) :=
  c.column ≫ ((gridConst Z vertGrid).app (m : SegalGamma)).app _

/-- The point over the grid. -/
abbrev gridPoint : K ⟶ (((gridPower Z).obj (op vertGrid)).obj (0 : ℕ)).obj (op pointIndex) :=
  c.point ≫ ((gridConst Z vertGrid).app ((0 : ℕ) : SegalGamma)).app _

/-- The unit over the grid. -/
theorem gridPoint_value (q : Fin 2 → SimplexCategory)
    (u : l ⟶ (appendZeroFunctor 2 1).obj (colLevels.obj q)) (w : l ⟶ gridIndex.obj vertGrid) :
    (gridPoint c ≫ (unitColumn ((gridPower Z).obj (op vertGrid))).app (Index.mk m q)) ≫
        gridCellValue Z m u w =
      (c.point ≫ (unitColumn (firstTwo.obj Z)).app (Index.mk m q)) ≫ Z.map (placeMap m u) := by
  refine (congrArg (· ≫ _) (Codiagonal.comp_unitColumn_natural (gridConst Z vertGrid)
    c.point)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (gridConst_gridCellValue Z m u w))

/-- The horizontal box starts at the unit. -/
theorem gridHor_head :
    gridHorBox c ≫ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).map
        (shiftHead.app _).op =
      gridPoint c ≫
        (unitColumn ((gridPower Z).obj (op vertGrid))).app (Index.mk m (pairIndex ⦋1⦌ ⦋0⦌)) := by
  refine gridCell_ext Z m fun l u w ↦ ?_
  refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ (gridPoint_value c _ u w).symm)
  let v : l ⟶ (appendZeroFunctor 2 1).obj (colLevels.obj (pairIndex ⦋1⦌ ⦋1⦌)) :=
    triple (u 0) (w 1) (u 2)
  refine Eq.trans (Eq.trans ?_ (comp_map_placeMap c.cube _ v).symm) ((congrArg
    (· ≫ Z.map (placeMap m v)) c.cube_head).trans (unitColumn_placeMap c.point v u))
  exact congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t))
    (triple_ext (Category.comp_id _) (Category.comp_id _).symm
      (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The horizontal box lies on its row. -/
theorem gridHor_tail :
    gridHorBox c ≫ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).map
        (shiftTail.app _).op =
      gridHorRow c ≫ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).map
        (Codiagonal.rowCollapse.app _).op := by
  refine gridCell_ext Z m fun l u w ↦ ?_
  refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ (gridPull_map_value _ _ _ u w).symm)
  exact congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t))
    (triple_ext (Category.comp_id _) rfl rfl)

/-- The vertical box starts at the unit. -/
theorem gridVer_head :
    gridVerBox c ≫ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).map
        (shiftHead.app _).op =
      gridPoint c ≫
        (unitColumn ((gridPower Z).obj (op vertGrid))).app (Index.mk m (pairIndex ⦋0⦌ ⦋1⦌)) := by
  refine gridCell_ext Z m fun l u w ↦ ?_
  refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ (gridPoint_value c _ u w).symm)
  let v : l ⟶ (appendZeroFunctor 2 1).obj (colLevels.obj (pairIndex ⦋0⦌ ⦋2⦌)) :=
    triple (u 0) (collapsePoint (w 1) (u 1)) (u 2)
  refine Eq.trans (Eq.trans ?_ (comp_map_placeMap c.triangle _ v).symm) ((congrArg
    (· ≫ Z.map (placeMap m v)) c.triangle_head).trans (unitColumn_placeMap c.point v u))
  exact congrArg (fun t ↦ c.triangle ≫ Z.map (placeMap m t)) (triple_ext rfl rfl rfl)

/-- The vertical box lies on the last column. -/
theorem gridVer_tail :
    gridVerBox c ≫ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).map
        (shiftTail.app _).op =
      gridVerRow c ≫ (((gridPower Z).obj (op vertGrid)).obj (m : SegalGamma)).map
        (Codiagonal.rowCollapse.app _).op := by
  refine gridCell_ext Z m fun l u w ↦ ?_
  refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ (gridConst_map_value _ _ u w).symm)
  let v : l ⟶ (appendZeroFunctor 2 1).obj (pairIndex ⦋0⦌ ⦋2⦌) :=
    triple (u 0) (collapsePoint (w 1) (u 1)) (u 2)
  refine Eq.trans (Eq.trans ?_ (comp_map_placeMap c.triangle _ v).symm) ((congrArg
    (· ≫ Z.map (placeMap m v)) c.triangle_tail).trans ((comp_map_placeMap c.column _ v).trans ?_))
  · exact congrArg (fun t ↦ c.triangle ≫ Z.map (placeMap m t)) (triple_ext rfl rfl rfl)
  · refine congrArg (fun t ↦ c.column ≫ Z.map (placeMap m t)) (funext fun i ↦ ?_)
    fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The horizontal box over the grid, in the décalage. -/
def gridHor : K ⟶ ((Codiagonal.decalage ((gridPower Z).obj (op vertGrid))).obj (m : SegalGamma)).obj
    (op (pairIndex ⦋1⦌ ⦋0⦌)) :=
  decalageCell _ _ _ (gridHor_tail c) (gridHor_head c)

/-- The vertical box over the grid, in the décalage. -/
def gridVer : K ⟶ ((Codiagonal.decalage ((gridPower Z).obj (op vertGrid))).obj (m : SegalGamma)).obj
    (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
  decalageCell _ _ _ (gridVer_tail c) (gridVer_head c)

/-- The two boxes over the grid meet. -/
theorem grid_meet :
    gridHor c ≫ ((Codiagonal.decalage ((gridPower Z).obj (op vertGrid))).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      gridVer c ≫ ((Codiagonal.decalage ((gridPower Z).obj (op vertGrid))).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op := by
  refine (Codiagonal.decalageCell_map _ _ _ _ _ _
    (ht' := Codiagonal.shiftTail_map (gridHor_tail c) _)
    (hh' := Codiagonal.shiftHead_map (gridHor_head c) _)).trans
    ((Codiagonal.decalageCell_congr _ _ _ _ _ ?_ ?_ rfl).trans
      (Codiagonal.decalageCell_map _ _ _ _ _ _
        (ht' := Codiagonal.shiftTail_map (gridVer_tail c) _)
        (hh' := Codiagonal.shiftHead_map (gridVer_head c) _)).symm)
  · refine gridCell_ext Z m fun l u w ↦ ?_
    refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ (gridPull_map_value _ _ _ u w).symm)
    let v : l ⟶ (appendZeroFunctor 2 1).obj (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) :=
      triple (u 0) (w 1) (u 2)
    refine Eq.trans (Eq.trans ?_ (comp_map_placeMap c.cube _ v).symm) ((congrArg
      (· ≫ Z.map (placeMap m v)) c.triangle_face.symm).trans
        ((comp_map_placeMap c.triangle _ v).trans ?_))
    · exact congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t))
        (triple_ext (Category.comp_id _) (Category.comp_id _).symm
          (SimplexCategory.isTerminalZero.hom_ext _ _))
    · refine congrArg (fun t ↦ c.triangle ≫ Z.map (placeMap m t)) (triple_ext rfl ?_ rfl)
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
      exact (by decide : ∀ (i : Fin 2) (h : max (2 * (0 : Fin 2).val) i.val < 3),
        (2 : Fin 3).succAbove i = ⟨_, h⟩) _ _
  · refine gridCell_ext Z m fun l u w ↦ ?_
    refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ (gridConst_map_value _ _ u w).symm)
    let v : l ⟶ (appendZeroFunctor 2 1).obj (pairIndex ⦋0⦌ ⦋1⦌) := triple (u 0) (w 1) (u 2)
    refine Eq.trans (Eq.trans ?_ (comp_map_placeMap c.cube _ v).symm) ((congrArg
      (· ≫ Z.map (placeMap m v)) c.cube_column).trans ((comp_map_placeMap c.column _ v).trans ?_))
    · exact congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t)) (triple_ext rfl
        (Category.comp_id _).symm (SimplexCategory.isTerminalZero.hom_ext _ _))
    · refine congrArg (fun t ↦ c.column ≫ Z.map (placeMap m t)) (funext fun i ↦ ?_)
      fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- **The edge over the grid.** -/
def gridEdge : K ⟶ (total (Codiagonal.decalage ((gridPower Z).obj (op vertGrid))) m).obj (op ⦋1⦌) :=
  edgeOfSides m _ _ (grid_meet c)

/-- A vertex of the vertical grid. -/
def gridVertex (j : Fin 2) : zeroIndex 2 ⟶ vertGrid :=
  Fin.cases (motive := fun i ↦ zeroIndex 2 i ⟶ vertGrid i) (𝟙 ⦋0⦌)
    (Fin.cases (motive := fun i ↦ zeroIndex 2 i.succ ⟶ vertGrid i.succ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) fun i ↦ i.elim0)

/-- The constant cells at the grid without steps. -/
theorem gridConst_zero : gridConst Z (zeroIndex 2) = (gridPowerZeroIso Z).hom := by
  rw [gridConst, hom_zeroIndex_ext (toZero (zeroIndex 2)) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The constant cells restricted to a grid without steps. -/
theorem gridConst_gridVertex (j : Fin 2) :
    gridConst Z vertGrid ≫ (gridPower Z).map (gridVertex j).op = (gridPowerZeroIso Z).hom := by
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((gridPower Z).map_comp _ _).symm)).trans ?_
  rw [← op_comp, hom_zeroIndex_ext (gridVertex j ≫ toZero vertGrid) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The values of a cell at the grid without steps. -/
theorem gridPowerZero_map_value (x : K ⟶ ((firstTwo.obj Z).obj (m : SegalGamma)).obj (op p'))
    (g : p ⟶ p') (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj (zeroIndex 2)) :
    ((x ≫ ((firstTwo.obj Z).obj (m : SegalGamma)).map g.op) ≫
        ((gridPowerZeroIso Z).hom.app (m : SegalGamma)).app (op p)) ≫ gridCellValue Z m u w =
      x ≫ Z.map (placeMap m (u ≫ (appendZeroFunctor 2 1).map g)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((congrArg (fun t : firstTwo.obj Z ⟶ _ ↦ (t.app (m : SegalGamma)).app (op p) ≫ _)
      gridConst_zero.symm).trans (gridConst_gridCellValue Z m u w))).trans
        (comp_map_placeMap x g u))

/-- The values of a pulled back cell after a map of grids. -/
theorem gridPull_gridPower_value {q q' : Fin 2 → SimplexCategory} {k : Fin 3 → SimplexCategory}
    (x : K ⟶ Z.obj (placeIndex m k)) (ψ : PairedPlace p q k) (g : q' ⟶ q)
    (u : l ⟶ (appendZeroFunctor 2 1).obj p) (w : l ⟶ gridIndex.obj q') :
    ((x ≫ gridPull Z m ψ) ≫ (((gridPower Z).map g.op).app (m : SegalGamma)).app (op p)) ≫
        gridCellValue Z m u w =
      x ≫ Z.map (placeMap m (ψ.hom l u (w ≫ gridIndex.map g))) := by
  rw [Category.assoc, gridPower_map_gridCellValue, Category.assoc, gridPull_gridCellValue]

/-- The horizontal box over the grid at a vertex. -/
theorem gridHor_vertex (j : Fin 2) :
    gridHor c ≫ ((Codiagonal.decalageMap ((gridPower Z).map (gridVertex j).op)).app
        (m : SegalGamma)).app _ =
      c.endHor j ≫ ((Codiagonal.decalageMap (gridPowerZeroIso Z).hom).app
        (m : SegalGamma)).app _ := by
  let α := (gridPower Z).map (gridVertex j).op
  let β := (gridPowerZeroIso Z).hom
  have h₁ := Codiagonal.decalageCell_decalageMap (gridHorBox c) (gridHorRow c) (gridPoint c)
    (gridHor_tail c) (gridHor_head c) α
    (ht' := Codiagonal.shiftTail_natural α (gridHor_tail c))
    (hh' := Codiagonal.shiftHead_natural α (gridHor_head c))
  have h₂ := Codiagonal.decalageCell_decalageMap (q := pairIndex ⦋1⦌ ⦋0⦌) _ (c.endRow j) c.point
    (c.endRow_spec j) (Codiagonal.shiftHead_map c.cube_head _) β
    (ht' := Codiagonal.shiftTail_natural β (c.endRow_spec j))
    (hh' := Codiagonal.shiftHead_natural β (Codiagonal.shiftHead_map c.cube_head _))
  refine h₁.trans ((Codiagonal.decalageCell_congr _ _ _ _ _ ?_ ?_ ?_).trans h₂.symm)
  · refine gridCell_ext Z m fun l u w ↦ (gridPull_gridPower_value _ _ _ u w).trans
      (Eq.trans ?_ (gridPowerZero_map_value _ _ u w).symm)
    refine congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t))
      (triple_ext ?_ ?_ (SimplexCategory.isTerminalZero.hom_ext _ _))
    · exact congrArg (u 0 ≫ ·) (shiftUp.map_id _).symm
    · exact congrArg (· ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
        (SimplexCategory.isTerminalZero.hom_ext (w 1) (u 1))
  · refine gridCell_ext Z m fun l u w ↦ (gridPull_gridPower_value _ _ _ u w).trans
      (Eq.trans ?_ (gridPowerZero_map_value _ _ u w).symm)
    refine congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t))
      (triple_ext rfl ?_ (SimplexCategory.isTerminalZero.hom_ext _ _))
    exact congrArg (· ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
      (SimplexCategory.isTerminalZero.hom_ext (w 1) (u 1))
  · exact (Category.assoc _ _ _).trans (congrArg (c.point ≫ ·)
      (congrArg (fun t : firstTwo.obj Z ⟶ _ ↦ (t.app ((0 : ℕ) : SegalGamma)).app (op pointIndex))
        (gridConst_gridVertex j)))

/-- The vertical box over the grid at a vertex. -/
theorem gridVer_vertex (j : Fin 2) :
    gridVer c ≫ ((Codiagonal.decalageMap ((gridPower Z).map (gridVertex j).op)).app
        (m : SegalGamma)).app _ =
      c.endVer j ≫ ((Codiagonal.decalageMap (gridPowerZeroIso Z).hom).app
        (m : SegalGamma)).app _ := by
  let α := (gridPower Z).map (gridVertex j).op
  let β := (gridPowerZeroIso Z).hom
  have h₁ := Codiagonal.decalageCell_decalageMap (gridVerBox c) (gridVerRow c) (gridPoint c)
    (gridVer_tail c) (gridVer_head c) α
    (ht' := Codiagonal.shiftTail_natural α (gridVer_tail c))
    (hh' := Codiagonal.shiftHead_natural α (gridVer_head c))
  have h₂ := Codiagonal.decalageCell_decalageMap (q := pairIndex ⦋0⦌ ⦋1⦌) _ c.column c.point
    (c.endColumn_spec j) (Codiagonal.shiftHead_map c.triangle_head _) β
    (ht' := Codiagonal.shiftTail_natural β (c.endColumn_spec j))
    (hh' := Codiagonal.shiftHead_natural β (Codiagonal.shiftHead_map c.triangle_head _))
  refine h₁.trans ((Codiagonal.decalageCell_congr _ _ _ _ _ ?_ ?_ ?_).trans h₂.symm)
  · refine gridCell_ext Z m fun l u w ↦ (gridPull_gridPower_value _ _ _ u w).trans
      (Eq.trans ?_ (gridPowerZero_map_value _ _ u w).symm)
    refine congrArg (fun t ↦ c.triangle ≫ Z.map (placeMap m t))
      (triple_ext ?_ ?_ (SimplexCategory.isTerminalZero.hom_ext _ _))
    · exact ((congrArg (u 0 ≫ ·) (shiftUp.map_id _)).trans (Category.comp_id (u 0))).symm
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
      exact (by decide : ∀ (j i : Fin 2) (h : max (2 * i.val) j.val < 3),
        (⟨_, h⟩ : Fin 3) = (![1, 0] j : Fin 3).succAbove i) j ((u 1) k) _
  · exact (Category.assoc _ _ _).trans (congrArg (c.column ≫ ·)
      (congrArg (fun t : firstTwo.obj Z ⟶ _ ↦ (t.app (m : SegalGamma)).app _)
        (gridConst_gridVertex j)))
  · exact (Category.assoc _ _ _).trans (congrArg (c.point ≫ ·)
      (congrArg (fun t : firstTwo.obj Z ⟶ _ ↦ (t.app ((0 : ℕ) : SegalGamma)).app (op pointIndex))
        (gridConst_gridVertex j)))

/-- **The edge over the grid at a vertex is the edge at that end of the slab.** -/
theorem gridEdge_vertex (j : Fin 2) :
    gridEdge c ≫ (Codiagonal.diagramMap (Codiagonal.decalageMap
        ((gridPower Z).map (gridVertex j).op))).app (Codiagonal.lineIndex m ⦋1⦌) =
      c.endEdge j ≫ (Codiagonal.diagramMap (Codiagonal.decalageMap
        (gridPowerZeroIso Z).hom)).app (Codiagonal.lineIndex m ⦋1⦌) :=
  Codiagonal.edgeOfSides_diagramMap_congr _ _ (grid_meet c) (c.end_meet j) (gridHor_vertex c j)
    (gridVer_vertex c j)

/-- The start of the horizontal box over the grid is constant along it. -/
theorem gridHor_start :
    gridHor c ≫ ((Codiagonal.decalage ((gridPower Z).obj (op vertGrid))).obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op =
      c.startCell ≫ ((Codiagonal.decalageMap (gridConst Z vertGrid)).app (m : SegalGamma)).app
        (op (pairIndex ⦋0⦌ ⦋0⦌)) := by
  let γ := gridConst Z vertGrid
  have h₁ := Codiagonal.decalageCell_map (gridHorBox c) (gridHorRow c) (gridPoint c)
    (gridHor_tail c) (gridHor_head c) (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌))
    (ht' := Codiagonal.shiftTail_map (gridHor_tail c) _)
    (hh' := Codiagonal.shiftHead_map (gridHor_head c) _)
  refine h₁.trans (Eq.trans ?_ (Codiagonal.decalageCell_decalageMap (q := pairIndex ⦋0⦌ ⦋0⦌)
    c.start _ c.point c.start_spec c.start_head γ
    (ht' := Codiagonal.shiftTail_natural γ c.start_spec)
    (hh' := Codiagonal.shiftHead_natural γ c.start_head)).symm)
  refine Codiagonal.decalageCell_point_congr ?_ rfl
  refine gridCell_ext Z m fun l u w ↦ ?_
  refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (c.start ≫ ·) (gridConst_gridCellValue Z m u w))).symm)
  let v : l ⟶ (appendZeroFunctor 2 1).obj (shiftLevels.obj (pairIndex ⦋0⦌ ⦋1⦌)) :=
    triple (u 0) (w 1) (u 2)
  refine Eq.trans (Eq.trans ?_ (comp_map_placeMap c.cube _ v).symm) ((congrArg
    (· ≫ Z.map (placeMap m v)) c.cube_start).trans ((comp_map_placeMap c.start _ v).trans ?_))
  · exact congrArg (fun t ↦ c.cube ≫ Z.map (placeMap m t)) (triple_ext (Category.comp_id _)
      (Category.comp_id _).symm (SimplexCategory.isTerminalZero.hom_ext _ _))
  · refine congrArg (fun t ↦ c.start ≫ Z.map (placeMap m t)) (triple_ext ?_
      (SimplexCategory.isTerminalZero.hom_ext _ _) (SimplexCategory.isTerminalZero.hom_ext _ _))
    exact (congrArg (u 0 ≫ ·) (shiftUp.map_id _)).trans (Category.comp_id (u 0))

/-- The end of the vertical box over the grid is constant along it. -/
theorem gridVer_end :
    gridVer c ≫ ((Codiagonal.decalage ((gridPower Z).obj (op vertGrid))).obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op =
      c.endCell ≫ ((Codiagonal.decalageMap (gridConst Z vertGrid)).app (m : SegalGamma)).app
        (op (pairIndex ⦋0⦌ ⦋0⦌)) := by
  let γ := gridConst Z vertGrid
  have hd := Codiagonal.shiftHead_map c.triangle_head
    (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2))
  have h₁ := Codiagonal.decalageCell_map (gridVerBox c) (gridVerRow c) (gridPoint c)
    (gridVer_tail c) (gridVer_head c) (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (ht' := Codiagonal.shiftTail_map (gridVer_tail c) _)
    (hh' := Codiagonal.shiftHead_map (gridVer_head c) _)
  refine h₁.trans (Eq.trans ?_ (Codiagonal.decalageCell_decalageMap (q := pairIndex ⦋0⦌ ⦋0⦌)
    _ c.column c.point c.end_spec hd γ (ht' := Codiagonal.shiftTail_natural γ c.end_spec)
    (hh' := Codiagonal.shiftHead_natural γ hd)).symm)
  refine Codiagonal.decalageCell_point_congr ?_ rfl
  refine gridCell_ext Z m fun l u w ↦ ?_
  refine (gridPull_map_value _ _ _ u w).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (gridConst_gridCellValue Z m u w)).trans
      (comp_map_placeMap c.triangle _ u))).symm)
  refine congrArg (fun t ↦ c.triangle ≫ Z.map (placeMap m t))
    (triple_ext rfl ?_ (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
  exact (by decide : ∀ (i : Fin 2) (h : max (2 * (1 : Fin 2).val) i.val < 3),
    (⟨_, h⟩ : Fin 3) = 2) ((w 1) k) _

/-- **The edge over the grid starts at the start of the slab.** -/
theorem gridEdge_start :
    gridEdge c ≫ (total (Codiagonal.decalage ((gridPower Z).obj (op vertGrid))) m).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      (c.startCell ≫ Codiagonal.pointOfCell (Codiagonal.decalage (firstTwo.obj Z)) m) ≫
        (Codiagonal.diagramMap (Codiagonal.decalageMap (gridConst Z vertGrid))).app
          (Codiagonal.lineIndex m ⦋0⦌) :=
  (Codiagonal.edgeOfSides_start m _ _ (grid_meet c)).trans
    ((congrArg (· ≫ _) (gridHor_start c)).trans (Codiagonal.pointOfCell_diagramMap _ _).symm)

/-- **The edge over the grid ends at the end of the slab.** -/
theorem gridEdge_end :
    gridEdge c ≫ (total (Codiagonal.decalage ((gridPower Z).obj (op vertGrid))) m).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      (c.endCell ≫ Codiagonal.pointOfCell (Codiagonal.decalage (firstTwo.obj Z)) m) ≫
        (Codiagonal.diagramMap (Codiagonal.decalageMap (gridConst Z vertGrid))).app
          (Codiagonal.lineIndex m ⦋0⦌) :=
  (Codiagonal.edgeOfSides_end m _ _ (grid_meet c)).trans
    ((congrArg (· ≫ _) (gridVer_end c)).trans (Codiagonal.pointOfCell_diagramMap _ _).symm)

end FusionFieldTheory.CosliceTwo
