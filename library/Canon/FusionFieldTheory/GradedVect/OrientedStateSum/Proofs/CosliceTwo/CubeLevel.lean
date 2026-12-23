import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeEdge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.PinnedLevels

/-!
# Cells of the levels from slabs

The edge over the vertical grid of a slab over a square, with constant paths in both pins, is a
cell of the levels of length one.  At the two vertices of the grid it is the section of the first
row at the edges at the two ends of the slab.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.pinnedUnder`: the section of the pinned base.
* `FusionFieldTheory.CosliceTwo.cubeLevel`: **the cell of the levels.**
* `FusionFieldTheory.CosliceTwo.cubeLevel_vertex`: its restrictions to the vertices of the grid.
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (CubeCells colCollapse pairIndex pairHom total pointOfCell)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ) {n n' : SimplexCategory}
  {q q' : Fin 2 → SimplexCategory}

/-- The undercategories over a grid at a length. -/
abbrev underLength (n : SimplexCategory) (q : Fin 2 → SimplexCategory) : SSet.{0} :=
  (total (Codiagonal.decalage ((gridPower Z).obj (op q))) m).obj (op n)

/-- The levels with the base pinned at a length and a grid. -/
abbrev pinnedLength (n : SimplexCategory) (q : Fin 2 → SimplexCategory) : SSet.{0} :=
  (((basePinned Z).obj (m : SegalGamma)).obj (op n)).obj (op q)

/-- A diagram over grids at one label and length, along the grids. -/
theorem asCells_byLength_map_grid
    (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    (r : SegalGamma × SimplexCategoryᵒᵖ) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    ((byLength ⋙ asCells).obj G).map (X := (r, q)) (Y := (r, q')) (𝟙 r, u) =
      ((G.map u).app r.1).app (op (Codiagonal.lineFunctor.obj r.2.unop)) := by
  simp [byLength, asCells]

/-- **The section of the pinned base**, by constant paths. -/
def pinnedUnder (n : SimplexCategory) (q : Fin 2 → SimplexCategory) [IsIso (colCollapse.app q)] :
    underLength Z m n q ⟶ pinnedLength Z m n q :=
  have := isIso_strictBase_app Z ((m : SegalGamma), op n) q
  isoSection ((byLength ⋙ asCells).map (gridProj Z)) ((byLength ⋙ asCells).map (strictBase Z))
    (((m : SegalGamma), op n), op q)

/-- The pinned levels at one label and length, along the grids. -/
theorem basePinned_map_grid (r : SegalGamma × SimplexCategoryᵒᵖ)
    {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') :
    (((basePinned Z).obj r.1).obj r.2).map u =
      (hoPullbackFunctor ((byLength ⋙ asCells).map (gridProj Z))
        ((byLength ⋙ asCells).map (strictBase Z))).map (X := (r, q)) (Y := (r, q')) (𝟙 r, u) :=
  rfl

/-- The pinned levels at one label and grid, along the lengths. -/
theorem basePinned_map_length (r : SegalGamma) {n n' : SimplexCategoryᵒᵖ}
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) (f : n ⟶ n') :
    (((basePinned Z).obj r).map f).app q =
      (hoPullbackFunctor ((byLength ⋙ asCells).map (gridProj Z))
        ((byLength ⋙ asCells).map (strictBase Z))).map (X := ((r, n), q)) (Y := ((r, n'), q))
          ((𝟙 r, f), 𝟙 q) :=
  rfl

/-- The section moves with the maps of grids. -/
theorem pinnedUnder_map_grid [IsIso (colCollapse.app q)] [IsIso (colCollapse.app q')]
    (u : q' ⟶ q) :
    pinnedUnder Z m n q ≫ (((basePinned Z).obj (m : SegalGamma)).obj (op n)).map u.op =
      (Codiagonal.diagramMap (Codiagonal.decalageMap ((gridPower Z).map u.op))).app
        (Codiagonal.lineIndex m n) ≫ pinnedUnder Z m n q' := by
  have := isIso_strictBase_app Z ((m : SegalGamma), op n) q
  have := isIso_strictBase_app Z ((m : SegalGamma), op n) q'
  let r : SegalGamma × SimplexCategoryᵒᵖ := ((m : SegalGamma), op n)
  refine (congrArg (pinnedUnder Z m n q ≫ ·) (basePinned_map_grid Z r u.op)).trans ?_
  refine (isoSection_map (x := (r, op q)) (y := (r, op q')) _ _ (𝟙 r, u.op)).trans ?_
  exact congrArg (· ≫ _) (asCells_byLength_map_grid (gridUnder Z) r u.op)

/-- The section moves with the lengths. -/
theorem pinnedUnder_map_length [IsIso (colCollapse.app q)] (f : n' ⟶ n) :
    pinnedUnder Z m n q ≫ (((basePinned Z).obj (m : SegalGamma)).map f.op).app (op q) =
      (total (Codiagonal.decalage ((gridPower Z).obj (op q))) m).map f.op ≫
        pinnedUnder Z m n' q := by
  have := isIso_strictBase_app Z ((m : SegalGamma), op n) q
  have := isIso_strictBase_app Z ((m : SegalGamma), op n') q
  refine (congrArg (pinnedUnder Z m n q ≫ ·)
    (basePinned_map_length Z (m : SegalGamma) (op q) f.op)).trans ?_
  let v : ((((m : SegalGamma), op n), op q) :
      (SegalGamma × SimplexCategoryᵒᵖ) × (Fin 2 → SimplexCategory)ᵒᵖ) ⟶
        (((m : SegalGamma), op n'), op q) :=
    ((CategoryStruct.id (obj := SegalGamma) (m : SegalGamma), f.op), 𝟙 (op q))
  refine (isoSection_map _ _ v).trans ?_
  exact congrArg (· ≫ _) (asCells_byLength_map_length m (gridUnder Z) f (op q))

variable {Z m} {K : SSet.{0}} (c : CubeCells (firstTwo.obj Z) m K)

/-- The points of the décalage at the two ends of a slab. -/
def endPoint (i : Fin 2) :
    K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) m).obj (op ⦋0⦌) :=
  ![c.startCell, c.endCell] i ≫ pointOfCell (Codiagonal.decalage (firstTwo.obj Z)) m

/-- The ends of a slab over the grid without steps, with the base pinned. -/
def cubeVertices (i : Fin 2) : K ⟶ pinnedLength Z m ⦋0⦌ (zeroIndex 2) :=
  have := isIso_colCollapse_zeroIndex
  endPoint c i ≫ (Codiagonal.diagramMap (Codiagonal.decalageMap (gridPowerZeroIso Z).hom)).app
    (Codiagonal.lineIndex m ⦋0⦌) ≫ pinnedUnder Z m ⦋0⦌ (zeroIndex 2)

/-- The edge over the grid at its ends. -/
theorem gridEdge_endPoint (i : Fin 2) :
    gridEdge c ≫ (total (Codiagonal.decalage ((gridPower Z).obj (op vertGrid))) m).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      endPoint c i ≫ (Codiagonal.diagramMap (Codiagonal.decalageMap (gridConst Z vertGrid))).app
        (Codiagonal.lineIndex m ⦋0⦌) := by
  fin_cases i
  · exact gridEdge_start c
  · exact gridEdge_end c

/-- The vertices of the cell are degenerate. -/
theorem cubeLevel_spec (i : Fin 2) :
    have := isIso_colCollapse_vertical ⦋1⦌
    (gridEdge c ≫ pinnedUnder Z m ⦋1⦌ vertGrid) ≫
        (((basePinned Z).obj (m : SegalGamma)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op vertGrid) =
      cubeVertices c i ≫
        (((basePinned Z).obj (m : SegalGamma)).obj (op ⦋0⦌)).map (toZero vertGrid).op := by
  intro
  have := isIso_colCollapse_zeroIndex
  let iso := (gridPowerZeroIso Z).hom
  let G := fun {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ C') ↦
    (Codiagonal.diagramMap (Codiagonal.decalageMap α)).app (Codiagonal.lineIndex m ⦋0⦌)
  refine (Category.assoc _ _ _).trans ((congrArg (gridEdge c ≫ ·)
    (pinnedUnder_map_length Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (gridEdge_endPoint c i)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (endPoint c i ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (G iso ≫ ·)
      (pinnedUnder_map_grid Z m (toZero vertGrid)))))).symm
  refine (Category.assoc _ _ _).trans (congrArg (endPoint c i ≫ ·) ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  exact congrArg (fun t : Codiagonal.obj _ ⟶ Codiagonal.obj _ ↦ (t.app (m : SegalGamma)).app
      (op (Codiagonal.lineFunctor.obj ⦋0⦌)))
    (Codiagonal.underFunctor.map_comp iso ((gridPower Z).map (toZero vertGrid).op))

/-- **The cell of the levels of a slab**, with constant paths in both pins. -/
def cubeLevel :
    K ⟶ (((restrictObjects 2).obj ((basePinned Z).obj (m : SegalGamma))).obj (op ⦋1⦌)).obj
      (op vertGrid) :=
  have := isIso_colCollapse_vertical ⦋1⦌
  objectLift ((basePinned Z).obj (m : SegalGamma)) (a := op ⦋1⦌) (q := op vertGrid)
    (gridEdge c ≫ pinnedUnder Z m ⦋1⦌ vertGrid) (cubeVertices c) (cubeLevel_spec c)

/-- The vertices of the cell at a vertex of the grid are those of the slab. -/
theorem cubeLevel_vertex_spec (j : Fin 2) :
    have := isIso_colCollapse_vertical ⦋1⦌
    (gridEdge c ≫ pinnedUnder Z m ⦋1⦌ vertGrid) ≫
        (((basePinned Z).obj (m : SegalGamma)).obj (op ⦋1⦌)).map (gridVertex j).op =
      (c.endEdge j ≫ (Codiagonal.diagramMap (Codiagonal.decalageMap
        (gridPowerZeroIso Z).hom)).app (Codiagonal.lineIndex m ⦋1⦌)) ≫
          ((pinBase Z).app (m : SegalGamma)).app (op ⦋1⦌) := by
  intro
  have := isIso_colCollapse_zeroIndex
  have := isIso_strictBase_app Z ((m : SegalGamma), op ⦋1⦌) (zeroIndex 2)
  refine (Category.assoc _ _ _).trans ((congrArg (gridEdge c ≫ ·)
    (pinnedUnder_map_grid Z m (gridVertex j))).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact congrArg₂ (· ≫ ·) (gridEdge_vertex c j) (pinBase_eq_isoSection Z _ (op ⦋1⦌)).symm

/-- The section of the first row is that of the base followed by that of the objects. -/
theorem zeroPinned_app_app (r : SegalGamma) (n : SimplexCategoryᵒᵖ) :
    ((zeroPinned Z).app r).app n =
      ((pinBase Z).app r).app n ≫ (pinObjects.app ((basePinned Z).obj r)).app n :=
  rfl

/-- **The cell at a vertex of the grid** is the section of the first row at that end. -/
theorem cubeLevel_vertex (j : Fin 2) :
    cubeLevel c ≫
        (((restrictObjects 2).obj ((basePinned Z).obj (m : SegalGamma))).obj (op ⦋1⦌)).map
          (gridVertex j).op =
      (c.endEdge j ≫ (Codiagonal.diagramMap (Codiagonal.decalageMap
        (gridPowerZeroIso Z).hom)).app (Codiagonal.lineIndex m ⦋1⦌)) ≫
          ((zeroPinned Z).app (m : SegalGamma)).app (op ⦋1⦌) := by
  have := isIso_colCollapse_vertical ⦋1⦌
  have e := cubeLevel_vertex_spec c j
  delta cubeLevel
  rw [zeroPinned_app_app]
  refine (objectLift_map ((basePinned Z).obj (m : SegalGamma)) (cubeLevel_spec c)
    (gridVertex j).op).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (comp_pinObjects_eq_objectLift _ _ (cubeVertices c) fun v ↦
    (congrArg (· ≫ _) e).symm.trans
      (objectLift_vertices_map _ (cubeLevel_spec c) (gridVertex j).op v)).symm
  exact hoPullback.lift_congr _ e rfl

end FusionFieldTheory.CosliceTwo
