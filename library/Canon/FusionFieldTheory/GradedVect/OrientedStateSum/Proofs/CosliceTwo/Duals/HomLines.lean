import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsFibre
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.LiftPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.VerticalLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageBoxes
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridCellExt
import Canon.HigherCat.ArrowSpace

/-!
# The space of arrows out of the unit in the vertical lines of the décalages

A 2-morphism between arrows from the unit to an object `y` is a square with ends at the unit and
`y`, and the 3-morphisms between these are such squares over the grids `(k, 0)`. So the cells of
the space of arrows from the unit to `y` of a three-fold target map to the vertical lines of the
décalages of its powers by these grids, as a homotopy fibre product to a homotopy fibre product.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.constCell`: degenerate cells of the powers by grids.
* `FusionFieldTheory.CosliceTwo.homLines`: **the cells of the space of arrows in the lines.**
* `FusionFieldTheory.CosliceTwo.linesToUnder_exactSquare`: exact squares as edges of two sides.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open Codiagonal (lineAt shiftLevels rowLevels colLevels decalageLeg unitLeg pointIndex shiftTail
  shiftHead rowCollapse)

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The three-fold space of a target at a label. -/
abbrev levelSpace : NUpleSimplicialSpace.{0} 3 :=
  (Bridge.ofGammaSpace Z).obj (m : SegalGamma)

/-- The index of a line of the last two directions after a first entry. -/
abbrev linePlace (a n k : SimplexCategory) : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (a, (cellIndexFunctor 1 2).obj (n, k))

/-- An object, degenerate at a place. -/
abbrev degenerate (l : Fin 3 → SimplexCategory) (z : (levelSpace Z m).Obj) :
    ((levelSpace Z m).obj (op l)) _⦋0⦌ :=
  ((levelSpace Z m).map (toZero l).op).app (op ⦋0⦌) z

/-- An object as a cell of the power by a grid, degenerate. -/
def constCell (p q : Fin 2 → SimplexCategory) (z : (levelSpace Z m).Obj) :
    (gridCells m Z p q) _⦋0⦌ :=
  (((gridConst Z q).app (m : SegalGamma)).app (op p)).app (op ⦋0⦌)
    (degenerate Z m ((appendZeroFunctor 2 1).obj p) z)

variable {p p' q q' : Fin 2 → SimplexCategory} {l : Fin 3 → SimplexCategory}

/-- Degenerate objects go to degenerate objects along maps of places. -/
theorem map_degenerate {l' : Fin 3 → SimplexCategory} (v : l' ⟶ l) (z : (levelSpace Z m).Obj) :
    (Z.map (placeMap m v)).app (op ⦋0⦌) (degenerate Z m l z) = degenerate Z m l' z := by
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) z)
    ((levelSpace Z m).map_comp (toZero l).op v.op)).symm.trans ?_
  rw [← op_comp, hom_zeroIndex_ext (v ≫ toZero l) (toZero l')]

/-- A degenerate object pulled back along any pairing is the degenerate cell. -/
theorem gridPull_degenerate (ψ : PairedPlace p q l) (z : (levelSpace Z m).Obj) :
    (gridPull Z m ψ).app (op ⦋0⦌) (degenerate Z m l z) = constCell Z m p q z := by
  refine eq_of_const_eq (gridCell_ext Z m (K := Δ[0]) fun k u w ↦ ?_)
  refine (SSet.const_comp _ _).trans ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
  refine ((congrArg (fun t ↦ t.app (op ⦋0⦌) (degenerate Z m l z))
    (gridPull_gridCellValue Z m ψ u w)).trans (map_degenerate Z m _ z)).trans (Eq.symm ?_)
  exact (congrArg (fun t ↦ t.app (op ⦋0⦌) (degenerate Z m _ z))
    (gridConst_gridCellValue Z m u w)).trans (map_degenerate Z m u z)

/-- Degenerate cells go to degenerate cells along maps of indices. -/
theorem map_constCell (g : p' ⟶ p) (z : (levelSpace Z m).Obj) :
    ((((gridPower Z).obj (op q)).obj (m : SegalGamma)).map g.op).app (op ⦋0⦌)
        (constCell Z m p q z) = constCell Z m p' q z := by
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (degenerate Z m _ z))
    (((gridConst Z q).app (m : SegalGamma)).naturality g.op)).symm.trans ?_
  exact congrArg (((gridConst Z q).app (m : SegalGamma)).app (op p') |>.app (op ⦋0⦌))
    (map_degenerate Z m ((appendZeroFunctor 2 1).map g) z)

/-- Degenerate cells go to degenerate cells along maps of labels. -/
theorem label_constCell {m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (z : (levelSpace Z m).Obj) :
    ((((gridPower Z).obj (op q)).map f).app (op p)).app (op ⦋0⦌) (constCell Z m p q z) =
      constCell Z m' p q (objMap ((Bridge.ofGammaSpace Z).map f) z) := by
  refine (congrArg (fun t ↦ (t.app (op p)).app (op ⦋0⦌) (degenerate Z m _ z))
    ((gridConst Z q).naturality f)).symm.trans ?_
  exact congrArg (((gridConst Z q).app (m' : SegalGamma)).app (op p) |>.app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (((Bridge.ofGammaSpace Z).map f).naturality
      (toZero ((appendZeroFunctor 2 1).obj p)).op) (op ⦋0⦌)) z)

section Pairings

/-- A square over a grid `(k, 0)` at a shifted index. -/
def shiftPair (n k : SimplexCategory) :
    PairedPlace (shiftedPlace n) (topPlace k) (linePlace ⦋1⦌ n k) where
  hom _ u w := triple (u 0) (u 1) (w 2)
  comp_hom _ _ _ := triple_ext rfl rfl rfl

/-- An end of a square over a grid `(k, 0)`. -/
def endPair (n k : SimplexCategory) :
    PairedPlace ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n) (topPlace k)
      (linePlace ⦋0⦌ n k) where
  hom _ u w := triple (u 0) (u 1) (w 2)
  comp_hom _ _ _ := triple_ext rfl rfl rfl

/-- The column of the unit at the end of a square over a grid `(k, 0)`. -/
def colPair (n k : SimplexCategory) :
    PairedPlace (colLevels.obj ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n)) (topPlace k)
      (linePlace ⦋0⦌ n k) where
  hom _ u w := triple (u 0) (u 1) (w 2)
  comp_hom _ _ _ := triple_ext rfl rfl rfl

end Pairings

/-- The cells at a first entry. -/
abbrev entryCells (a : SimplexCategory) : SimplicialObject (SimplicialObject SSet.{0}) :=
  NUpleSimplicialSpace.cells 1 ((levelSpace Z m).curry.obj (op a))

/-- The operators of the cells of the powers along the vertical line. -/
theorem gridColumns_map_app (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n') (k : SimplexCategoryᵒᵖ) :
    ((gridColumns Z m K).map θ).app k =
      (((gridPower Z).obj (op (topPlace k.unop))).obj (m : SegalGamma)).map
        (K.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ.unop)).op := by
  refine Eq.trans ?_ (Category.id_comp _)
  exact congrArg (· ≫ _) (NatTrans.congr_app
    (((gridPower Z).obj (op (topPlace k.unop))).map_id (m : SegalGamma)) _)

/-- The operators of the cells at a first entry along the line. -/
theorem entryCells_map_app (a : SimplexCategory) {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (k : SimplexCategoryᵒᵖ) :
    ((entryCells Z m a).map θ).app k = Z.map (placeMap m ((consFunctor 2).map
      ((𝟙 a, (cellIndexFunctor 1 2).map ((θ.unop, 𝟙 k.unop) : (n'.unop, k.unop) ⟶ (n.unop, k.unop)))
        : (a, _) ⟶ (a, _)))) :=
  rfl

/-- The cells at a first entry in cells of the powers at moved indices. -/
def pullCells (a : SimplexCategory)
    (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory))
    (ψ : ∀ n k, PairedPlace (K.obj ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n)) (topPlace k)
      (linePlace a n k))
    (hn : ∀ {n n' : SimplexCategory} (θ : n' ⟶ n) (k l) (u) (w),
      (ψ n' k).hom l u w ≫ (consFunctor 2).map ((𝟙 a, (cellIndexFunctor 1 2).map
          ((θ, 𝟙 k) : (n', k) ⟶ (n, k))) : (a, _) ⟶ (a, _)) =
        (ψ n k).hom l (u ≫ (appendZeroFunctor 2 1).map
          (K.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map θ))) w)
    (hk : ∀ (n : SimplexCategory) {k k' : SimplexCategory} (φ : k' ⟶ k) (l) (u) (w),
      (ψ n k').hom l u w ≫ (consFunctor 2).map ((𝟙 a, (cellIndexFunctor 1 2).map
          ((𝟙 n, φ) : (n, k') ⟶ (n, k))) : (a, _) ⟶ (a, _)) =
        (ψ n k).hom l u (w ≫ gridIndex.map
          ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).map φ))) :
    entryCells Z m a ⟶ gridColumns Z m K where
  app n :=
    { app := fun k ↦ gridPull Z m (ψ n.unop k.unop)
      naturality := fun k k' φ ↦ (gridPull_gridPower_map Z m
        ((sliceFunctor (0 : Fin 2) (zeroIndex 2)).map φ.unop) (ψ n.unop k.unop)
        (ψ n.unop k'.unop) _ (hk n.unop φ.unop)).symm }
  naturality n n' θ := NatTrans.ext (funext fun k ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, gridColumns_map_app, entryCells_map_app]
    exact (gridPull_map Z m _ (ψ n.unop k.unop) (ψ n'.unop k.unop) _
      (hn θ.unop k.unop)).symm)

/-- The squares in the shifted cells. -/
def squareCells : entryCells Z m ⦋1⦌ ⟶ gridColumns Z m shiftLevels :=
  pullCells Z m ⦋1⦌ shiftLevels shiftPair
    (fun _ _ _ u w ↦ triple_ext (congrArg (u 0 ≫ ·) (shiftUp.map_id ⦋0⦌).symm) rfl
      (Category.comp_id (w 2)))
    fun _ _ _ _ _ u _ ↦ triple_ext (Category.comp_id (u 0)) (Category.comp_id (u 1)) rfl

/-- The ends in the cells forgotten to. -/
def targetColumns : entryCells Z m ⦋0⦌ ⟶ gridColumns Z m (𝟭 _) :=
  pullCells Z m ⦋0⦌ (𝟭 _) endPair
    (fun _ _ _ _ w ↦ triple_ext (SimplexCategory.isTerminalZero.hom_ext _ _) rfl
      (Category.comp_id (w 2)))
    fun _ _ _ _ _ u _ ↦ triple_ext (Category.comp_id (u 0)) (Category.comp_id (u 1)) rfl

/-- The ends in the first columns. -/
def sourceColumns : entryCells Z m ⦋0⦌ ⟶ gridColumns Z m colLevels :=
  pullCells Z m ⦋0⦌ colLevels colPair
    (fun _ _ _ _ w ↦ triple_ext (SimplexCategory.isTerminalZero.hom_ext _ _) rfl
      (Category.comp_id (w 2)))
    fun _ _ _ _ _ u _ ↦ triple_ext (Category.comp_id (u 0)) (Category.comp_id (u 1)) rfl

/-- The source and the target of the cells at a first entry. -/
abbrev endsLeg : entryCells Z m ⦋1⦌ ⟶
    NUpleSimplicialSpace.cells 1
      ((levelSpace Z m).curry.obj (op ⦋0⦌) ⊗ (levelSpace Z m).curry.obj (op ⦋0⦌)) :=
  cellsMap 1 (lift ((levelSpace Z m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((levelSpace Z m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))

/-- The two ends in the pairs of cells forgotten to: the target, then the source. -/
def endsColumns :
    NUpleSimplicialSpace.cells 1
        ((levelSpace Z m).curry.obj (op ⦋0⦌) ⊗ (levelSpace Z m).curry.obj (op ⦋0⦌)) ⟶
      pairColumns Z m :=
  lift (cellsMap 1 (snd _ _) ≫ targetColumns Z m) (cellsMap 1 (fst _ _) ≫ sourceColumns Z m)

/-- An end of the cells at a first entry. -/
abbrev squareEndPlace (j : Fin 2) (n k : SimplexCategory) : linePlace ⦋0⦌ n k ⟶ linePlace ⦋1⦌ n k :=
  (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 ((cellIndexFunctor 1 2).obj (n, k))) :
    (⦋0⦌, _) ⟶ (⦋1⦌, _))

/-- The pullback of a square forgets to that of its target. -/
theorem shiftPair_tail (n k : SimplexCategory) :
    gridPull Z m (shiftPair n k) ≫ (((gridPower Z).obj (op (topPlace k))).obj (m : SegalGamma)).map
        (shiftTail.app ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n)).op =
      Z.map (placeMap m (squareEndPlace 1 n k)) ≫ gridPull Z m (endPair n k) :=
  gridPull_map Z m _ _ _ (squareEndPlace 1 n k) fun _ u w ↦ triple_ext
    (congrArg (u 0 ≫ ·) (show SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) =
      SimplexCategory.δ (0 : Fin 2) by decide)) rfl (Category.comp_id (w 2))

/-- The pullback of a square has as first column that of its source. -/
theorem shiftPair_head (n k : SimplexCategory) :
    gridPull Z m (shiftPair n k) ≫ (((gridPower Z).obj (op (topPlace k))).obj (m : SegalGamma)).map
        (shiftHead.app ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n)).op =
      Z.map (placeMap m (squareEndPlace 0 n k)) ≫ gridPull Z m (colPair n k) :=
  gridPull_map Z m _ _ _ (squareEndPlace 0 n k) fun _ _ w ↦
    triple_ext rfl rfl (Category.comp_id (w 2))

/-- The ends of a square are those of its shifted cell. -/
theorem endsLeg_endsColumns : endsLeg Z m ≫ endsColumns Z m = squareCells Z m ≫ shiftLegs Z m := by
  refine NatTrans.ext (funext fun n ↦ NatTrans.ext (funext fun k ↦ ?_))
  let C := (gridPower Z).obj (op (topPlace k.unop))
  let q := (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj n.unop
  have hl : ∀ {d : Fin 2 → SimplexCategory} (g : d ⟶ shiftLevels.obj q),
      (C.map (𝟙 (show SegalGamma from m))).app (op (shiftLevels.obj q)) ≫
        (C.obj (m : SegalGamma)).map g.op = (C.obj (m : SegalGamma)).map g.op := fun g ↦
    (congrArg (· ≫ _) (NatTrans.congr_app (C.map_id (m : SegalGamma)) _)).trans (Category.id_comp _)
  change lift (Z.map (placeMap m (squareEndPlace 0 n.unop k.unop)))
      (Z.map (placeMap m (squareEndPlace 1 n.unop k.unop))) ≫
      lift (snd _ _ ≫ gridPull Z m (endPair n.unop k.unop))
        (fst _ _ ≫ gridPull Z m (colPair n.unop k.unop)) =
    gridPull Z m (shiftPair n.unop k.unop) ≫
      lift ((C.map (𝟙 _)).app _ ≫ (C.obj (m : SegalGamma)).map (shiftTail.app q).op)
        ((C.map (𝟙 _)).app _ ≫ (C.obj (m : SegalGamma)).map (shiftHead.app q).op)
  rw [comp_lift, comp_lift, lift_snd_assoc, lift_fst_assoc]
  exact congrArg₂ (fun s t ↦ lift s t)
    ((shiftPair_tail Z m n.unop k.unop).symm.trans (congrArg (_ ≫ ·) (hl _).symm))
    ((shiftPair_head Z m n.unop k.unop).symm.trans (congrArg (_ ≫ ·) (hl _).symm))

/-- The unit object of a target at a label. -/
abbrev unitObjectAt (e : (levelSpace Z 0).Obj) : (levelSpace Z m).Obj :=
  objMap ((Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (m : SegalGamma))) e

/-- The two ends of the arrows out of the unit. -/
abbrev unitEndsPoint (e : (levelSpace Z 0).Obj) (y : (levelSpace Z m).Obj) :
    NUpleSimplicialSpace.cells 1 ((Functor.const (Fin 2 → SimplexCategory)ᵒᵖ).obj Δ[0]) ⟶
      NUpleSimplicialSpace.cells 1
        ((levelSpace Z m).curry.obj (op ⦋0⦌) ⊗ (levelSpace Z m).curry.obj (op ⦋0⦌)) :=
  cellsMap 1 (lift ((levelSpace Z m).objPoint (unitObjectAt Z m e))
    ((levelSpace Z m).objPoint y))

/-- The row and the unit over the arrows to `y`. -/
def unitPointRows (e : (levelSpace Z 0).Obj) (y : (levelSpace Z m).Obj) :
    levelPoint (gridColumns Z m rowLevels ⊗ unitColumns Z) 0 :=
  (constCell Z m (rowLevels.obj ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))
      (topPlace ⦋0⦌) y,
    constCell Z 0 pointIndex (topPlace ⦋0⦌) e)

/-- The ends at the unit and at `y` are what the row and the unit forget to. -/
theorem unitEndsPoint_endsColumns (e : (levelSpace Z 0).Obj) (y : (levelSpace Z m).Obj) :
    unitEndsPoint Z m e y ≫ endsColumns Z m =
      pointRows (unitPointRows Z m e y) ≫ unitLegs Z m := by
  refine terminalRows_hom_ext (Eq.trans ?_ (congrArg (mapPoint (unitLegs Z m))
    (mapPoint_pointRows (unitPointRows Z m e y))).symm)
  refine (congrArg (mapPoint (endsColumns Z m))
    (?_ : mapPoint (unitEndsPoint Z m e y) terminalPoint =
      ((degenerate Z m (linePlace ⦋0⦌ ⦋0⦌ ⦋0⦌) (unitObjectAt Z m e),
        degenerate Z m (linePlace ⦋0⦌ ⦋0⦌ ⦋0⦌) y) : _ × _))).trans ?_
  · exact Prod.ext (SSet.yonedaEquiv_const _) (SSet.yonedaEquiv_const _)
  refine Prod.ext ?_ ?_
  · refine (gridPull_degenerate Z m (endPair ⦋0⦌ ⦋0⦌) y).trans (Eq.symm ?_)
    let q := (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌
    let C := (gridPower Z).obj (op (topPlace ⦋0⦌))
    refine Eq.trans ?_ (map_constCell Z m (q := topPlace ⦋0⦌) (Codiagonal.rowCollapse.app q) y)
    have h : (C.map (𝟙 (show SegalGamma from m))).app (op (rowLevels.obj q)) ≫
        (C.obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app q).op =
        (C.obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app q).op :=
      (congrArg (· ≫ _) (NatTrans.congr_app (C.map_id (m : SegalGamma)) _)).trans
        (Category.id_comp _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (unitPointRows Z m e y).1
  · refine (gridPull_degenerate Z m (colPair ⦋0⦌ ⦋0⦌) (unitObjectAt Z m e)).trans (Eq.symm ?_)
    exact (congrArg _ (label_constCell Z 0 (SegalGamma.unitHom (m : SegalGamma)) e)).trans
      (map_constCell Z m _ (unitObjectAt Z m e))

/-- The space of arrows from the unit to an object. -/
abbrev unitArrows (e : (levelSpace Z 0).Obj) (y : (levelSpace Z m).Obj) :
    NUpleSimplicialSpace.{0} 2 :=
  (levelSpace Z m).homSpace (unitObjectAt Z m e) y

/-- **The cells of the space of arrows out of the unit in the vertical lines of the
décalages.** -/
def homLines (e : (levelSpace Z 0).Obj) (y : (levelSpace Z m).Obj) :
    NUpleSimplicialSpace.cells 1 (unitArrows Z m e y) ⟶ decalageLines Z m :=
  (cellsHoPullback _ _ 1).hom ≫
    hoPullbackRows.map (squareCells Z m) (pointRows (unitPointRows Z m e y)) (endsColumns Z m)
      (endsLeg_endsColumns Z m) (unitEndsPoint_endsColumns Z m e y)

section Exact

variable (e : (levelSpace Z 0).Obj) (y : (levelSpace Z m).Obj)
  (s : levelPoint (entryCells Z m ⦋1⦌) 1)
  (hs : mapPoint (endsLeg Z m) s =
    ((degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) (unitObjectAt Z m e),
      degenerate Z m (linePlace ⦋0⦌ ⦋1⦌ ⦋0⦌) y) : _ × _))

include hs in
/-- A square with degenerate ends agrees exactly with the objects. -/
theorem exactSquare_spec :
    (SSet.const s : Δ[0] ⟶ _) ≫ ((endsLeg Z m).app (op ⦋1⦌)).app (op ⦋0⦌) =
      𝟙 _ ≫ ((unitEndsPoint Z m e y).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  rw [SSet.const_comp, Category.id_comp]
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans (hs.trans ?_))
  exact Prod.ext (SSet.yonedaEquiv_const _).symm (SSet.yonedaEquiv_const _).symm

/-- A square with degenerate ends, as an arrow of arrows with constant paths. -/
def exactSquare : levelPoint (NUpleSimplicialSpace.cells 1 (unitArrows Z m e y)) 1 :=
  SSet.yonedaEquiv (hoPullback.lift (exactSquare_spec Z m e y s hs))

/-- The index of the edges of the vertical line. -/
abbrev lineArrowIndex : Fin 2 → SimplexCategory :=
  (sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋1⦌

/-- **A square with degenerate ends goes to the cell of the décalage with constant paths on its
shifted cell, the row at `y` and the unit.** -/
theorem homLines_exactSquare :
    let C := (gridPower Z).obj (op (topPlace ⦋0⦌))
    ∀ (ht : (SSet.const (mapPoint (squareCells Z m) s) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (shiftTail.app lineArrowIndex).op =
      (SSet.const (constCell Z m (rowLevels.obj lineArrowIndex) (topPlace ⦋0⦌) y) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app lineArrowIndex).op)
      (hh : (SSet.const (mapPoint (squareCells Z m) s) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (shiftHead.app lineArrowIndex).op =
      (SSet.const (constCell Z 0 pointIndex (topPlace ⦋0⦌) e) :
          Δ[0] ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)) ≫
        (Codiagonal.unitColumn C).app (CobordismLow.Local.Index.mk m lineArrowIndex)),
    mapPoint (homLines Z m e y) (exactSquare Z m e y s hs) =
      SSet.yonedaEquiv (Codiagonal.decalageCell _ _ _ ht hh) := by
  intro C ht hh
  refine hoPullback.map_app_yonedaEquiv_lift
    (h₁ := congrArg (fun t ↦ (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (endsLeg_endsColumns Z m))
    (h₂ := congrArg (fun t ↦ (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (unitEndsPoint_endsColumns Z m e y))
    (w' := Codiagonal.decalageCell_spec _ _ _ ht hh) (SSet.const_comp _ _) ?_
  refine (Category.id_comp _).trans (SSet.yonedaEquiv.injective ?_)
  refine (basePoint_app_zero (unitPointRows Z m e y) 1 _).trans ?_
  refine Prod.ext ?_ (SSet.yonedaEquiv_const _).symm
  let v := rowLevels.map ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  refine Eq.trans ?_ ((map_constCell Z m (q := topPlace ⦋0⦌) v y).trans
    (SSet.yonedaEquiv_const _).symm)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg (· ≫ _) (NatTrans.congr_app (C.map_id (m : SegalGamma)) _)).trans
      (Category.id_comp _)) (op ⦋0⦌)) _

/-- **A square with degenerate ends in the undercategory is the edge of the degenerate start and
the cell of the décalage with constant paths.** -/
theorem linesToUnder_exactSquare :
    let C := (gridPower Z).obj (op (topPlace ⦋0⦌))
    ∀ (ht : (SSet.const (mapPoint (squareCells Z m) s) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (shiftTail.app lineArrowIndex).op =
      (SSet.const (constCell Z m (rowLevels.obj lineArrowIndex) (topPlace ⦋0⦌) y) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (rowLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (Codiagonal.rowCollapse.app lineArrowIndex).op)
      (hh : (SSet.const (mapPoint (squareCells Z m) s) :
          Δ[0] ⟶ (C.obj (m : SegalGamma)).obj (op (shiftLevels.obj lineArrowIndex))) ≫
        (C.obj (m : SegalGamma)).map (shiftHead.app lineArrowIndex).op =
      (SSet.const (constCell Z 0 pointIndex (topPlace ⦋0⦌) e) :
          Δ[0] ⟶ (C.obj (0 : ℕ)).obj (op pointIndex)) ≫
        (Codiagonal.unitColumn C).app (CobordismLow.Local.Index.mk m lineArrowIndex)),
    mapPoint (linesToUnder Z m) (mapPoint (homLines Z m e y) (exactSquare Z m e y s hs)) =
      SSet.yonedaEquiv (Codiagonal.edgeOfSides m _ _
        (verticalStart_meet (C := Codiagonal.decalage C) m
          (Codiagonal.decalageCell _ _ _ ht hh))) := by
  intro C ht hh
  refine (congrArg _ (homLines_exactSquare Z m e y s hs ht hh)).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  exact comp_strictLine_edge (C := Codiagonal.decalage C) m _

end Exact

end FusionFieldTheory.CosliceTwo
