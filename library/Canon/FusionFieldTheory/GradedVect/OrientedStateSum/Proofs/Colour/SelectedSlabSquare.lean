/-
The square of a slab of lifts in the model of the two-level lax coslice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.CapSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedEnds
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeSquareBase
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CellFillers

/-!
# The square of a slab of lifts

The square of a slab in the two-level lax coslice, read at the index of squares in the model, has
as rows and columns the edges at the ends of the slab read through the first row. When these are
the values of lifts with exact boxes at a closed arc and at the curve standing still at its start,
its sides are the strict value at the arc and the point, as the lifting of loops of caps asks, and
its image under a map out of the base is the image of the square under the slab.

## Main definitions

* `FusionFieldTheory.Colour.modelSquare`: a square read in the model at the index of squares.

## Main results

* `FusionFieldTheory.Colour.cubeSquare_image`: **its image.**
* `FusionFieldTheory.LiftFamily.cubeSquare_sides`: **the sides of the square of a slab of lifts.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding cellIndex decalage pairIndex pairHom
open HigherBord CobordismLow
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index toPoint)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.CircleValue (curves exactLifts rowLine rowBack cellMap)
open FusionFieldTheory.Codiagonal (CubeCells decalage lineIndex lineMap rowCells
  rowPlace rowCollapse lifts proj pointIndex pairIndex pairHom)
open FusionFieldTheory.TwoDim (closedArcs emptyCurves pointDiagram pointCell)

noncomputable section

namespace FusionFieldTheory

namespace Colour

/-- The entries of a pair at the index of its cells. -/
def pairCell (a b : ℕ) : cellIndex a b ⟶ pairIndex ⦋a⦌ ⦋b⦌ := fun i ↦ match i with
  | 0 => (𝟙 ⦋a⦌ : _)
  | 1 => (𝟙 ⦋b⦌ : _)

/-- The line of a point at the index of vertical edges. -/
def columnLine : lineIndex 1 ⦋0⦌ ⟶ forgetLast.obj (Index.mk 1 (cellIndex 0 1)) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 ⦋0⦌)

/-- A square read in the model at the index of squares. -/
abbrev modelSquare (L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (L.obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌)) ⟶ (model L).obj (Index.mk 1 (cellIndex 1 1)) :=
  (L.obj (1 : ℕ)).map (pairCell 1 1).op ≫
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app (Index.mk 1 (cellIndex 1 1))

variable (L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- Its restrictions are those of the square. -/
theorem modelSquare_map {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋1⦌) (θ' : ⦋b⦌ ⟶ ⦋1⦌) :
    modelSquare L ≫ (model L).map (cellMap 1 θ θ') =
      (L.obj (1 : ℕ)).map (pairHom θ θ').op ≫ (L.obj (1 : ℕ)).map (pairCell a b).op ≫
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app
          (Index.mk 1 (cellIndex a b)) := by
  rw [Category.assoc, ← (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).naturality,
    Local.uncurry_map_vertexIndex, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp]
  congr 3
  funext i
  fin_cases i
  · exact (Category.comp_id θ).trans (Category.id_comp θ).symm
  · exact (Category.comp_id θ').trans (Category.id_comp θ').symm

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- An edge read at an index is its value read through the index and the first row. -/
theorem endReading_eq (f : Codiagonal.obj (decalage B) ⟶ rowCells L) {q : Fin 2 → SimplexCategory}
    (g : (forgetLast.obj (Index.mk 1 q)).2.unop ⟶ Codiagonal.lineFunctor.obj ⦋1⦌)
    (u : q ⟶ pairIndex ⦋1⦌ ⦋0⦌) (hu : rowCollapse.app q ≫ rowPlace.map g = u) :
    endReading f (Index.mk 1 q) (𝟙 _, g.op) =
      CategoryStruct.comp (Y := (L.obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋0⦌)))
        ((f.app ((1 : ℕ) : SegalGamma)).app (op (Codiagonal.lineFunctor.obj ⦋1⦌)))
        ((L.obj (1 : ℕ)).map u.op ≫
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app (Index.mk 1 q)) := by
  subst hu
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Functor.uncurry.map f).naturality (X := lineIndex 1 ⦋1⦌)
      (Y := forgetLast.obj (Index.mk 1 q)) (𝟙 _, g.op))).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine Eq.trans ?_ ((L.obj (1 : ℕ)).map_comp (rowPlace.map g).op (rowCollapse.app q).op).symm
  refine congrArg₂ (· ≫ ·) ?_ (Codiagonal.cellsMap_app 1 rowCollapse q)
  change ((rowCells L).map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

variable {L} {K : SSet.{0}} (E : K ⟶ ((Codiagonal.obj (decalage B)).obj (1 : ℕ)).obj
  (op (Codiagonal.lineFunctor.obj ⦋1⦌)))

/-- A row read in the model is the edge read at the index of edges. -/
theorem modelSquare_row (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (f : Codiagonal.obj (decalage B) ⟶
      CosliceTwo.familyObj T ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op)
    {s : K ⟶ ((CosliceTwo.familyObj T).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))} (j : Fin 2)
    (h : s ≫ ((CosliceTwo.familyObj T).obj (1 : ℕ)).map
        (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op =
      E ≫ CosliceTwo.rowMap T 1 f ⦋1⦌) :
    (s ≫ modelSquare (CosliceTwo.familyObj T)) ≫ (model (CosliceTwo.familyObj T)).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) =
      CategoryStruct.comp (Y := (Functor.uncurry.obj (Codiagonal.obj (decalage B))).obj
        (lineIndex 1 ⦋1⦌)) E (endReading f _ (rowLine 1 1)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (modelSquare_map _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (E ≫ ·) (Eq.symm ?_))
  refine endReading_eq (CosliceTwo.familyObj T) f (q := cellIndex 1 0)
    (fun i ↦ match i with | 0 => (𝟙 ⦋1⦌ : _)) (pairCell 1 0) (funext fun i ↦ ?_)
  fin_cases i
  · exact Category.id_comp (𝟙 ⦋1⦌)
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- A column read in the model is the edge read at an end, at the index of vertical edges. -/
theorem modelSquare_column (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (f : Codiagonal.obj (decalage B) ⟶
      CosliceTwo.familyObj T ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op)
    {s : K ⟶ ((CosliceTwo.familyObj T).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))} (i : Fin 2)
    (h : s ≫ ((CosliceTwo.familyObj T).obj (1 : ℕ)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)).op =
      ((E ≫ ((Codiagonal.obj (decalage B)).obj (1 : ℕ)).map
          (Codiagonal.lineFunctor.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op) ≫
        CosliceTwo.rowMap T 1 f ⦋0⦌) ≫ ((CosliceTwo.familyObj T).obj (1 : ℕ)).map
          (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op) :
    (s ≫ modelSquare (CosliceTwo.familyObj T)) ≫ (model (CosliceTwo.familyObj T)).map
        (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)) =
      CategoryStruct.comp (Y := (Functor.uncurry.obj (Codiagonal.obj (decalage B))).obj
        (lineIndex 1 ⦋1⦌)) E
        (endReading f _ (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫ columnLine)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (modelSquare_map _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  let L := CosliceTwo.familyObj T
  refine (congrArg (fun t ↦ (t ≫ (L.obj (1 : ℕ)).map _) ≫ _) ((Category.assoc _ _ _).trans
    (congrArg (E ≫ ·) ((f.app ((1 : ℕ) : SegalGamma)).naturality
      (Codiagonal.lineFunctor.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op)))).trans ?_
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (E ≫ ·) ?_))
  refine Eq.trans ?_ (endReading_eq L f (q := cellIndex 0 1)
    (fun i' ↦ match i' with | 0 => (SimplexCategory.const ⦋0⦌ ⦋1⦌ i : _))
    (pairCell 0 1 ≫ pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
      pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌)) (funext fun k ↦ ?_)).symm
  · refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    simp only [op_comp, Functor.map_comp, Category.assoc]
    rfl
  · fin_cases k
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- Squares read in the model move with maps of targets. -/
theorem modelSquare_squaresMap {L L' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : L ⟶ L') :
    modelSquare L ≫ squaresMap Ψ =
      (Ψ.app ((1 : ℕ) : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌)) ≫ modelSquare L' := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app
    (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map Ψ))
      (Index.mk 1 (cellIndex 1 1)))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Ψ.app ((1 : ℕ) : SegalGamma)).naturality (pairCell 1 1).op)).trans (Category.assoc _ _ _))

/-- A cell read as a square, pushed and read in the model, is pushed at the index of squares. -/
theorem toCell_comp_modelSquare {L L' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : L ⟶ L') :
    ((Functor.uncurry.obj L).map (Local.vertexIndex 1
        (Codiagonal.toCell (q := pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) ≫
      (Ψ.app ((1 : ℕ) : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌))) ≫ modelSquare L' =
      (Functor.uncurry.map Ψ ≫ Canon.InjectiveReplacement.unit _).app
        (Index.mk 1 (cellIndex 1 1)) := by
  have he : pairCell 1 1 ≫ Codiagonal.toCell (q := pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) =
      𝟙 (cellIndex 1 1) := by
    funext i
    fin_cases i
    · exact Category.id_comp (𝟙 ⦋1⦌)
    · exact Category.id_comp (𝟙 ⦋1⦌)
  rw [Local.uncurry_map_vertexIndex, (Ψ.app ((1 : ℕ) : SegalGamma)).naturality, Category.assoc,
    ← Category.assoc ((L'.obj (1 : ℕ)).map _), ← Functor.map_comp, ← op_comp, he, op_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- **The image of the square of a slab** under a map out of the base is that of the square under
the slab. -/
theorem cubeSquare_image {GZ : Canon.GammaSpace.{0} 3} {K : SSet.{0}}
    {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶ C')
    (c : CubeCells (CosliceTwo.firstTwo.obj GZ) 1 K)
    {x : ((Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)).obj
      (Index.mk 1 (cellIndex 1 1))) _⦋0⦌}
    (hx : c.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj (1 : ℕ)).map
        (Codiagonal.shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
      Codiagonal.readCell (q := pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) (SSet.const x)) :
    (CosliceTwo.cubeSquare c ≫ modelSquare (CosliceTwo.familyObj (CosliceTwo.levels GZ))) ≫
        squaresMap (CosliceTwo.forget GZ ≫ r) =
      SSet.const (((Functor.uncurry.map (CosliceTwo.doubleUnit _ ≫ r) ≫
        Canon.InjectiveReplacement.unit _).app (Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) x) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (modelSquare_squaresMap _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (r.app ((1 : ℕ) : SegalGamma)).app (op (pairIndex ⦋1⦌ ⦋1⦌)))
      (CosliceTwo.cubeSquare_forget c)).trans (Category.assoc _ _ _)))).trans ?_
  refine (congrArg (fun v ↦ (v ≫ _) ≫ _) hx).trans ?_
  have h := toCell_comp_modelSquare (CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r)
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (SSet.const x ≫ ·) ((Category.assoc _ _ _).symm.trans h)).trans
    (SSet.const_comp _ _)

end Colour

namespace LiftFamily

open Extension (cutsAt)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  {GZ : Canon.GammaSpace.{0} 3} {K : SSet.{0}} (π : K ⟶ lifts (proj C) (rowsBase u))
  (ρ : model C ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))
  (c : CubeCells (CosliceTwo.firstTwo.obj GZ) 1 K) (t : (closedArcs : SSet.{0}) _⦋0⦌)

/-- **The sides of the square of a slab of lifts.** When the edges at its ends are the values of
the lifts at the curve standing still at the start of an arc and at the arc, the columns and the
first row of the square are the point and the second row is the strict value at the arc. -/
theorem cubeSquare_sides
    {point : pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    (hpoint : Functor.whiskerRight emptyCurves.ι (tensorRight K) ≫
        strictHom (familyTheory (π ≫ exactLifts ρ LF.joinCells LF.joinCells_head
          LF.joinCells_tail ≫ hoFiber.ι _ _ ≫ Colour.rowTheories (CosliceTwo.firstRow GZ))) =
      Canon.mapSpace.proj _ K ≫ toPoint emptyCurves.toDiagram ≫ point)
    (h₀ : c.endEdge 0 = LF.exactValue π ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1))))
    (h₁ : c.endEdge 1 = LF.exactValue π ρ ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1)) :
    let L := CosliceTwo.familyObj (CosliceTwo.levels GZ)
    let σ := CosliceTwo.cubeSquare c ≫ Colour.modelSquare L
    σ ≫ squareColumns (diagramCells (model L)) (op ⦋1⦌) =
        lift (SSet.const (pointCell point 0 1)) (SSet.const (pointCell point 0 1)) ∧
      σ ≫ squareRows (diagramCells (model L)) =
        lift (SSet.const (pointCell point 1 0)) (lift (SSet.const t.1) (𝟙 K) ≫
          (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K) (familyTheory (π ≫
            exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫ hoFiber.ι _ _ ≫
              Colour.rowTheories (CosliceTwo.firstRow GZ)))).app
                (Index.mk 1 (cellIndex 1 0))) := by
  intro L σ
  refine ⟨(comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_),
    (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)⟩
  iterate 2
    refine (Colour.modelSquare_column (c.endEdge 1) (CosliceTwo.levels GZ)
      (CosliceTwo.firstRow GZ) _ ?_).trans
        (LF.endEdge_arcEnd π ρ (CosliceTwo.firstRow GZ) t hpoint h₁ _ 0 1 Colour.columnLine).symm
    refine (CosliceTwo.cubeSquare_column c _).trans (congrArg (fun v ↦ (v ≫ _) ≫ _) ?_)
    first
      | exact (c.endEdge_start 1).symm
      | exact (c.endEdge_end 1).symm
  · exact (Colour.modelSquare_row (c.endEdge 0) (CosliceTwo.levels GZ) (CosliceTwo.firstRow GZ) 0
      (CosliceTwo.cubeSquare_row c 0)).trans
        (LF.endEdge_idle π ρ (CosliceTwo.firstRow GZ) t hpoint h₀ 1 0 (rowLine 1 1)).symm
  · exact (Colour.modelSquare_row (c.endEdge 1) (CosliceTwo.levels GZ) (CosliceTwo.firstRow GZ) 1
      (CosliceTwo.cubeSquare_row c 1)).trans
        (LF.endEdge_arc π ρ (CosliceTwo.firstRow GZ) t h₁).symm

end LiftFamily

end FusionFieldTheory
