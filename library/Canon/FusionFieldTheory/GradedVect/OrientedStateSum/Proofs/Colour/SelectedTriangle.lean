/-
The triangle of lifts on the top of the cap.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LineUnit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSlabSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitPlane
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.TwoPiece
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedArc

/-!
# The triangle of lifts on the top of the cap

The cut of the triangle on the top of the boundary of the cap is a triangle of curves whose long
side is the arc of the square of the cap, with no point at its two ends. The values of lifts with
exact boxes at it are a triangle of the undercategory over one triangle of rows: its outer
vertices are one point, and its long side is the edge at the end of a slab of lifts at the arc.
Read through the first row it is the triangle on the top of the boundary of the cap of a theory
without critical points over the theory of curves of the lifts.

## Main definitions

* `FusionFieldTheory.CircleValue.topTriangle`: the triangle of curves.
* `FusionFieldTheory.LiftFamily.lineValue`: the values of the lifts at chains of curves.

## Main results

* `FusionFieldTheory.LiftFamily.lineValue_proj`: the values lie over the rows.
* `FusionFieldTheory.LiftFamily.exists_topValue_sides`: **the sides of the value at the triangle.**
* `FusionFieldTheory.LiftFamily.boundaryTop_topValue`: **it is the top of the cap.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding cellIndex decalage pairIndex pairHom
open HigherCat.Bridge (mapPoint)
open HigherBord CobordismLow
open Canon.Bordism (frameType)
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model Index toPoint)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.CircleValue (curves exactLifts rowLine rowBack arcCurve emptyLines)
open FusionFieldTheory.Codiagonal (CubeCells decalage lineIndex lineMap rowCells total
  rowPlace rowCollapse lifts proj pointIndex pairIndex pairHom)
open FusionFieldTheory.Extension (cutsAt)
open FusionFieldTheory.RotationSphere (forgetColour)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory

namespace CircleValue

/-- **The triangle of curves on the top of the cap**, as a line. -/
def topTriangle (s : directionSimplices _⦋0⦌) : (curves.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌ :=
  (curves.map (rowBack 1 2)).app (op ⦋0⦌) (topArcs s)

/-- Read as rows it is the cut of the top. -/
theorem map_rowLine_topTriangle (s : directionSimplices _⦋0⦌) :
    (curves.map (rowLine 1 2)).app (op ⦋0⦌) (topTriangle s) = topArcs s := by
  rw [topTriangle, ← NatTrans.comp_app_apply, ← curves.map_comp, rowBack_rowLine, curves.map_id]
  rfl

/-- **Its long side is the arc** of the square of the cap. -/
theorem cutsAt_topTriangle (s : directionSimplices _⦋0⦌) :
    cutsAt (F := curves) (SimplexCategory.δ (1 : Fin 3)) (topTriangle s) =
      (arcCurve (𝟙 curves)).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) := by
  let θ := CobordismLow.Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((SimplexCategory.δ (1 : Fin 3), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))
  have e : rowBack 1 2 ≫ lineMap 1 (SimplexCategory.δ (1 : Fin 3)) =
      forgetLast.map θ ≫ rowBack 1 1 := by
    refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun r ↦ ?_))
    fin_cases r
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k <;> rfl))
  refine ((NatTrans.comp_app_apply _ _ _ _).symm.trans ?_)
  rw [← curves.map_comp, e, curves.map_comp, NatTrans.comp_app_apply]
  exact congrArg ((curves.map (rowBack 1 1)).app (op ⦋0⦌)) (topArcs_long s).symm

/-- The ends of the curve of a closed arc have no point. -/
theorem exists_emptyLines_end (t : (closedArcs : SSet.{0}) _⦋0⦌) (i : Fin 2) :
    ∃ z : (emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌,
      ((Rotation.emptyPart (frameType 1 1)).ι.app _).app (op ⦋0⦌) z =
        cutsAt (F := curves) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
          ((curves.map (rowBack 1 1)).app (op ⦋0⦌) t.1) := by
  refine ⟨⟨(curves.map (rowBack 1 0)).app (op ⦋0⦌)
      ((curves.map (forgetLast.map (RotationSphere.endVertex i))).app (op ⦋0⦌) t.1),
    (Rotation.emptyPart (frameType 1 1)).mem_app (rowBack 1 0) (t.2 i)⟩, ?_⟩
  change (curves.map (rowBack 1 0)).app (op ⦋0⦌) _ =
    (curves.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌) _
  rw [← NatTrans.comp_app_apply, ← curves.map_comp, ← NatTrans.comp_app_apply, ← curves.map_comp,
    lineMap_rowBack]

/-- A chain of rows read in two directions is the chain read in the model. -/
theorem rowDegeneracy_rowLine {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (f : Codiagonal.obj (decalage B) ⟶ rowCells L)
    (a : ℕ) :
    (Functor.uncurry.obj (Codiagonal.obj (decalage B))).map (rowLine 1 a) ≫
        (Functor.uncurry.map f).app (forgetLast.obj (Index.mk 1 (cellIndex a 0))) ≫
          (Colour.rowDegeneracy L).app (Index.mk 1 (cellIndex a 0)) =
      CategoryStruct.comp (Y := (L.obj (1 : ℕ)).obj (op (pairIndex ⦋a⦌ ⦋0⦌)))
        ((f.app ((1 : ℕ) : SegalGamma)).app (op (Codiagonal.lineFunctor.obj ⦋a⦌)))
        ((L.obj (1 : ℕ)).map (Colour.pairCell a 0).op) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Functor.uncurry.map f).naturality (X := lineIndex 1 ⦋a⦌)
      (Y := forgetLast.obj (Index.mk 1 (cellIndex a 0))) (rowLine 1 a))).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  let g : (forgetLast.obj (Index.mk 1 (cellIndex a 0))).2.unop ⟶ Codiagonal.lineFunctor.obj ⦋a⦌ :=
    fun i ↦ match i with | 0 => (𝟙 ⦋a⦌ : _)
  have hu : rowCollapse.app (cellIndex a 0) ≫ rowPlace.map g = Colour.pairCell a 0 := by
    funext i
    fin_cases i
    · exact Category.id_comp (𝟙 ⦋a⦌)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  refine Eq.trans ?_ (congrArg (fun u ↦ (L.obj (1 : ℕ)).map u.op) hu)
  refine Eq.trans ?_ ((L.obj (1 : ℕ)).map_comp (rowPlace.map g).op
    (rowCollapse.app (cellIndex a 0)).op).symm
  refine congrArg₂ (· ≫ ·) ?_ (Codiagonal.cellsMap_app 1 rowCollapse (cellIndex a 0))
  change ((rowCells L).map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

section Empty

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (ρ : model C ⟶ Functor.uncurry.obj B) {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  {K : SSet.{0}} (W : joinCurves ⋙ tensorRight K ⟶
    Codiagonal.onLevels Codiagonal.shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)
  {e : Codiagonal.joinIndex ⋙ pointLines ⟶ Codiagonal.onLevels Codiagonal.shiftLevels ⋙ model C}
  (hW : Functor.whiskerLeft Codiagonal.joinIndex (emptyFamilyIncl K) ≫ W =
    Functor.whiskerLeft Codiagonal.joinIndex (emptyFamilyPoint K) ≫ e)
  {π₀ : forgetLast ⋙ pointLines ⟶ model C}
  (hφ : Functor.whiskerLeft forgetLast (Rotation.emptyPart (frameType 1 1)).ι ≫ φ =
    Functor.whiskerLeft forgetLast (toPointLines emptyLines) ≫ π₀)

include hW hφ in
/-- The values of the exact lifts are equal at curves without points. -/
theorem exactLifts_evalAt_empty (t₀ : K _⦋0⦌) {d : Local.Index 1}
    (y y' : (emptyLines.obj d) _⦋0⦌) :
    exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt d
        (((Rotation.emptyPart (frameType 1 1)).ι.app d).app (op ⦋0⦌) y) =
      exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt d
        (((Rotation.emptyPart (frameType 1 1)).ι.app d).app (op ⦋0⦌) y') := by
  obtain ⟨ψ, h⟩ := exists_familyOfHom_eq_exactLifts ρ W hh ht
  have hr := NatTrans.congr_app (emptyRetraction_strictHom_exactLifts ρ W hh ht hW hφ t₀) d
  rw [h, strictHom_familyOfHom] at hr
  have hr' : (emptyRetraction t₀).app d ≫ (emptyFamilyIncl K).app d ≫ ψ.app d =
      (emptyFamilyIncl K).app d ≫ ψ.app d := by
    have := congrArg (· ≫ Canon.InjectiveReplacement.counit _ d) hr
    simpa only [NatTrans.comp_app, Category.assoc, Canon.InjectiveReplacement.unit_counit,
      Category.comp_id] using this
  rw [← Category.assoc (exactLifts ρ W hh ht), ← Category.assoc (exactLifts ρ W hh ht), h,
    familyOfHom_evalAt, familyOfHom_evalAt]
  have hy : ∀ z : (emptyLines.obj d) _⦋0⦌,
      lift (SSet.const (((Rotation.emptyPart (frameType 1 1)).ι.app d).app (op ⦋0⦌) z)) (𝟙 K) ≫
          ψ.app d =
        (lift (SSet.const z) (𝟙 K) ≫ (emptyFamilyPoint K).app d) ≫ (pointSection t₀).app d ≫
          (emptyFamilyIncl K).app d ≫ ψ.app d := fun z ↦ by
    have e : lift (SSet.const z) (𝟙 K) ≫ (emptyFamilyIncl K).app d =
        lift (SSet.const (((Rotation.emptyPart (frameType 1 1)).ι.app d).app (op ⦋0⦌) z)) (𝟙 K) :=
      (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))
    refine (congrArg (· ≫ ψ.app d) e.symm).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) hr'.symm).trans ?_
    simp only [NatTrans.comp_app, Category.assoc]
  rw [hy y, hy y']
  exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Empty

/-- The value of a theory of a natural map at a point. -/
theorem theoryOfHom_evalAt {G : Local.Index 1 ⥤ SSet.{0}} (ψ : curves ⟶ G) (d : Local.Index 1)
    (q : (curves.obj d) _⦋0⦌) {K : SSet.{0}} :
    (SSet.const (theoryOfHom ψ) : K ⟶ _) ≫ coherentNat.evalAt d q =
      SSet.const ((ψ.app d).app (op ⦋0⦌) q) := by
  rw [← familyOfHom_proj, familyOfHom_evalAt, ← SSet.const_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.app d) (lift_fst _ _))

end CircleValue

namespace LiftFamily

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)
  {K : SSet.{0}} (π : K ⟶ lifts (proj C) (rowsBase u)) (ρ : model C ⟶ Functor.uncurry.obj B)

/-- **The values of the lifts at a chain of curves**, in the undercategory. -/
def lineValue {n : SimplexCategory} (y : (curves.obj (lineIndex 1 n)) _⦋0⦌) :
    K ⟶ (total (decalage B) 1).obj (op n) :=
  π ≫ exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫ hoFiber.ι _ _ ≫
    coherentNat.evalAt (lineIndex 1 n) y

/-- They move with the operators. -/
theorem lineValue_map {n n' : SimplexCategory} (θ : n' ⟶ n)
    (y : (curves.obj (lineIndex 1 n)) _⦋0⦌) :
    LF.lineValue π ρ y ≫ (total (decalage B) 1).map θ.op = LF.lineValue π ρ (cutsAt θ y) := by
  refine (Category.assoc _ _ _).trans (congrArg (π ≫ ·) ?_)
  rw [← Codiagonal.uncurry_map_lineMap]
  exact CircleValue.exactLifts_evalAt_map ρ LF.joinCells LF.joinCells_head LF.joinCells_tail
    (lineMap 1 θ) y

/-- **They lie over the rows**: their images in the base are units. -/
theorem lineValue_proj {n : SimplexCategory} (y : (curves.obj (lineIndex 1 n)) _⦋0⦌) :
    ∃ x : K ⟶ ((rowCells B).obj ((1 : ℕ) : SegalGamma)).obj (op (Codiagonal.lineFunctor.obj n)),
      LF.lineValue π ρ y ≫ ((proj B).app ((1 : ℕ) : SegalGamma)).app
          (op (Codiagonal.lineFunctor.obj n)) =
        x ≫ ((Codiagonal.baseUnit (rowCells B)).app ((1 : ℕ) : SegalGamma)).app
          (op (Codiagonal.lineFunctor.obj n)) := by
  let ψ := CircleValue.rowsOf (strictHom u ≫ ρ)
  refine ⟨SSet.const ((ψ.app (lineIndex 1 n)).app (op ⦋0⦌) y), ?_⟩
  let W := LF.joinCells
  have h := CircleValue.exactLifts_spec ρ W LF.joinCells_head LF.joinCells_tail
  rw [← CircleValue.exactLifts_ι, SSet.comp_const] at h
  refine Eq.trans ?_ (SSet.const_comp _ _).symm
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (π ≫ ·) ?_).trans (SSet.comp_const _ _)
  have hp : CircleValue.projTheories B ≫ coherentNat.evalAt (lineIndex 1 n) y =
      coherentNat.evalAt (lineIndex 1 n) y ≫ ((Functor.uncurry.map (proj B)).app _) :=
    coherentNat.postcomp_evalAt _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t ↦ exactLifts ρ W _ _ ≫ hoFiber.ι _ _ ≫ t) hp.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ coherentNat.evalAt (lineIndex 1 n) y) h).trans ?_
  refine (congrArg (fun b ↦ (SSet.const b : lifts (proj C) (rowsBase u) ⟶ _) ≫
    coherentNat.evalAt (lineIndex 1 n) y) (CircleValue.exactBase_eq ρ (strictHom u))).trans ?_
  exact CircleValue.theoryOfHom_evalAt _ _ _

variable {π' : pointDiagram ⟶ model C}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π')

/-- The value at the triangle on the top of the cap. -/
abbrev topValue (s : directionSimplices _⦋0⦌) : K ⟶ (total (decalage B) 1).obj (op ⦋2⦌) :=
  LF.lineValue π ρ (CircleValue.topTriangle s)

include hu in
/-- **The sides of the value at the triangle.** When the edges at the ends of a slab are the values
at the curve standing still at the start of the arc and at the arc, the value at the triangle lies
over the rows, its outer vertices are one point, the edge standing still is degenerate there and
the other is the long side of the value. -/
theorem exists_topValue_sides (s : directionSimplices _⦋0⦌) {c : CubeCells B 1 K}
    (h₀ : c.endEdge 0 = LF.exactValue π ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
      (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        ((arcCurve (𝟙 curves)).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s))))))
    (h₁ : c.endEdge 1 = LF.exactValue π ρ
      ((arcCurve (𝟙 curves)).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))) :
    ∃ (x : K ⟶ ((rowCells B).obj ((1 : ℕ) : SegalGamma)).obj
        (op (Codiagonal.lineFunctor.obj ⦋2⦌)))
      (q : K ⟶ (total (decalage B) 1).obj (op ⦋0⦌)),
      LF.topValue π ρ s ≫ ((proj B).app ((1 : ℕ) : SegalGamma)).app
          (op (Codiagonal.lineFunctor.obj ⦋2⦌)) =
        x ≫ ((Codiagonal.baseUnit (rowCells B)).app ((1 : ℕ) : SegalGamma)).app
          (op (Codiagonal.lineFunctor.obj ⦋2⦌)) ∧
      LF.topValue π ρ s ≫ (total _ 1).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op = q ∧
      LF.topValue π ρ s ≫ (total _ 1).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op = q ∧
      c.endEdge 0 = q ≫ (total _ 1).map (SimplexCategory.σ (0 : Fin 1)).op ∧
      c.endEdge 1 = LF.topValue π ρ s ≫
        (total _ 1).map (SimplexCategory.δ (1 : Fin 3)).op := by
  obtain ⟨x, hx⟩ := LF.lineValue_proj π ρ (CircleValue.topTriangle s)
  let t := topCut.app (op ⦋0⦌) (cornerSquare s)
  let κ := (arcCurve (𝟙 curves)).app (op ⦋0⦌) t
  refine ⟨x, LF.lineValue π ρ (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ), hx, ?_, ?_, ?_, ?_⟩
  · refine (LF.lineValue_map π ρ _ _).trans (congrArg (LF.lineValue π ρ) ?_)
    refine Eq.trans ?_ (congrArg (cutsAt _) (CircleValue.cutsAt_topTriangle s))
    exact (congrArg (cutsAt · _) (by decide)).trans (Extension.cutsAt_cutsAt _ _ _).symm
  · refine (LF.lineValue_map π ρ _ _).trans ?_
    have e : cutsAt (F := curves) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (CircleValue.topTriangle s) =
        cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ := by
      refine Eq.trans ?_ (congrArg (cutsAt _) (CircleValue.cutsAt_topTriangle s))
      exact (congrArg (cutsAt · _) (by decide)).trans (Extension.cutsAt_cutsAt _ _ _).symm
    rw [e]
    obtain ⟨z₀, hz₀⟩ := CircleValue.exists_emptyLines_end t 0
    obtain ⟨z₁, hz₁⟩ := CircleValue.exists_emptyLines_end t 1
    obtain ⟨e', he'⟩ := LF.exists_joinCells_point
    have h := CircleValue.exactLifts_evalAt_empty ρ LF.joinCells LF.joinCells_head
      LF.joinCells_tail he' ((CircleValue.emptyLines_strictHom hu).trans
        (Category.assoc _ _ _).symm) LF.base z₁ z₀
    rw [hz₀, hz₁] at h
    exact congrArg (π ≫ ·) h
  · exact h₀.trans (LF.lineValue_map π ρ _ _).symm
  · refine h₁.trans (Eq.trans ?_ (LF.lineValue_map π ρ _ _).symm)
    exact congrArg (LF.lineValue π ρ) (CircleValue.cutsAt_topTriangle s).symm

/-- **The value at the triangle is the top of the cap.** Read through a map to the first row of a
family it is, at a parameter, the triangle on the top of the boundary of the cap of a theory
without critical points over the theory of curves of the lifts there. -/
theorem boundaryTop_topValue (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (f : Codiagonal.obj (decalage B) ⟶
      CosliceTwo.familyObj T ⋙ (Functor.whiskeringLeft _ _ _).obj rowPlace.op)
    (s : directionSimplices _⦋0⦌) (t₀ : K _⦋0⦌)
    {g₂ : planeRegular.toDiagram ⟶ model (CosliceTwo.familyObj T)}
    (hcut₂ : planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
      strictHom ((π ≫ exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫
        hoFiber.ι _ _ ≫ Colour.rowTheories f).app (op ⦋0⦌) t₀)) :
    boundaryTop ((Canon.mapSpace.precomp (planeCapBoundary s)
        (model (CosliceTwo.familyObj T))).app (op ⦋0⦌) (Canon.mapSpace.ofHom g₂)) =
      mapPoint (HigherCat.Bridge.cellsMap 1
          ((Extension.toModel (CosliceTwo.familyObj T)).app ((1 : ℕ) : SegalGamma)))
        (Colour.totalPointAt (T := T) (r := 1) (n := 2)
          (LF.topValue π ρ s ≫ CosliceTwo.rowMap T 1 f ⦋2⦌) t₀) := by
  let L := CosliceTwo.familyObj T
  let d := Index.mk 1 (cellIndex 2 0)
  let w := π ≫ exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail ≫
    hoFiber.ι _ _ ≫ Colour.rowTheories f
  have h₁ : ((strictHom (w.app (op ⦋0⦌) t₀)).app d).app (op ⦋0⦌) (topArcs s) =
      (lift (SSet.const (topArcs s)) (𝟙 K) ≫ (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
        (familyTheory w)).app d).app (op ⦋0⦌) t₀ := by
    rw [← CircleValue.strictHom_familyTheory_point t₀ w]
    change ((strictHom (familyTheory w)).app d).app (op ⦋0⦌)
        (((CircleValue.familyPoint t₀ _).app d).app (op ⦋0⦌) _) = _
    refine congrArg (((strictHom (familyTheory w)).app d).app (op ⦋0⦌)) ?_
    refine (Colour.lift_app_vertex _ _ _).trans (Eq.trans ?_ (Colour.lift_app_vertex _ _ _).symm)
    exact congrArg₂ Prod.mk (SSet.const_app_vertex _ _).symm (SSet.const_app_vertex t₀ _)
  refine (boundaryTop_eq_topArcs hcut₂ s).trans (h₁.trans ?_)
  rw [CircleValue.strictHom_exactLifts_rowTheories_comp ρ LF.joinCells LF.joinCells_head
    LF.joinCells_tail f π d, ← CircleValue.map_rowLine_topTriangle s,
    ← CircleValue.exactLifts_evalAt_map ρ LF.joinCells LF.joinCells_head LF.joinCells_tail
      (rowLine 1 2) (CircleValue.topTriangle s)]
  refine (congrArg (fun v ↦ ((π ≫ v).app (op ⦋0⦌)) t₀) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _)
        (CircleValue.rowDegeneracy_rowLine L f 2)))))).trans ?_
  have hid : (L.obj (1 : ℕ)).map (Colour.pairCell 2 0).op =
      𝟙 ((L.obj (1 : ℕ)).obj (op (pairIndex ⦋2⦌ ⦋0⦌))) := (L.obj (1 : ℕ)).map_id _
  refine (congrArg (fun v ↦ ((π ≫ (_ ≫ (_ ≫ v) ≫ _)).app (op ⦋0⦌)) t₀) hid).trans ?_
  rfl

end LiftFamily

end FusionFieldTheory
