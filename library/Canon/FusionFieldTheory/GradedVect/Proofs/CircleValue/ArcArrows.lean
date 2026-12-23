/-
The values on the closed arcs as arrows of pinned rows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.EmptyCollapse
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.IdleSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedFibre

/-!
# The closed arcs as arrows of pinned rows

Closed arcs are curves over an interval with ends without points, whose grids may move. In a
diagram `F` under the curves which sends the curves without points of a line to one point from the
level at no labels they have constant ends. So shifted cells over `F` whose outer faces are the
rows of a theory of curves that is a point on empty curves give arrows of pinned rows from the
values of the theory on the closed arcs, pinned at that point, into one pinned row.

## Main definitions

* `FusionFieldTheory.CircleValue.arcCurve`: the closed arcs in the diagram.

## Main results

* `FusionFieldTheory.CircleValue.exists_arcArrows`: the arrows of the closed arcs.
* `FusionFieldTheory.CircleValue.emptyLine_of_constant`, `emptyLines_strictHom`: so diagrams
  such as the collapsed curves will do.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge (pinned pinnedι vertexApp)
open CobordismLow
open CobordismLow.Local (model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (joinIndex joinRight lineIndex lineMap)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.CircleValue

set_option backward.isDefEq.respectTransparency false

variable {F : Local.Diagram 1} (q : curves ⟶ F)

/-- The closed arcs as curves over an interval, in the diagram. -/
def arcCurve : (closedArcs : SSet.{0}) ⟶ F.obj (lineIndex 1 ⦋1⦌) :=
  closedArcs.ι ≫ curves.map (rowBack 1 1) ≫ q.app _

/-- Read as rows they are the images of the arcs. -/
theorem arcCurve_rowLine :
    arcCurve q ≫ F.map (rowLine 1 1) = closedArcs.ι ≫ q.app _ := by
  rw [arcCurve, Category.assoc, Category.assoc, ← q.naturality, ← Category.assoc (curves.map _),
    ← curves.map_comp, rowBack_rowLine, curves.map_id]
  exact congrArg (closedArcs.ι ≫ ·) (Category.id_comp _)

/-- A line is the row at an end of the row over an interval. -/
theorem lineMap_rowBack (i : Fin 2) :
    rowBack 1 1 ≫ lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) =
      forgetLast.map (RotationSphere.endVertex i) ≫ rowBack 1 0 := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun r ↦ ?_))
  fin_cases r
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ by fin_cases k; rfl))

variable (ζ : (F.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌)
  (hq : ∀ {T : SSet.{0}}
    (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))),
    k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ q.app _ =
      SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ))

/-- The ends of the closed arcs, among the curves without points. -/
def arcEnd (i : Fin 2) : (closedArcs : SSet.{0}) ⟶
    emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0)) :=
  SSet.Subcomplex.lift
    (closedArcs.ι ≫ (forgetLast ⋙ curves).map (RotationSphere.endVertex i)) fun L ↦ by
      rintro _ ⟨z, rfl⟩
      exact z.2 i

include hq in
/-- **The ends of the closed arcs are one point.** -/
theorem arcCurve_end (i : Fin 2) :
    arcCurve q ≫ F.map (lineMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
      SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ) := by
  rw [← hq (arcEnd i), arcCurve, Category.assoc, Category.assoc, ← q.naturality,
    ← Category.assoc (curves.map _), ← curves.map_comp, lineMap_rowBack, curves.map_comp,
    Category.assoc]
  exact (Category.assoc _ _ _).symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {π : pointDiagram ⟶ model C}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)

include hu in
/-- The strict values at the ends of the closed arcs are the point. -/
theorem arc_endVertex_value (i : Fin 2) :
    (closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0))) ≫
        vertexApp (diagramCells (model C)) (op ⦋1⦌) (op ⦋0⦌) i =
      SSet.const (pointCell π 0 0) := by
  change (closedArcs.ι ≫ _) ≫ (model C).map (RotationSphere.endVertex i) = _
  rw [Category.assoc, ← (strictHom u).naturality]
  change arcEnd i ≫ (emptyCurves.ι ≫ strictHom u).app _ = _
  rw [hu, NatTrans.comp_app, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (arcEnd i ≫ (toPoint emptyCurves.toDiagram).app _)
      (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌))]
  exact SSet.const_comp _ _

include hu hq in
/-- **The arrows of the closed arcs.** Shifted cells over `F` with first column at `z` and outer
faces the rows of `φ`, a theory under that of `u`, give arrows from the values of `u` on the
closed arcs, with the point as pins of their ends, into one pinned row `d`. -/
theorem exists_arcArrows (hC : IsSymmetricMonoidalComplete C)
    (W : joinIndex ⋙ F ⟶ Codiagonal.onLevels Codiagonal.shiftLevels ⋙ model C)
    {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶
      Codiagonal.onLevels Codiagonal.colLevels ⋙ model C}
    (hW : W ≫ headRestrict (model C) = pointFrom _ ≫ z) {φ : forgetLast ⋙ F ⟶ model C}
    (hWt : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight F ≫ φ)
    (hφ : Functor.whiskerLeft forgetLast q ≫ φ = strictHom u) :
    ∃ (d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌)
      (Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d)
      (γ : Δ[1] ⟶ (diagramCells (model C) _⦋1⦌) _⦋0⦌)
      (G : Δ[1] ⊗ (closedArcs : SSet.{0}) ⟶ (diagramCells (model C) _⦋2⦌) _⦋0⦌)
      (H : Δ[1] ⊗ (closedArcs : SSet.{0}) ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌),
      (Φ ≫ hoPullback.snd _ _) ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)) ∧
      (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
        SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)) ∧
      (((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌)).app _ d =
        (shiftedValue W 1 0 0).app (op ⦋0⦌)
          ((F.map (lineMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌)
            ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)) ∧
      Φ ≫ hoPullback.fst _ _ ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) =
        edgeSquare W (arcCurve q) ∧
      Φ ≫ hoPullback.path _ _ = MonoidalClosed.curry (lift H (SSet.const d)) ∧
      H ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        G ≫ sideFace (model C) 1 1 ∧
      pathSpace.incl _ 0 ≫ G = edgeTriangle W (arcCurve q) ∧
      pathSpace.incl _ 1 ≫ G =
        edgeTriangle W (arcCurve q) ≫ sideFace (model C) 1 0 ≫ firstDegenerate (model C) ∧
      G ≫ sideFace (model C) 1 2 = fst _ _ ≫ γ ∧
      G ≫ sideFace (model C) 1 0 =
        snd _ _ ≫ edgeTriangle W (arcCurve q) ≫ sideFace (model C) 1 0 ∧
      H ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2) =
        SSet.const (pinPoint (pointCell π 0 0)) ∧
      ∃ q : ((pinned (diagramCells (model C)) _⦋0⦌) _⦋0⦌) _⦋0⦌,
        SSet.π₀.mk q = SSet.π₀.mk (pinPoint (pointCell π 0 0)) ∧
        (∀ i : Fin 2, (vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i).app _ d =
          ![q, pinPoint (pointCell π 0 0)] i) ∧
        ∀ i : Fin 2, Φ ≫ hoPullback.fst _ _ ≫
            vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋1⦌) i =
          SSet.const (((pinned (diagramCells (model C)) _⦋0⦌).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ (![q, pinPoint (pointCell π 0 0)] i)) := by
  let p := pinPoint (pointCell π 0 0)
  let P : SSet.{0} := closedArcs
  have hφ' : ∀ d, q.app (forgetLast.obj d) ≫ φ.app d = (strictHom u).app d := fun d ↦
    congrArg (fun t ↦ NatTrans.app t d) hφ
  have hval : (φ.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌)
      ((F.map (rowLine 1 0)).app (op ⦋0⦌) ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)) =
        pointCell π 0 0 := by
    let f := squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    let e : (emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌ :=
      ⟨_, mem_emptyCurves_emptyCurve f⟩
    have he := const_point_inj ((hq (SSet.const e : Δ[0] ⟶ _)).symm.trans (SSet.const_comp _ _))
    rw [he]
    simp only [NatTrans.comp_app_apply]
    rw [← NatTrans.comp_app_apply (q.app _) (F.map (rowLine 1 0)), ← q.naturality,
      NatTrans.comp_app_apply]
    have hy : ∀ x, (curves.map (rowLine 1 0)).app (op ⦋0⦌)
        ((curves.map (rowBack 1 0)).app (op ⦋0⦌) x) = x := fun x ↦ by
      refine (map_app_app (F := curves) _ _ x).trans ?_
      rw [rowBack_rowLine, curves.map_id]
      rfl
    refine (congrArg _ (congrArg _ (hy _))).trans ?_
    exact (congrArg (fun t ↦ t.app (op ⦋0⦌) (emptyCurve f)) (hφ' _)).trans
      (strictValue_emptyCurve hu f)
  have hends : (closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0))) ≫
      squareColumns (diagramCells (model C)) (op ⦋0⦌) =
      SSet.const (X := P) (p, p) ≫
        (((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋0⦌) ⊗ₘ
          ((pinnedι (diagramCells (model C))).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
    rw [comp_lift, arc_endVertex_value hu, arc_endVertex_value hu, SSet.const_comp]
    refine Eq.trans (b := SSet.const (((pointCell π 0 0, pointCell π 0 0) :
      ((diagramCells (model C) _⦋0⦌) _⦋0⦌ ⊗ (diagramCells (model C) _⦋0⦌) _⦋0⦌) _⦋0⦌)))
      (SSet.hom_ext fun _ ↦ rfl) ?_
    exact congrArg SSet.const
      (Prod.ext (mapPoint_pinnedι_pinPoint _).symm (mapPoint_pinnedι_pinPoint _).symm)
  have sC := isPullback_pinned_columns (Y := diagramCells (model C)) (op ⦋0⦌)
  let τ := sC.lift _ (SSet.const (X := P) (p, p)) hends
  have hτc : τ ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) = SSet.const (p, p) :=
    sC.lift_snd _ _ _
  have hv : ∀ i : Fin 2, τ ≫ vertexApp (pinned (diagramCells (model C))) (op ⦋1⦌) (op ⦋0⦌) i =
      SSet.const p := by
    have h₀ := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hτc
    have h₁ := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hτc
    simp only [Category.assoc, lift_fst, lift_snd, SSet.const_comp] at h₀ h₁
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨d, Φ, γ, G, H, hΦ, h⟩ := exists_modelArrows hC W hW hWt (arcCurve q) (fun _ ↦ ζ)
    (arcCurve_end q ζ hq) (fun _ ↦ p)
    (fun _ ↦ (mapPoint_pinnedι_pinPoint _).trans hval.symm) τ
    ((sC.lift_fst _ _ _).trans (by
      rw [← Category.assoc (arcCurve q), arcCurve_rowLine, Category.assoc, hφ'])) hv
  exact ⟨d, Φ, γ, G, H, by rw [hΦ]; exact sC.lift_fst _ _ _, by rw [hΦ]; exact hτc, h⟩

/-- Where the curves without points go to a point, those of a line come from the level at no
labels. -/
theorem emptyLine_of_constant (r : pointLines ⟶ F)
    (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r) {T : SSet.{0}}
    (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))) :
    k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ q.app _ =
      SSet.const ((F.map (emptyLine ⦋0⦌)).app (op ⦋0⦌)
        ((r.app (lineIndex 0 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)) := by
  let m : emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0)) ⟶
      emptyLines.obj (lineIndex 1 ⦋0⦌) :=
    SSet.Subcomplex.lift (emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0)) fun L ↦ by
      rintro _ ⟨x, rfl⟩
      exact (Rotation.emptyPart (frameType 1 1)).mem_app (rowBack 1 0) x.2
  have hm : m ≫ (Rotation.emptyPart (frameType 1 1)).ι.app (lineIndex 1 ⦋0⦌) =
      emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) :=
    SSet.Subcomplex.lift_ι _ _
  have h := congrArg (fun t ↦ k ≫ m ≫ NatTrans.app t (lineIndex 1 ⦋0⦌)) hr
  simp only [NatTrans.comp_app] at h
  rw [← Category.assoc (emptyCurves.ι.app _), ← hm, Category.assoc, h, ← Category.assoc,
    ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      ((k ≫ m) ≫ (toPointLines emptyLines).app _)
      (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌)), SSet.const_comp]
  refine congrArg SSet.const ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (r.naturality (emptyLine ⦋0⦌)) (op ⦋0⦌))
    HigherCat.pointVertex

/-- The point over two directions from that over one. -/
def forgetPoint : forgetLast ⋙ pointLines ⟶ pointDiagram where
  app _ := 𝟙 _

include hu in
/-- A theory which is a point on empty curves is one on the empty curves of one direction. -/
theorem emptyLines_strictHom :
    Functor.whiskerLeft forgetLast (Rotation.emptyPart (frameType 1 1)).ι ≫ strictHom u =
      Functor.whiskerLeft forgetLast (toPointLines emptyLines) ≫ forgetPoint ≫ π := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  let l : emptyLines.obj (forgetLast.obj d) ⟶ emptyCurves.toDiagram.obj d :=
    SSet.Subcomplex.lift ((Rotation.emptyPart (frameType 1 1)).ι.app (forgetLast.obj d)) fun L ↦ by
      rintro _ ⟨x, rfl⟩
      exact x.2
  have hl : l ≫ emptyCurves.ι.app d =
      (Rotation.emptyPart (frameType 1 1)).ι.app (forgetLast.obj d) :=
    SSet.Subcomplex.lift_ι _ _
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [← hl, Category.assoc, ← NatTrans.comp_app, hu, NatTrans.comp_app, ← Category.assoc]
  rw [← Category.assoc ((toPointLines emptyLines).app _)]
  exact congrArg (· ≫ π.app d) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end FusionFieldTheory.CircleValue
