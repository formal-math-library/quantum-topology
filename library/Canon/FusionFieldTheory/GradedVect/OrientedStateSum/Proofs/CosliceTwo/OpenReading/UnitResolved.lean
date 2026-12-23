/-
The cells of the décalages with their new first vertex at the unit and the other vertices strict.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedMaps

/-!
# Cells starting at the unit

The paths of a cell of a décalage join its new first vertex to the unit and the other vertices to
those of its row.  So a point, a horizontal edge and, along the chains, a vertical edge of the
décalages are cells resolved at a unit and at vertices of their rows, compatibly with the
operators between them.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.unitResolved`, `unitTriangles`: the resolved cells at a unit.
* `FusionFieldTheory.CosliceTwo.unitPointCell`, `unitEdgeCell`, `unitSquareCell`: the cells of the décalages.
* `FusionFieldTheory.CosliceTwo.unitEdgeCell_face`, `unitEdgeCell_last`, `atChain_unitSquareCell`: their ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (colLevels rowLevels shiftLevels pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Chains

variable {F G G' G'' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {v : ∀ q, (q.unop 1 ⟶ ⦋1⦌) → (F.obj q ⟶ G.obj q)}
  (hv : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌),
    F.map u ≫ v q' (u.unop 1 ≫ c) = v q c ≫ G.map u)

/-- A map given chain by chain which is one map at every chain is that map. -/
theorem chainsDesc_comp_snd {k : G ⟶ G'} {r : F ⟶ G'} (h : ∀ q c, v q c ≫ k.app q = r.app q) :
    chainsDesc v hv ≫ k = snd _ F ≫ r :=
  NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h q z.1) l) z.2)

end Chains

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The cells of the first row at a place, over the grids. -/
abbrev placeRows (p : Fin 2 → SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridPower Z ⋙ rowsConstant ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (evaluation _ _).obj (op p)

/-- A cell of a décalage lies over its row. -/
abbrev placeProj (p : Fin 2 → SimplexCategory) : gridDecalage Z m p ⟶ placeRows Z m p :=
  Functor.whiskerLeft (gridPower Z) (Functor.whiskerRight decalageProjNat
    ((evaluation _ _).obj (m : SegalGamma) ⋙ (evaluation _ _).obj (op p)))

/-- A move of the place, on the rows. -/
abbrev placeRowsMove {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    placeRows Z m p ⟶ placeRows Z m p' :=
  Functor.whiskerLeft (gridPower Z ⋙ rowsConstant ⋙ (evaluation _ _).obj (m : SegalGamma))
    ((evaluation _ _).map g.op)

/-- The projection moves with the place. -/
theorem gridDecalageMove_placeProj {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridDecalageMove Z m g ≫ placeProj Z m p' = placeProj Z m p ≫ placeRowsMove Z m g :=
  NatTrans.ext (funext fun q ↦
    ((decalageProjNat.app ((gridPower Z).obj q)).app (m : SegalGamma)).naturality g.op)

/-- A vertex of a cell of the rows. -/
def rowsVertex {p : Fin 2 → SimplexCategory} (h : pairIndex ⦋0⦌ ⦋0⦌ ⟶ rowLevels.obj p) :
    placeRows Z m p ⟶ stepCells Z m ⦋0⦌ where
  app q := (((gridPower Z).obj q).obj (m : SegalGamma)).map h.op ≫ (vertexCell Z m).app q
  naturality q q' u := by
    let t := ((gridPower Z).map u).app (m : SegalGamma)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (t.naturality h.op).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((vertexCell Z m).naturality u)).trans
        (Category.assoc _ _ _).symm)))

/-- A vertex of the rows is at the end of the paths. -/
theorem legsPath_end_tail {p : Fin 2 → SimplexCategory} (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p) :
    legsPath Z m p ≫ Canon.pathDiagram.eval _ 1 ≫ tailVertex Z m g =
      placeProj Z m p ≫ rowsVertex Z m (g ≫ Codiagonal.rowCollapse.app p) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (tailVertex Z m g).app q)
    (hoPullback.condition₁ _ _).symm)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (CartesianMonoidalCategory.tensorHom_fst _ _)).trans
      (Category.assoc _ _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans
    (congrArg₂ (· ≫ ·) (Category.comp_id _).symm ?_)
  refine (congrArg (· ≫ _) (cellsMap_app _ m Codiagonal.rowCollapse p)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((((gridPower Z).obj q).obj (m : SegalGamma)).map_comp _ _).symm

/-- The unit under a cell of a décalage. -/
def headUnit (p : Fin 2 → SimplexCategory) : gridDecalage Z m p ⟶ stepCells Z 0 ⦋0⦌ where
  app q := hoPullback.snd ((Codiagonal.decalageLeg ((gridPower Z).obj q)).app
      ((m : SegalGamma), op p)) ((Codiagonal.unitLeg ((gridPower Z).obj q)).app _) ≫
    snd _ _ ≫ unitVertex Z q
  naturality q q' u := by
    let t : (gridPower Z).obj q ⟶ (gridPower Z).obj q' := (gridPower Z).map u
    let w : pairIndex ⦋0⦌ ⦋0⦌ ⟶ Codiagonal.pointIndex :=
      fun i ↦ SimplexCategory.const _ (Codiagonal.pointIndex i) (Fin.last _)
    have hu : (t.app (0 : ℕ)).app (op Codiagonal.pointIndex) ≫ unitVertex Z q' =
        unitVertex Z q ≫ (stepCells Z 0 ⦋0⦌).map u :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((t.app (0 : ℕ)).naturality w.op).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((vertexCell Z 0).naturality u)).trans
          (Category.assoc _ _ _).symm)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_snd _ _ _
      (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf t) _)
      (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf t) _))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.tensorHom_snd _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hu).trans (Category.assoc _ _ _).symm)))

/-- The unit of a moved cell. -/
theorem gridDecalageMove_headUnit {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridDecalageMove Z m g ≫ headUnit Z m p' = headUnit Z m p := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let C := (gridPower Z).obj q
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((hoPullbackFunctor.snd (Codiagonal.decalageLeg C) (Codiagonal.unitLeg C)).naturality
      (CobordismLow.Local.vertexIndex m g))).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (CartesianMonoidalCategory.tensorHom_snd _ _).trans (Category.comp_id _)

/-- **The new first vertex ends at the unit.** -/
theorem legsPath_end_head {p : Fin 2 → SimplexCategory}
    (g : pairIndex ⦋0⦌ ⦋0⦌ ⟶ colLevels.obj p) :
    legsPath Z m p ≫ Canon.pathDiagram.eval _ 1 ≫ headVertex Z m g =
      headUnit Z m p ≫ stepsUnit Z m ⦋0⦌ := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (headVertex Z m g).app q)
    (hoPullback.condition₁ _ _).symm)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (CartesianMonoidalCategory.tensorHom_snd _ _)).trans ((Category.assoc _ _ _).trans
      (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
  let C := (gridPower Z).obj q
  let w : pairIndex ⦋0⦌ ⦋0⦌ ⟶ Codiagonal.pointIndex :=
    fun i ↦ SimplexCategory.const _ (Codiagonal.pointIndex i) (Fin.last _)
  have hnat := (C.map (SegalGamma.unitHom (m : ℕ))).naturality w.op
  have hv : (C.map (SegalGamma.unitHom (m : ℕ))).app (op (pairIndex ⦋0⦌ ⦋0⦌)) ≫
      (vertexCell Z m).app q = (vertexCell Z 0).app q ≫ (stepsUnit Z m ⦋0⦌).app q :=
    label_gridCellValue Z (SegalGamma.unitHom (m : ℕ)) _ _
  refine Eq.trans ?_ (Category.assoc ((C.obj (0 : ℕ)).map w.op) _ _).symm
  refine Eq.trans ?_ (congrArg ((C.obj (0 : ℕ)).map w.op ≫ ·) hv)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ (vertexCell Z m).app q) ?_)
    (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ hnat.symm)
  refine congrArg (_ ≫ ·) ((((C.obj (m : SegalGamma))).map_comp _ _).symm.trans
    (congrArg (C.obj (m : SegalGamma)).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The ends of a cell starting at a unit. -/
abbrev unitPair : stepCells Z 0 ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ ⟶
    stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ :=
  stepsUnit Z m ⦋0⦌ ⊗ₘ 𝟙 _

/-- The vertices of two steps starting at a unit. -/
abbrev unitTriple : stepCells Z 0 ⦋0⦌ ⊗ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌) ⟶
    stepCells Z m ⦋0⦌ ⊗ (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌) :=
  stepsUnit Z m ⦋0⦌ ⊗ₘ 𝟙 _

/-- **The steps resolved at a unit.** -/
abbrev unitResolved : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (stepEnds Z m) (unitPair Z m)

/-- The strict end of a step resolved at a unit. -/
abbrev unitTail : unitResolved Z m ⟶ stepCells Z m ⦋0⦌ :=
  hoPullbackFunctor.snd _ _ ≫ snd _ _

/-- **Two steps resolved at a unit.** -/
abbrev unitTriangles : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (stepVertices Z m) (unitTriple Z m)

/-- The strict vertices of two steps resolved at a unit. -/
abbrev unitTails : unitTriangles Z m ⟶ stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ :=
  hoPullbackFunctor.snd _ _ ≫ snd _ _

/-- Forgetting that the start is a unit. -/
def unitToResolved : unitResolved Z m ⟶ resolved (stepEnds Z m) :=
  hoPullbackFunctor.map (𝟙 _) (unitPair Z m) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl

/-- The end of a forgotten step. -/
theorem unitToResolved_image :
    unitToResolved Z m ≫ resolvedImage _ = hoPullbackFunctor.snd _ _ ≫ unitPair Z m :=
  hoPullbackMap_snd ..

/-- Forgetting that the start of two steps is a unit. -/
def unitToTriangles : unitTriangles Z m ⟶ resolved (stepVertices Z m) :=
  hoPullbackFunctor.map (𝟙 _) (unitTriple Z m) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl

/-- The face of two steps at an end of the edge. -/
def faceIndex (e : Fin 2) : Fin 3 :=
  match e with
  | 0 => 2
  | 1 => 1

/-- The faces at the ends of the edge keep the start. -/
theorem δ_faceIndex (e : Fin 2) :
    SimplexCategory.δ (faceIndex e) = shiftUp.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) := by
  fin_cases e <;>
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))

/-- A vertex of the edge of two steps. -/
def edgeTail (e : Fin 2) :
    stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ ⟶ stepCells Z m ⦋0⦌ :=
  match e with
  | 0 => fst _ _
  | 1 => snd _ _

/-- **The faces keeping the start.** -/
def unitFace (e : Fin 2) : unitTriangles Z m ⟶ unitResolved Z m :=
  hoPullbackFunctor.map (stepMove Z m (SimplexCategory.δ (faceIndex e))) (𝟙 _ ⊗ₘ edgeTail Z m e)
    (faceEnds Z m (faceIndex e)) (stepVertices_faceEnds Z m (faceIndex e))
    (by fin_cases e <;> refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
      simp [faceIndex, faceEnds, edgeTail])

/-- The strict vertex of a face. -/
theorem unitFace_tail (e : Fin 2) :
    unitFace Z m e ≫ unitTail Z m = unitTails Z m ≫ edgeTail Z m e := by
  have h : unitFace Z m e ≫ hoPullbackFunctor.snd _ _ =
      hoPullbackFunctor.snd _ _ ≫ (𝟙 _ ⊗ₘ edgeTail Z m e) :=
    hoPullbackMap_snd ..
  rw [← Category.assoc, h, Category.assoc, CartesianMonoidalCategory.tensorHom_snd, Category.assoc]

/-- The face off the start. -/
def unitLastFace : unitTriangles Z m ⟶ resolved (stepEnds Z m) :=
  unitToTriangles Z m ≫ resolvedFace Z m 0

/-- The strict vertices of the face off the start. -/
theorem unitLastFace_image :
    unitLastFace Z m ≫ resolvedImage _ = unitTails Z m := by
  have h : unitToTriangles Z m ≫ resolvedImage _ = hoPullbackFunctor.snd _ _ ≫ unitTriple Z m :=
    hoPullbackMap_snd ..
  rw [unitLastFace, Category.assoc, resolvedFace, resolvedMap_image, ← Category.assoc, h,
    Category.assoc, show faceEnds Z m 0 = snd _ _ from rfl,
    CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]

/-- The vertex of the row of a point. -/
abbrev pointTail : placeRows Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋0⦌ :=
  rowsVertex Z m (𝟙 _ ≫ Codiagonal.rowCollapse.app (sidePlace ⦋0⦌))

/-- The vertices of a point end at the unit and at its row. -/
theorem legsPath_end_pointLegEnds :
    legsPath Z m _ ≫ Canon.pathDiagram.eval _ 1 ≫ pointLegEnds Z m =
      lift (headUnit Z m _) (placeProj Z m _ ≫ pointTail Z m) ≫ unitPair Z m := by
  rw [CartesianMonoidalCategory.lift_map, Category.comp_id, pointLegEnds,
    ← legsPath_end_tail Z m, ← legsPath_end_head Z m (headPlace ⦋0⦌)]
  simp only [CartesianMonoidalCategory.comp_lift]

/-- **A point of the décalages at a unit.** -/
def unitPointCell : gridDecalage Z m (sidePlace ⦋0⦌) ⟶ unitResolved Z m :=
  hoPullbackMk (pointValue Z m) (lift (headUnit Z m _) (placeProj Z m _ ≫ pointTail Z m))
    (legsPath Z m _ ≫ Functor.whiskerRight (pointLegEnds Z m) (ihom Δ[1]))
    (by rw [Category.assoc, whiskerRight_eval, pointValue_ends])
    (by rw [Category.assoc, whiskerRight_eval, legsPath_end_pointLegEnds])

/-- The strict end of a point. -/
theorem unitPointCell_tail :
    unitPointCell Z m ≫ unitTail Z m = placeProj Z m _ ≫ pointTail Z m := by
  rw [← Category.assoc, unitPointCell, hoPullbackMk_snd, CartesianMonoidalCategory.lift_snd]

/-- Forgetting the unit gives the resolved point. -/
theorem unitPointCell_toResolved : unitPointCell Z m ≫ unitToResolved Z m = pointResolved Z m := by
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, unitToResolved, hoPullbackFunctor.map_fst, Category.comp_id, unitPointCell,
      pointResolved, hoPullbackMk_fst, hoPullbackMk_fst]
  · rw [Category.assoc, unitToResolved_image, ← Category.assoc, unitPointCell, pointResolved_image,
      hoPullbackMk_snd, legsPath_end_pointLegEnds]
  · rw [Category.assoc, show unitToResolved Z m ≫ hoPullbackPaths (stepEnds Z m) (𝟙 _) =
      hoPullbackPaths (stepEnds Z m) (unitPair Z m) ≫ Functor.whiskerRight (𝟙 _) (ihom Δ[1]) from
      hoPullbackMap_paths .., Functor.whiskerRight_id',
      Category.comp_id, unitPointCell, pointResolved, hoPullbackMk_path, hoPullbackMk_path]

/-- A vertex of the row of a horizontal edge. -/
abbrev edgeRowEnd (e : Fin 2) : placeRows Z m edgeShape ⟶ stepCells Z m ⦋0⦌ :=
  placeRowsMove Z m (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)) ≫ pointTail Z m

/-- The vertices of an edge end at the unit and at those of its row. -/
theorem legsPath_end_edgeVertices :
    legsPath Z m edgeShape ≫ Canon.pathDiagram.eval _ 1 ≫ edgeVertices Z m =
      lift (headUnit Z m _) (placeProj Z m _ ≫ lift (edgeRowEnd Z m 0) (edgeRowEnd Z m 1)) ≫
        unitTriple Z m := by
  have h : ∀ e : Fin 2, placeProj Z m edgeShape ≫ edgeRowEnd Z m e =
      legsPath Z m edgeShape ≫ Canon.pathDiagram.eval _ 1 ≫
        tailVertex Z m (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌)) := fun e ↦ by
    rw [← Category.assoc, ← gridDecalageMove_placeProj, Category.assoc,
      ← legsPath_end_tail Z m, ← Category.assoc, gridDecalageMove_legsPath, Category.assoc,
      ← Category.assoc (Functor.whiskerRight _ _), whiskerRight_eval, Category.assoc,
      gridLegsMove_tailVertex, Category.id_comp]
  rw [CartesianMonoidalCategory.lift_map, Category.comp_id, edgeVertices,
    CartesianMonoidalCategory.comp_lift (placeProj Z m edgeShape), h 0, h 1,
    ← legsPath_end_head Z m (headPlace ⦋1⦌)]
  simp only [CartesianMonoidalCategory.comp_lift]

/-- **A horizontal edge at a unit.** -/
def unitEdgeCell : gridDecalage Z m edgeShape ⟶ unitTriangles Z m :=
  hoPullbackMk (edgeCell Z m)
    (lift (headUnit Z m _) (placeProj Z m _ ≫ lift (edgeRowEnd Z m 0) (edgeRowEnd Z m 1)))
    (legsPath Z m _ ≫ Functor.whiskerRight (edgeVertices Z m) (ihom Δ[1]))
    (by rw [Category.assoc, whiskerRight_eval, edgeCell_vertices])
    (by rw [Category.assoc, whiskerRight_eval, legsPath_end_edgeVertices])

/-- The strict vertices of an edge. -/
theorem unitEdgeCell_tails :
    unitEdgeCell Z m ≫ unitTails Z m =
      placeProj Z m _ ≫ lift (edgeRowEnd Z m 0) (edgeRowEnd Z m 1) := by
  rw [← Category.assoc, unitEdgeCell, hoPullbackMk_snd, CartesianMonoidalCategory.lift_snd]

/-- **The ends of an edge at a unit** are its points at a unit. -/
theorem unitEdgeCell_face (e : Fin 2) :
    unitEdgeCell Z m ≫ unitFace Z m e = edgeEnd Z m e ≫ unitPointCell Z m := by
  have hk := gridLegsMove_pointEnds Z m e (faceIndex e) (δ_faceIndex e)
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, unitFace, hoPullbackFunctor.map_fst, ← Category.assoc,
      unitEdgeCell, unitPointCell, hoPullbackMk_fst, hoPullbackMk_fst,
      edgeEnd_pointValue Z m e (faceIndex e) (δ_faceIndex e)]
  · rw [Category.assoc, Category.assoc, show unitFace Z m e ≫ hoPullbackFunctor.snd _ _ =
      hoPullbackFunctor.snd _ _ ≫ (𝟙 _ ⊗ₘ edgeTail Z m e) from
      hoPullbackMap_snd .., ← Category.assoc, unitEdgeCell, unitPointCell,
      hoPullbackMk_snd, hoPullbackMk_snd, CartesianMonoidalCategory.lift_map, Category.comp_id,
      CartesianMonoidalCategory.comp_lift (edgeEnd Z m e), gridDecalageMove_headUnit,
      ← Category.assoc (edgeEnd Z m e) (placeProj Z m _), gridDecalageMove_placeProj,
      Category.assoc, Category.assoc]
    fin_cases e <;> simp [edgeTail]
  · have hp : unitFace Z m e ≫ hoPullbackPaths (stepEnds Z m) (unitPair Z m) =
        hoPullbackPaths (stepVertices Z m) (unitTriple Z m) ≫
          Functor.whiskerRight (faceEnds Z m (faceIndex e)) (ihom Δ[1]) :=
      hoPullbackMap_paths ..
    rw [Category.assoc, Category.assoc, hp, ← Category.assoc, unitEdgeCell, unitPointCell,
      hoPullbackMk_path, hoPullbackMk_path, ← Category.assoc (edgeEnd Z m e),
      gridDecalageMove_legsPath, Category.assoc, Category.assoc, ← Functor.whiskerRight_comp,
      ← Functor.whiskerRight_comp, hk]

/-- Forgetting the unit gives the resolved edge. -/
theorem unitEdgeCell_toTriangles : unitEdgeCell Z m ≫ unitToTriangles Z m = edgeResolved Z m := by
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, unitToTriangles, hoPullbackFunctor.map_fst, Category.comp_id, unitEdgeCell,
      edgeResolved, hoPullbackMk_fst, hoPullbackMk_fst]
  · rw [Category.assoc, show unitToTriangles Z m ≫ resolvedImage _ =
      hoPullbackFunctor.snd _ _ ≫ unitTriple Z m from
      hoPullbackMap_snd .., ← Category.assoc, unitEdgeCell,
      edgeResolved, hoPullbackMk_snd, hoPullbackMk_snd, legsPath_end_edgeVertices]
  · rw [Category.assoc, show unitToTriangles Z m ≫ hoPullbackPaths (stepVertices Z m) (𝟙 _) =
      hoPullbackPaths (stepVertices Z m) (unitTriple Z m) ≫
        Functor.whiskerRight (𝟙 _) (ihom Δ[1]) from
      hoPullbackMap_paths .., Functor.whiskerRight_id',
      Category.comp_id, unitEdgeCell, edgeResolved, hoPullbackMk_path, hoPullbackMk_path]

/-- **The last face of an edge at a unit is the start of its path**, resolved at the end. -/
theorem unitEdgeCell_last :
    unitEdgeCell Z m ≫ unitLastFace Z m = edgePath Z m ≫ resolvePath (stepEnds Z m) := by
  rw [unitLastFace, ← Category.assoc, unitEdgeCell_toTriangles, edgeResolved_last]

/-- The end of a vertical edge. -/
abbrev sideEnd (e : Fin 2) :
    gridDecalage Z m (sidePlace ⦋1⦌) ⟶ gridDecalage Z m (sidePlace ⦋0⦌) :=
  gridDecalageMove Z m (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))

/-- At a constant chain the paths of the squares are those of that end of the edge. -/
theorem endPath_const (e : Fin 2) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    endPath Z m q (SimplexCategory.const (q.unop 1) ⦋1⦌ e) =
      (sideEnd Z m e ≫ legsPath Z m _ ≫
        Functor.whiskerRight (pointLegEnds Z m) (ihom Δ[1])).app q := by
  let g := pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)
  have hs : ∀ {p : Fin 2 → SimplexCategory} (h : pairIndex ⦋0⦌ ⦋0⦌ ⟶ p) (c : q.unop 1 ⟶ p 1),
      sideChain (pairIndex ⦋0⦌ ⦋0⦌) q.unop (SimplexCategory.const (q.unop 1) ⦋0⦌ 0) ≫
          (appendZeroFunctor 2 1).map h = sideChain p q.unop c →
      sideCell Z m p q c =
        (((gridPower Z).obj q).obj (m : SegalGamma)).map h.op ≫ (vertexCell Z m).app q :=
    fun h c hc ↦ ((map_vertexCell Z m q h).trans
      (congrArg (gridCellValue Z m · (generalPlace ⦋0⦌ q.unop)) hc)).symm
  have hk : gridLegsMove Z m (p := sidePlace ⦋1⦌) g ≫ pointLegEnds Z m =
      lift (headVertex Z m (headPlace ⦋0⦌ ≫ colLevels.map g)) (tailVertex Z m g) := by
    rw [pointLegEnds, CartesianMonoidalCategory.comp_lift, gridLegsMove_headVertex,
      gridLegsMove_tailVertex, Category.id_comp]
  have a₀ := hs (headPlace ⦋0⦌ ≫ colLevels.map g) (SimplexCategory.const (q.unop 1) ⦋1⦌ e)
    (by funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  have a₁ := hs g (SimplexCategory.const (q.unop 1) ⦋1⦌ e)
    (by funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  have e₁ : pairValue Z m q (SimplexCategory.const (q.unop 1) ⦋1⦌ e) =
      (gridLegsMove Z m (p := sidePlace ⦋1⦌) g ≫ pointLegEnds Z m).app q := by
    rw [hk, pairValue]
    exact (congrArg₂ crossPair a₀ a₁).trans rfl
  rw [← Category.assoc, gridDecalageMove_legsPath, Category.assoc, ← Functor.whiskerRight_comp]
  exact congrArg (fun t ↦ _ ≫ (ihom Δ[1]).map t) e₁

/-- The strict end of a vertical edge at every chain. -/
abbrev sideTail : gridDecalage Z m (sidePlace ⦋1⦌) ⟶ stepCells Z m ⦋0⦌ :=
  sideEnd Z m 0 ≫ placeProj Z m _ ≫ pointTail Z m

/-- The paths of the squares. -/
def squarePath : chainsTimes (gridDecalage Z m (sidePlace ⦋1⦌)) ⟶
    Canon.pathDiagram (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌) :=
  chainsDesc (fun q c ↦ endPath Z m q c) fun u c ↦ map_endPath Z m u c

/-- The paths of the squares start at the ends of the squares. -/
theorem squarePath_start :
    squarePath Z m ≫ Canon.pathDiagram.eval _ 0 = squareValue Z m ≫ stepEnds Z m := by
  exact chainsDesc_comp_eq (fun u c ↦ map_endPath Z m u c)
    (fun u c ↦ map_chainValue Z m (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) u c) _ _ fun q c ↦
    (endPath_eval Z m 0 q c).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.condition₀ _ _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (decalageLeg_pairValue Z m q c)).trans (Category.assoc _ _ _).symm))))

/-- The paths of the squares end off the chain. -/
theorem squarePath_end :
    squarePath Z m ≫ Canon.pathDiagram.eval _ 1 =
      (snd _ _ ≫ lift (headUnit Z m (sidePlace ⦋1⦌)) (sideTail Z m)) ≫ unitPair Z m := by
  have h : sideEnd Z m 0 ≫ legsPath Z m _ ≫ Functor.whiskerRight (pointLegEnds Z m) (ihom Δ[1]) ≫
      Canon.pathDiagram.eval _ 1 =
      lift (headUnit Z m (sidePlace ⦋1⦌)) (sideTail Z m) ≫ unitPair Z m := by
    rw [whiskerRight_eval, legsPath_end_pointLegEnds, ← Category.assoc,
      CartesianMonoidalCategory.comp_lift, gridDecalageMove_headUnit]
  refine Eq.trans (chainsDesc_comp_snd _ (r := lift (headUnit Z m (sidePlace ⦋1⦌)) (sideTail Z m) ≫
    unitPair Z m) fun q c ↦ ?_) (Category.assoc _ _ _).symm
  exact (endPath_end Z m q c (SimplexCategory.const (q.unop 1) ⦋1⦌ 0)).trans
    ((congrArg (· ≫ _) (endPath_const Z m 0 q)).trans (NatTrans.congr_app (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans h) q))

/-- **The squares of a vertical edge at a unit**, with strict end off the chain. -/
def unitSquareCell : chainsTimes (gridDecalage Z m (sidePlace ⦋1⦌)) ⟶ unitResolved Z m :=
  hoPullbackMk (squareValue Z m)
    (snd _ _ ≫ lift (headUnit Z m (sidePlace ⦋1⦌)) (sideTail Z m)) (squarePath Z m)
    (squarePath_start Z m) (squarePath_end Z m)

/-- The strict end of a square. -/
theorem unitSquareCell_tail : unitSquareCell Z m ≫ unitTail Z m = snd _ _ ≫ sideTail Z m := by
  rw [← Category.assoc, unitSquareCell, hoPullbackMk_snd, Category.assoc,
    CartesianMonoidalCategory.lift_snd]

/-- The ends of a vertical edge have one vertex in the rows. -/
theorem sideRows_tail (e : Fin 2) :
    placeRowsMove Z m (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) ≫ pointTail Z m =
      rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) :=
  NatTrans.ext (funext fun q ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (((((gridPower Z).obj q).obj (m : SegalGamma))).map_comp _ _).symm |>.trans
      (congrArg (fun t ↦ t ≫ (vertexCell Z m).app q) (congrArg _ (Quiver.Hom.unop_inj
        (funext fun i ↦ by fin_cases i <;>
          exact SimplexCategory.isTerminalZero.hom_ext _ _))))))

/-- The strict end does not depend on the end of the edge. -/
theorem sideEnd_tail (e : Fin 2) :
    sideEnd Z m e ≫ placeProj Z m _ ≫ pointTail Z m = sideTail Z m := by
  rw [sideTail, ← Category.assoc, ← Category.assoc (sideEnd Z m 0), gridDecalageMove_placeProj,
    gridDecalageMove_placeProj, Category.assoc, Category.assoc, sideRows_tail, sideRows_tail]

/-- **At a constant chain a square is that end of the edge.** -/
theorem atChain_unitSquareCell (e : Fin 2) :
    atChain e _ ≫ unitSquareCell Z m = sideEnd Z m e ≫ unitPointCell Z m := by
  refine hoPullback_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, unitSquareCell, unitPointCell, hoPullbackMk_fst,
      hoPullbackMk_fst]
    refine NatTrans.ext (funext fun q ↦ ?_)
    refine (atChain_chainsDesc e _ (fun u c ↦ map_chainValue Z m (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) u c)
      q).trans ?_
    refine Eq.trans ?_ (move_chainValue Z m (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))
      (𝟙 ⦋1⦌) q (SimplexCategory.const (q.unop 1) ⦋0⦌ 0)).symm
    exact congrArg₂ (fun t c ↦ chainValue Z m (p := sidePlace ⦋1⦌) t q c)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  · rw [Category.assoc, Category.assoc, unitSquareCell, unitPointCell, hoPullbackMk_snd, hoPullbackMk_snd,
      atChain, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
      CartesianMonoidalCategory.comp_lift, gridDecalageMove_headUnit, sideEnd_tail]
  · rw [Category.assoc, Category.assoc, unitSquareCell, unitPointCell, hoPullbackMk_path,
      hoPullbackMk_path]
    exact NatTrans.ext (funext fun q ↦ (atChain_chainsDesc e _ (fun u c ↦ map_endPath Z m u c)
      q).trans (endPath_const Z m e q))

end FusionFieldTheory.CosliceTwo
