/-
The loop of one turn at the cap of a selected corner.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Theta
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CornerFillers
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.IdleSquares
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedDisc
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedFibre

/-!
# The loop of one turn at a selected cap

A theory of the plane over the theory without critical points of a theory of curves which is a
point on empty curves takes, on idle squares, squares with the constant pins of that point on
bottom and sides and with the values of the theory of curves on their arcs on top. The standard
disc is joined to the square of the cap among idle squares, and the squares of two corners which
are joined relative to their boundary are joined with fixed sides. So if composition with lifts of
the arcs detects the turn at the square of a universal cap, the cap extends to a point of the
fibre over the theory of curves along whose orbit the loop of one turn bounds.

## Main results

* `FusionFieldTheory.TwoDim.exists_idlePins`: the pinned squares of a theory on idle squares.
* `FusionFieldTheory.TwoDim.detectsTurn_of_π₀_strictVertex`: detection along fillers of a corner.
* `FusionFieldTheory.TwoDim.exists_selectedNullTurn`: **the selected point of the fibre.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherBord HomotopicalAlgebra Canon.Bordism CobordismLow
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge (pinned pinnedι isSegalSpace_pinned_row)
open CobordismLow.Local (Index Sub unitIndex part corep boundary face pairCorner model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (directionSimplices forgetLast)
open CobordismGeneral.Values (planeCap planeCapBoundary)
open FusionFieldTheory.RotationSphere
open Canon (mapSpace)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.TwoDim

set_option backward.isDefEq.respectTransparency false

/-- The arc of the standard disc is the standard circle. -/
theorem topCut_discSquares_standard :
    topCut.app (op ⦋0⦌) (discSquares.app (op ⦋0⦌) standardDiscVertex) =
      circlesToArcs.app (op ⦋0⦌) standardCircle := by
  rw [standardCircle, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
    toCircles_circlesToArcs]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The squares of a theory of the plane on idle squares. -/
def idleValue (t : fieldBord (frameType 2 2) ⟶ model C) :
    (idleSquares : SSet.{0}) ⟶ (diagramCells (model C) _⦋1⦌) _⦋1⦌ :=
  idleSquares.ι ≫ (fieldBord (frameType 2 2)).map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) ≫
    t.app (Index.mk 1 (cellIndex 1 1))

/-- The square of an idle square given as a value of a map out of the square. -/
theorem idleValue_app (t : fieldBord (frameType 2 2) ⟶ model C)
    (f : corep discIndex ⟶ fieldBord (frameType 2 2)) (σ : (idleSquares : SSet.{0}) _⦋0⦌)
    (hσ : σ.1 = (f.app discIndex).app (op ⦋0⦌) (𝟙 discIndex)) :
    (idleValue t).app (op ⦋0⦌) σ =
      (unitValue (model C)).hom.app (op ⦋0⦌) (mapSpace.ofHom (f ≫ t)) := by
  change (t.app _).app (op ⦋0⦌)
    (((fieldBord (frameType 2 2)).map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))).app (op ⦋0⦌) σ.1) = _
  rw [hσ]
  exact congrArg ((t.app _).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌))) (op ⦋0⦌)) _).symm

variable {g : planeRegular.toDiagram ⟶ model C} {t : fieldBord (frameType 2 2) ⟶ model C}
  (htg : planeRegular.ι ≫ t = g)

include htg in
/-- The sides of the squares are the values without critical points. -/
theorem idleValue_face {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌)
    (h : face (d := Index.mk 1 (cellIndex a b)) (squareFace α β) ∈ boundary 1 unitIndex) :
    idleValue t ≫ (model C).map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌)))) =
      idleFace (squareFace α β) h ≫ g.app (Index.mk 1 (cellIndex a b)) := by
  have e : squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫ Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((α, β) : ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌))) =
        squareFace α β :=
    (Local.vertexIndex_comp 1 _ _).trans
      (congrArg (Local.vertexIndex 1) (funext fun i => by
        fin_cases i <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
        all_goals rfl))
  rw [← htg, NatTrans.comp_app, ← Category.assoc (idleFace _ h), idleFace_ι, idleValue]
  simp only [Category.assoc]
  rw [← t.naturality, ← Category.assoc ((fieldBord (frameType 2 2)).map _), ← Functor.map_comp, e]

variable {π : pointDiagram ⟶ model C}
  (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)

include he in
/-- Outer sides take the value of the point. -/
theorem idleFace_app_outer {a b : ℕ} (f : discIndex ⟶ Index.mk 1 (cellIndex a b))
    (hf : face f ∈ boundary 1 unitIndex) (ho : IsOuterFace f) :
    idleFace f hf ≫ g.app (Index.mk 1 (cellIndex a b)) = SSet.const (pointCell π a b) := by
  let l : (idleSquares : SSet.{0}) ⟶ emptyPlane.toDiagram.obj (Index.mk 1 (cellIndex a b)) :=
    SSet.Subcomplex.lift (idleFace f hf) fun L ↦ by
      rintro _ ⟨σ, rfl⟩
      exact idleFace_mem_emptyPlane f hf ho σ
  change l ≫ (emptyPlane.ι ≫ g).app _ = _
  rw [he, NatTrans.comp_app, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (l ≫ (toPoint emptyPlane.toDiagram).app _)
      (SSet.const (pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌))]
  exact SSet.const_comp _ _

section Pins

variable {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)

attribute [local instance] isIso_planeInclusion_cellIndex

include hcut in
/-- On bordisms over one level the theory is the theory of curves on the cuts. -/
theorem app_eq_levelCut_comp (a : ℕ) :
    g.app (Index.mk 1 (cellIndex a 0)) =
      levelCut a ≫ (strictHom u).app (Index.mk 1 (cellIndex a 0)) := by
  rw [levelCut, Category.assoc, IsIso.eq_inv_comp, ← NatTrans.comp_app, hcut, planeCut]
  rfl

include htg he in
/-- **The pinned squares on idle squares**: the constant pins of the point on the sides, the
point on the bottom, and the values of the theory of curves on the arcs on top. -/
theorem exists_idlePins :
    ∃ K : (idleSquares : SSet.{0}) ⟶ (pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌,
      K ≫ ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋1⦌) = idleValue t ∧
      K ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌) =
        SSet.const (idleColumn (pinPoint (pointCell π 0 0)),
          idleColumn (pinPoint (pointCell π 0 0))) ∧
      (K ≫ (pinned (diagramCells (model C)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        SSet.const (pointCell π 1 0) ∧
      (K ≫ (pinned (diagramCells (model C)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
          ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
        idleFace topFace topFace_mem ≫ g.app (Index.mk 1 (cellIndex 1 0)) := by
  let W := diagramCells (model C)
  have sC := isPullback_pinned_columns (Y := W) (op ⦋1⦌)
  let x := idleColumn (pinPoint (pointCell π 0 0))
  have hx : (((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) x = pointCell π 0 1 :=
    (rowAt_imageAt (pinnedι W) _ _).symm.trans
      ((congrArg (rowAt _) (mapPoint_pinnedι_pinPoint _)).trans (rowAt_pointCell π))
  have hcol : idleValue t ≫ squareColumns W (op ⦋1⦌) =
      SSet.const ((((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
        ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (x, x)) := by
    have hi : ∀ i : Fin 2, idleValue t ≫ Bridge.vertexApp W (op ⦋1⦌) (op ⦋1⦌) i =
        SSet.const (pointCell π 0 1) := fun i ↦
      (idleValue_face htg (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)
        (squareFace_mem_boundary (.inl (not_surjective_const i)))).trans
          (idleFace_app_outer he _ _ (.inr ⟨i, fun _ ↦ rfl⟩))
    rw [comp_lift, hi, hi]
    refine Eq.trans (b := SSet.const (((pointCell π 0 1, pointCell π 0 1) :
      ((W _⦋0⦌) _⦋1⦌ ⊗ (W _⦋0⦌) _⦋1⦌) _⦋0⦌))) (SSet.hom_ext fun _ ↦ rfl) ?_
    exact congrArg SSet.const (Prod.ext hx.symm hx.symm)
  refine ⟨sC.lift (idleValue t) (SSet.const (x, x)) (hcol.trans (SSet.const_comp _ _).symm),
    sC.lift_fst _ _ _, sC.lift_snd _ _ _, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (((pinnedι W).app (op ⦋1⦌)).naturality _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (sC.lift_fst _ _ _)).trans ?_)))
    exact (idleValue_face htg (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (squareFace_mem_boundary (.inr (not_surjective_const 0)))).trans
        (idleFace_app_outer he _ _ (.inl fun _ ↦ rfl))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (((pinnedι W).app (op ⦋1⦌)).naturality _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (sC.lift_fst _ _ _)).trans ?_)))
    exact idleValue_face htg (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) topFace_mem

end Pins

/-- **Detection along the fillers of a corner.** A pinned square of a map out of the corner has a
companion with the same sides over every map in its component relative to the boundary, and if
composition detects the turn at the companion it does so at the square. -/
theorem detectsTurn_of_π₀_strictVertex {Z : Local.Diagram 2} (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {β : (mapSpace (part Local.cornerBoundary).toDiagram Z) _⦋0⦌}
    {y y' : (mapSpace (part pairCorner).toDiagram Z) _⦋0⦌}
    {hy : (cornerBoundaryMap Z).app (op ⦋0⦌) y = β}
    {hy' : (cornerBoundaryMap Z).app (op ⦋0⦌) y' = β}
    (he : SSet.π₀.mk (strictVertex (cornerBoundaryMap Z) y hy) =
      SSet.π₀.mk (strictVertex (cornerBoundaryMap Z) y' hy'))
    {k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι (diagramCells Z)) k' = cornerBox y') :
    ∃ k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι (diagramCells Z)) k = cornerBox y ∧
      (squareColumns (pinned (diagramCells Z)) (op ⦋1⦌)).app (op ⦋0⦌) k =
        (squareColumns (pinned (diagramCells Z)) (op ⦋1⦌)).app (op ⦋0⦌) k' ∧
      ∀ {a d : ((pinned (diagramCells Z) _⦋1⦌) _⦋0⦌) _⦋0⦌}
        (x : (arrowsInto (pinned (diagramCells Z) _⦋1⦌) d) _⦋0⦌),
        (∀ r : (HigherCat.mapSpace (pinned (diagramCells Z) _⦋1⦌)
            (edgeTarget (pinned (diagramCells Z) _⦋1⦌) k) d) _⦋0⦌,
          (sourceIncl (pinned (diagramCells Z) _⦋1⦌) d _).app (op ⦋0⦌) r = x →
            CompositionDetectsTurn (HigherCat.mapSpace.point _ k rfl rfl) r) →
        ∀ (hs' : edgeSource (pinned (diagramCells Z) _⦋1⦌) k' = a)
          (r' : (HigherCat.mapSpace (pinned (diagramCells Z) _⦋1⦌)
            (edgeTarget (pinned (diagramCells Z) _⦋1⦌) k') d) _⦋0⦌),
          (sourceIncl (pinned (diagramCells Z) _⦋1⦌) d _).app (op ⦋0⦌) r' = x →
            CompositionDetectsTurn (HigherCat.mapSpace.point _ k' hs' rfl) r' := by
  obtain ⟨k, hk, hkc, hkk⟩ := exists_pinned_cornerFiller hF he.symm hk'
  refine ⟨k, hk, hkc, fun {a d} x h hs' r' hr' ↦ ?_⟩
  let W := diagramCells Z
  have hY : ∀ m : ℕ, SSet.KanComplex ((pinned W _⦋1⦌) _⦋m⦌) :=
    (isSegalSpace_pinned_row (Y := W) (isSegalSpace_cells_row hZ (1 : ℕ)) (op ⦋1⦌)).1
  have ht : edgeTarget (pinned W _⦋1⦌) k = edgeTarget (pinned W _⦋1⦌) k' :=
    congrArg HoArrow.tgt hkk
  have hs : edgeSource (pinned W _⦋1⦌) k = a := (congrArg HoArrow.src hkk).trans hs'
  have hpt : SSet.π₀.mk (HigherCat.mapSpace.point (pinned W _⦋1⦌) k' hs' rfl) =
      SSet.π₀.mk (HigherCat.mapSpace.point (pinned W _⦋1⦌) k hs ht) := by
    rw [← HoArrow.mk_point_eq_ofEdge k hs ht, ← HoArrow.mk_point_eq_ofEdge k' hs' rfl] at hkk
    exact (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hkk).2)).2).symm
  have := (kanComplex_mapSpace_and_compSpace hY a (edgeTarget (pinned W _⦋1⦌) k') d).1
  have : SSet.KanComplex
      (HigherCat.mapSpace (pinned W _⦋1⦌) (edgeTarget (pinned W _⦋1⦌) k') d) :=
    (kanComplex_mapSpace_and_compSpace hY (edgeTarget (pinned W _⦋1⦌) k') d d).1
  suffices ∀ {b} (ht : edgeTarget (pinned W _⦋1⦌) k = b) {a'}
      (hs : edgeSource (pinned W _⦋1⦌) k = a') (r : (HigherCat.mapSpace (pinned W _⦋1⦌) b d) _⦋0⦌),
      (sourceIncl (pinned W _⦋1⦌) d b).app (op ⦋0⦌) r = x →
        CompositionDetectsTurn (HigherCat.mapSpace.point (pinned W _⦋1⦌) k hs ht) r from
    (this ht hs r' hr').congr hpt rfl
  rintro _ rfl _ rfl r hr
  exact h r hr

section Selection

variable {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌}

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

/-- **The selected point of the fibre.** Over a theory of curves which is a point on empty curves
let `y` be a universal cap with the boundary of the theory without critical points `g`, and let
`Φ` lift the values on closed arcs, pinned at the point, to arrows into `d`. If composition with
`Φ` at the arc of the square of the cap detects the turn at the pinned square of `y`, a theory of
the plane over `g` with the cap `y` lies over the theory of curves and the loop of one turn
bounds along its orbit read on the standard disc. -/
theorem exists_selectedNullTurn (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (he : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hreg : regularFields ≫ g = forgetColour ≫ strictHom u)
    (s : directionSimplices _⦋0⦌)
    {y : (mapSpace (part pairCorner).toDiagram (model C)) _⦋0⦌}
    (hy : SSet.π₀.mk y ∈ Local.capClasses hC)
    (hyg : (cornerBoundaryMap (model C)).app (op ⦋0⦌) y =
      (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
    {d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d)
    (hΦ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Index.mk 1 (cellIndex 1 0)))
    (hΦp : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    (hdet : ∀ k : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι (diagramCells (model C))) k = cornerBox y →
      (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k =
          (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))) →
      ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (edgeTarget (pinned (diagramCells (model C)) _⦋1⦌) k) d) _⦋0⦌,
        (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r =
            Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) →
          CompositionDetectsTurn (HigherCat.mapSpace.point _ k rfl rfl) r) :
    ∃ (t : fieldBord (frameType 2 2) ⟶ model C) (_ : planeRegular.ι ≫ t = g)
      (hc : (cornerBoundaryMap (model C)).app (op ⦋0⦌)
          ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
      (ht : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
          (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
        (forgetColourTheory C).app (op ⦋0⦌) u),
      SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) _ hc) =
          SSet.π₀.mk (strictVertex (cornerBoundaryMap (model C)) y hyg) ∧
        (letI := fieldsFibreModObj C u
         IsNullTurn (orbitAt planeRotations (strictVertex (restrictFields C) _ ht) ≫
          discFibreEvaluation C u)) := by
  obtain ⟨t, htg, hc, ht, v, rfl, hcap⟩ := exists_selectedFibre hC hD hreg s y hy hyg
  refine ⟨t, htg, hc, ht, hcap, ?_⟩
  let W := diagramCells (model C)
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  let p := pinPoint (pointCell π 0 0)
  obtain ⟨a, τ, hcs, hp, hcorner⟩ := exists_discPins C u (fun _ ↦ p)
    (fun i ↦ (mapPoint_pinnedι_pinPoint _).trans (endMark_eq_pointCell hu i).symm)
  obtain ⟨z, hz, hzv⟩ := exists_strictDiscValue_eq he htg ht
  obtain ⟨K, hK, hKc, hK₀, hK₁⟩ := exists_idlePins htg he
  have sC := isPullback_pinned_columns (Y := W) (op ⦋0⦌)
  -- the top sides are the arcs
  have hR : (topCut ≫ Φ) ≫ hoPullback.snd _ _ =
      K ≫ (pinned W _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    refine sC.hom_ext ?_ ?_
    · rw [hK₁, app_eq_levelCut_comp hcut 1, ← Category.assoc, ← topCut_ι]
      simp only [Category.assoc] at hΦ ⊢
      rw [hΦ]
    · have h := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) ((Category.assoc _ _ _).trans
        ((congrArg (K ≫ ·) (squareRows_edgeVertices (pinned W))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ columnVertices (pinned W)) hKc))))
      simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, SSet.const_comp] at h hΦp ⊢
      rw [hΦp, h, SSet.comp_const]
      exact congrArg SSet.const (Prod.ext (map_idleColumn p 1).symm (map_idleColumn p 1).symm)
  -- the circles are arcs
  have hΦc : (circlesToArcs ≫ Φ) ≫ hoPullback.snd _ _ = τ := by
    have h₁ := congrArg (· ≫ CartesianMonoidalCategory.snd _ _)
      (hp.trans (circleBoundaries_rows C u))
    have h₂ := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hcorner
    simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, SSet.const_comp] at h₁ h₂
    refine sC.hom_ext ?_ ?_ <;> simp only [Category.assoc] at hΦ hΦp ⊢
    · rw [h₁, hΦ]
      rfl
    · rw [h₂, hΦp, SSet.comp_const]
      exact congrArg SSet.const (Prod.ext (map_idleColumn p 1).symm (map_idleColumn p 1).symm)
  refine isNullTurn_discFibreEvaluation_of_family C u hC _ a _ τ hcs hp hcorner hΦc
    (congrArg SSet.π₀.mk hzv.symm) K hKc
    (hK₀.trans (congrArg SSet.const (emptyArrow_eq_pointCell hu).symm)) hR
    (s := discSquares.app (op ⦋0⦌) standardDiscVertex) (t := cornerSquare s)
    (π₀_mk_cornerSquare s).symm ?_ ?_ ?_
  · rw [← NatTrans.comp_app_apply, hK, hz]
    exact idleValue_app t discCell _ (insertParam_cellMap_app discMap standardDiscVertex).symm
  · simp only [NatTrans.comp_app_apply]
    rw [topCut_discSquares_standard]
  intro hs r hr
  obtain ⟨-, e, -, hew, -⟩ := Local.exists_isPushout_pairCorner
  have himg : imageAt (pinnedι W) (K.app (op ⦋0⦌) (cornerSquare s)) =
      cornerBox ((mapSpace.precomp (planeCap s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom t)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋0⦌)) _).trans ?_
    rw [idleValue_app t (e ≫ planeCap s) _ (cornerSquare_val s e hew), Category.assoc,
      ← mapSpace.precomp_ofHom e, ← mapSpace.precomp_ofHom (planeCap s)]
    exact unitValue_precomp hew cornerVertices_zero cornerVertices_one le_rfl _ _
  have hcolK : (squareColumns (pinned W) (op ⦋1⦌)).app (op ⦋0⦌) (K.app (op ⦋0⦌) (cornerSquare s)) =
      (idleColumn p, idleColumn p) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hKc (op ⦋0⦌)) _).trans
      (SSet.const_app_vertex _ _)
  obtain ⟨k, hk, hkc, htr⟩ := detectsTurn_of_π₀_strictVertex hF hZ hcap.symm himg
  exact htr _ (hdet k hk (hkc.trans hcolK)) hs r hr

end Selection

end FusionFieldTheory.TwoDim
