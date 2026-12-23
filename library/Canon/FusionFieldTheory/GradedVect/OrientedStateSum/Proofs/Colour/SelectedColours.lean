/-
The theory with colours of a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedArcTrivial
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCaps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSigma
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.UnitPlane
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.StillSquares

/-!
# The theory with colours of a selected point

A selected point of the trivial cocycle has an injectively fibrant target below its part, whose
base retracts to the model of the truncation, and in the two-level lax coslice of that target a
theory on surfaces with colours with a path from its image to the stabilisation of the theory of
space of the selected fixed point.

## Main results

* `FusionFieldTheory.Colour.exists_selectedColours`: **the theory with colours.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism Bundle
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (model toPoint Index)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismGeneral.Values (planeVertex planeCapBoundary)
open HigherCat.NUpleSimplicialSpace (truncation)
open TensorCat
open FusionFieldTheory.Codiagonal (lifts proj CubeCells readCell shiftTail)
open FusionFieldTheory.CircleValue (arcCurve)
open FusionFieldTheory.Extension (modelUnit modelHom cutsAt)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {pt : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g pt ω T pp L h₁ h₂ c)

/-- The first two directions of a symmetric monoidal complete injectively fibrant diagram, read as
a diagram of spaces and back, are symmetric monoidal complete. -/
theorem isSymmetricMonoidalComplete_curry_uncurry_firstTwo {GZ : Canon.GammaSpace.{0} 3}
    (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    IsSymmetricMonoidalComplete
      (Functor.curry.obj (Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))) :=
  have h : IsSymmetricMonoidalComplete (CosliceTwo.firstTwo.obj GZ) :=
    CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
      (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ)
  CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise
    (Functor.currying.unitIso.hom.app (CosliceTwo.firstTwo.obj GZ)) h
    (fun m k => (h.2 m).2.1 k.unop) fun _ _ => isWeakEquivalence_of_isIso _

/-- A theory of the plane in the component of a strict one whose idle square is joined to a
square has its idle square in the component of that square. -/
theorem π₀_mk_idleValue_strictHom {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {ψ : (coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)) _⦋0⦌}
    {t : fieldBord (frameType 2 2) ⟶ model C}
    (h : SSet.π₀.mk ψ = SSet.π₀.mk ((Bridge.coherentNatIso _
      (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)))
    {T₀ X : SSet.{0}} (f : T₀ ⟶ X) (m : X ⟶ ((diagramCells (model C)) _⦋1⦌) _⦋1⦌) (t₀ : T₀ _⦋0⦌)
    {σ : (idleSquares : SSet.{0}) _⦋0⦌}
    (P : SSet.Edge ((f ≫ m).app (op ⦋0⦌) t₀) ((idleValue t).app (op ⦋0⦌) σ)) :
    SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) σ) =
      SSet.π₀.mk (m.app (op ⦋0⦌) (f.app (op ⦋0⦌) t₀)) := by
  have hm : SSet.π₀.mk (mapSpace.ofHom (strictHom ψ)) = SSet.π₀.mk (mapSpace.ofHom t) := by
    rw [ofHom_strictHom, ← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      Iso.inv_hom_id, NatTrans.id_app, types_id_apply]
  refine Eq.trans ?_ ((SSet.π₀.sound P).symm.trans (congrArg SSet.π₀.mk
    (NatTrans.comp_app_apply f m _ _)))
  rw [idleValue, idleValue]
  simp only [NatTrans.comp_app_apply]
  exact π₀_app_eq_of_π₀_ofHom_eq hm _ _

omit [Finite G] in
/-- The theories of curves of the lifts of a family are a point on empty curves. -/
theorem exists_selectedCurves_point {GZ : Canon.GammaSpace.{0} 3}
    {ppt : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    (LF : LiftFamily u ppt G)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))
    {T₀ : SSet.{0}} (l : T₀ ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) :
    ∃ point : TwoDim.pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ)),
      Functor.whiskerRight emptyCurves.ι (tensorRight T₀) ≫
          strictHom (familyTheory (l ≫ selectedCurves LF ρ)) =
        Canon.mapSpace.proj _ T₀ ≫ toPoint emptyCurves.toDiagram ≫ point := by
  obtain ⟨e, he⟩ := LF.exists_joinCells_point
  exact CircleValue.exists_pointValue_exactLifts ρ LF.joinCells LF.joinCells_head LF.joinCells_tail
    he ((CircleValue.emptyLines_strictHom hu).trans (Category.assoc _ _ _).symm)
    LF.base (CosliceTwo.firstRow GZ) l

variable {X' Q' : Type} [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] [ContinuousSMul (Matrix.rotationGroup 3) Q']
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ' : Q' → (orthonormalFrameBundle 3 E').TotalSpace}
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {B : Type} [TopologicalSpace B] [T2Space B] [Topology.CWComplex (Set.univ : Set B)]

-- the conclusion is stated at the pullback actions of the colours
set_option maxHeartbeats 1600000 in
/-- **The theory with colours of a selected point**, when over the parameters of the trivial arc
the square of the slab carries a unit over the cap of the theory of curves. -/
theorem exists_selectedColours (hω : ω = 1)
    {Fc : Set (Dualizable.EdgeClasses A)} (hFc : Fc ⊆ Dualizable.separableEdges P)
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
    (hA : IsSymmetricMonoidalComplete A)
    (hd : HasDuals D) {x : (A.obj (1 : ℕ)).Obj}
    (F : SelectedFixedPoint ι u pt S.plane S.plane_restrict x)
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ pt)
    (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ pt)
    (hcut : planeInclusion ≫ g =
      Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    {Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
    (hZs :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 A (Matrix.rotationGroup.inclusion 3)
      PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion 3) E' hφ' Z
        ((targetFixedPoints ι).app (op ⦋0⦌) F.spatial))
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (i : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi i W.TotalSpace w))
    (hunit : ∀ (GZ : Canon.GammaSpace.{0} 3) (hZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace)
      (hZ' : Canon.IsInjectivelyFibrant GZ) (Φ : D ⟶ Bridge.ofGammaSpace GZ)
      (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
        Functor.curry.obj (model (D ⋙ truncation 2 1)))
      (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)),
      (∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K)) →
      Functor.whiskerRight Φ (truncation 2 1) ≫
        CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r =
          modelUnit (D ⋙ truncation 2 1) →
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
        Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)) →
      ∀ (T₀ : SSet.{0}) (l : T₀ ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
        (t₀ : T₀ _⦋0⦌), l.app (op ⦋0⦌) t₀ = S.lifting.base →
        (let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
          let Tm := Extension.targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
            (isSymmetricMonoidalComplete_modelPower T₀ hC) (Functor.curry.map
              (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (MonoidalClosed.pre l))) oneLabel
          Tm.map₂ (Φ.map₂ (Extension.idleIso S.bottom S.bottom_edge).hom ≫ (Φ.mapId a).hom) =
            Tm.map₂ (Φ.map₂ S.squareCell ≫ S.arcBase)) →
        ∀ c₀ : CubeCells (CosliceTwo.firstTwo.obj GZ) 1 T₀,
          let κ := (arcCurve (𝟙 CircleValue.curves)).app (op ⦋0⦌)
            (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))
          c₀.point = CircleValue.exactPoint ρ pp →
          c₀.column = readCell (q := Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (SSet.const
            ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) (pinPoint (pointCell pt 0 0))))) →
          c₀.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj (1 : ℕ)).map
              (shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op =
            readCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
              (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) S.square))) →
          c₀.endEdge 0 = S.lifting.exactValue l ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
            (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)) →
          c₀.endEdge 1 = S.lifting.exactValue l ρ κ →
          ∀ (point : TwoDim.pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ)))
            (g₂ : planeRegular.toDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))),
            Functor.whiskerRight emptyCurves.ι (tensorRight T₀) ≫
                strictHom (familyTheory (l ≫ selectedCurves S.lifting ρ)) =
              Canon.mapSpace.proj _ T₀ ≫ toPoint emptyCurves.toDiagram ≫ point →
            emptyPlane.ι ≫ g₂ = toPoint emptyPlane.toDiagram ≫ point →
            planeInclusion ≫ g₂ = Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫
              strictHom ((l ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) t₀) →
            regularFields ≫ g₂ =
              forgetColour ≫ strictHom ((l ≫ selectedCurves S.lifting ρ).app (op ⦋0⦌) t₀) →
            IsUnitSquare
              (isSegalSpace_cells_row (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
                (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')) (1 : ℕ))
              (isSegalSpace_cells_column (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
                (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')) (1 : ℕ))
              ((CosliceTwo.cubeSquare c₀ ≫
                modelSquare (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app (op ⦋0⦌) t₀)
              (boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
                (model (CosliceTwo.familyObj (CosliceTwo.levels GZ)))).app (op ⦋0⦌)
                  (mapSpace.ofHom g₂)))) :
    ∃ (GZ : Canon.GammaSpace.{0} 3) (Φ : D ⟶ Bridge.ofGammaSpace GZ)
      (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
        Functor.curry.obj (model (D ⋙ truncation 2 1))),
      GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ Canon.IsInjectivelyFibrant GZ ∧
      (∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K)) ∧ (∀ m K, Mono ((Φ.app m).app K)) ∧
      Functor.whiskerRight Φ (truncation 2 1) ≫
        CosliceTwo.doubleUnit (CosliceTwo.firstTwo.obj GZ) ≫ r =
          modelUnit (D ⋙ truncation 2 1) ∧
      ∃ (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))
        (fl : nerve (SingleObj G) ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
        (x₁ : (hoPullback (restrictFields _) (forgetColourTheory
          (Functor.curry.obj (model (D ⋙ truncation 2 1))))) _⦋0⦌)
        (z : (hoPullback (capFamiliesMap (levelsForget r)) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌)
        (s : (nerve (SingleObj G)) _⦋0⦌),
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj (D ⋙ truncation 2 1)) ≫ ρ =
        Functor.uncurry.map (Functor.whiskerRight Φ (truncation 2 1)) ∧
      fl.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) =
          S.lifting.base ∧
      (∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (fl.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
          pathArrow (circleProj ≫ S.lifting.loop γ⁻¹)) ∧
      SSet.π₀.mk x₁ = SSet.π₀.mk ((fibreInclusion _
          (curveImage (modelUnit (D ⋙ truncation 2 1)) u)).app (op ⦋0⦌)
        ((fieldsFibreMap (modelUnit (D ⋙ truncation 2 1)) u).app (op ⦋0⦌)
          (strictVertex (restrictFields _) _ S.plane_restrict))) ∧
      (∃ y : (((CosliceTwo.familyObj (CosliceTwo.levels GZ)).obj (1 : ℕ)).obj
          (op (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
        CosliceTwo.HasStillSide y ∧
          SSet.π₀.mk ((idleValue (strictHom ((hoPullback.fst (restrictFields _) _).app (op ⦋0⦌)
              ((hoPullback.fst (capFamiliesMap (levelsForget r)) _).app (op ⦋0⦌) z)))).app
                (op ⦋0⦌) (cornerSquare planeVertex)) =
            SSet.π₀.mk ((modelSquare (CosliceTwo.familyObj (CosliceTwo.levels GZ))).app
              (op ⦋0⦌) y)) ∧
    ∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
      (_ : MulAction (Matrix.rotationGroup 2) Q) (_ : ContinuousSMul (Matrix.rotationGroup 2) Q)
      (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin 2)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E)
      (pr : Q → X) (ψ : Q → (orthonormalFrameBundle 2 E).TotalSpace)
      (f : C(X, X')) (v : C(Q, Q'))
      (Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E')
      (hψ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
        Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr ψ)
      (hΞ : Stabilise.IsStabilisingIso Ξ),
      (∀ q, pr' (v q) = f (pr q)) ∧
      (∀ (g : Matrix.rotationGroup 2) q, v (g • q) = Stabilisation.rotationHom 2 g • v q) ∧
      (∀ e, (Ξ e).proj = f e.1.proj) ∧ (∀ q, Stabilise.IsStabilisedFrame Ξ (ψ q) (φ' (v q))) ∧
      letI := colourAction (H := Matrix.rotationGroup 2) (Q := Q) B W
      letI := CobordismGeneral.StructureGroup.pullbackAction
        (isPrincipalBundle_prodMap B hψ.1 W fun _ _ _ _ => rfl) ColourBase.toProd
      haveI := (isClassifyingReduction_colourFrame B hψ W hne hW).1.continuousSMul
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (CosliceTwo.familyObj (CosliceTwo.levels GZ)) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (D ⋙ truncation 2 1) (Matrix.rotationGroup.inclusion 2)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (Functor.curry.obj (model (D ⋙ truncation 2 1))) (Matrix.rotationGroup.inclusion 2)
      letI := constantFibreModObj (D ⋙ truncation 2 1) ((smoothTheory _).app (op ⦋0⦌) u)
      letI := capFamiliesModObj (CosliceTwo.familyObj (CosliceTwo.levels GZ))
      letI := capFamiliesModObj (Functor.curry.obj (model (D ⋙ truncation 2 1)))
      haveI := isModHom_capFamiliesMap (levelsForget r)
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2
        (Functor.curry.obj (model (A ⋙ truncation 2 1))) (Matrix.rotationGroup.inclusion 2)
      letI := extSing.compHom (ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G)
        (symmMonoidalFun (PBordFrGamma 2 2) (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core
      ∃ (Hc : nerve (SingleObj G) ⟶ homotopyFixedPoints planeRotations (hoPullback (restrictFields
          (CosliceTwo.familyObj (CosliceTwo.levels GZ))) (forgetColourTheory _)))
        (a : (homotopyFixedPoints planeRotations (hoPullback (restrictFields _)
          (forgetColourTheory (Functor.curry.obj (model (D ⋙ truncation 2 1)))))) _⦋0⦌)
        (Γ : SSet.Homotopy (Hc ≫ mapFixedPoints (capFamiliesMap (levelsForget r))) (SSet.const a))
        (γ : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
          (Functor.uncurry.obj (Functor.curry.obj (model (D ⋙ truncation 2 1)))))
        (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2)) (colourBundle B E) 2 2)
          (CosliceTwo.familyObj (CosliceTwo.levels GZ))).Obj),
        (Hc ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _ = fl ≫ selectedCurves S.lifting ρ ∧
        (Hc ≫ homotopyFixedPoints.forget _ _).app (op ⦋0⦌) s =
          (hoPullback.fst (capFamiliesMap (levelsForget r))
            (SSet.const x₁ : Δ[0] ⟶ _)).app (op ⦋0⦌) z ∧
        IsFamilyOver (hoPullback.snd _ _) (CartesianMonoidalCategory.snd _ _ ≫ γ) Γ.h ∧
        PBordStrGamma.IsTheoryOfFixedPoint
          ((Matrix.rotationGroup.inclusion 2).comp (ContinuousMonoidHom.fst _ G))
          (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W hne hW) T
          (colouredFixedPoint (Hc ≫ planeTheories _)) ∧
        ∃ w w₀, Stabilise.IsColourPoint (pr := pr) W w w₀ ∧
        ∃ (e : SSet.Edge ((theoryPoint (Matrix.rotationGroup.inclusion 2) E hψ
              (Functor.curry.obj (model (A ⋙ truncation 2 1))) w₀).app (op ⦋0⦌)
              (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
                ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app
                  (op ⦋0⦌) Z)))
            ((Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2)
              (modelHom (Functor.whiskerRight ι (truncation 2 1)))).app (op ⦋0⦌)
                ((planeTheories _).app (op ⦋0⦌) a)))
          (P : SSet.Edge (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 2))
              (colourBundle B E) 2 2) (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
            (symmMonoidalFun.postcompObj
              (levelsForget r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T)
            (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
              ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2
                (Stabilise.colourStabilisation B Ξ)
                (Stabilise.isStabilisingIso_colourStabilisation B hΞ)) A).app (op ⦋0⦌) Z))),
          IsPathAlong (levelsForget r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1)))
            (colourBundle B E) (isClassifyingReduction_colourFrame B hψ W hne hW) w
            (Hc ≫ planeTheories _)
            ((Γ.h ≫ planeTheories _) ≫ Stabilise.postcompFixedPoints
              (Matrix.rotationGroup.inclusion 2) (modelHom (Functor.whiskerRight ι (truncation 2 1))))
            ((fixedPointsAlong (extSing.map
                ((ContinuousMonoidHom.fst (Matrix.rotationGroup 2) G) :
                  C(Matrix.rotationGroup 2 × G, Matrix.rotationGroup 2)))
              (𝟙 (symmMonoidalFun (PBordFrGamma 2 2)
                (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core) (fun _ _ _ => rfl)).app
                (op ⦋1⦌) e.edge) P := by
  obtain ⟨GZ, Φ, hZ, hZ', hΦ, hmono⟩ := exists_injectivelyFibrant_mono hD₃
  obtain ⟨r, hr⟩ := exists_baseRetraction hD₃ hZ Φ hΦ hmono
  obtain ⟨ρ, hρ⟩ := exists_targetRetraction Φ hZ'
  have hF : ∀ n K, IsComponentInclusion
      (((Functor.whiskerRight ι (truncation 2 1)).app n).app K) := fun n K => (hι _ _).1
  obtain ⟨T₀, l, t₀, hl₀, hloop, hT⟩ := S.exists_arcParameters hFc hι
  have hl : ∀ γ, ∃ m : Δ[1] ⟶ T₀, (∀ i, intervalVertex i ≫ m = SSet.const t₀) ∧
      m ≫ l = circleProj ≫ S.lifting.loop γ := fun γ ↦ by
    obtain ⟨p, hp, hpl⟩ := hloop γ
    refine ⟨circleProj ≫ p, fun i ↦ ?_, by rw [Category.assoc, hpl]⟩
    rw [← Category.assoc, show intervalVertex i ≫ circleProj = SSet.const circleBase from
      (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex i)), SSet.const_comp,
      hp]
  obtain ⟨point, hWp⟩ := exists_selectedCurves_point S.lifting hu ρ l
  obtain ⟨c₀, hp₀, hcol, hx₀, h₀, h₁, hc, hrows, hσ⟩ := exists_selectedSigma S r ρ l hWp
    (isInjectivelyFibrant_uncurry_firstTwo hZ')
    (isSymmetricMonoidalComplete_curry_uncurry_firstTwo hZ) hT
  obtain ⟨g₂, he₂, hcut₂, hreg₂, hplane⟩ := exists_planeEdge_of_isUnitSquare
    (CosliceTwo.isSymmetricMonoidalComplete_levels hZ hZ')
    (CosliceTwo.hasDuals_levels hZ hZ' (hasDuals_of_isWeakEquivalence (by norm_num) hD₃
      (Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ) Φ hΦ hd))
    hWp planeVertex _ hc hrows t₀
  obtain ⟨t₂, htg₂, ht₂, P₂, hP₂⟩ :=
    hplane (hunit GZ hZ hZ' Φ r ρ hΦ hr hρ T₀ l t₀ hl₀ hT c₀ hp₀ hcol hx₀ h₀ h₁ point g₂ hWp he₂
      hcut₂ hreg₂)
  obtain ⟨x₁, φ, z, hx₁, ⟨fl, hs, hf, hfst⟩, hq, hz, hzt, hedge⟩ :=
    exists_capLift_selected S hω hF hd hZ hZ' Φ hΦ r hr hρ
    hu hg hcut l t₀ hl₀ hl hWp _ hc hrows hσ htg₂ he₂ hcut₂ ht₂ P₂ hP₂
  refine ⟨GZ, Φ, r, hZ, hZ', hΦ, hmono, hr, ρ, fl, x₁, z, ComposableArrows.mk₀ (SingleObj.star G), hρ,
    hs,
    hf, hx₁, ⟨_, CosliceTwo.hasStillSide_cubeSquare c₀ t₀, ?_⟩, ?_⟩
  · exact π₀_mk_idleValue_strictHom hzt (CosliceTwo.cubeSquare c₀)
      (modelSquare (CosliceTwo.familyObj (CosliceTwo.levels GZ))) t₀ P₂
  rw [← hfst]
  exact exists_levelsTheory P (fun m K => (hι m K).1) hD₃ hd hA F S.nullTurn hφ' hZs W hne
    hW hZ hZ' Φ hΦ r hr x₁ hx₁ (ComposableArrows.mk₀ (SingleObj.star G)) φ hq z (hz _) hedge

end FusionFieldTheory.Colour
