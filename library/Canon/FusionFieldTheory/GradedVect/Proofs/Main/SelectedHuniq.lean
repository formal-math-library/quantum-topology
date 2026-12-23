/-
At selected loops the right adjoint of the lower side is the upper side.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.FamilyHalves
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedMovedCounit
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedCircleCell
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedFrameSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedArcConjugates
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedPure
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedWitness

/-!
# Right adjoints at selected loops

Let loops select the cells of the first short edge of a selected boundary as a family of loops
selects the morphisms into a label, let a square be a unit at which that family has non-zero value,
and let an oriented theory have at its minimum a square with the columns and the arrow of this
one. Then the squares over the two sides are a unit and a counit closing to the identity, so the
class of the right adjoint of the lower side in the part is the class of the upper side.

## Main results

* `FusionFieldTheory.Extension.homMk_eq_of_selectedLoops`: **the right adjoint.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines arcCurve collapse
  collapsedCurves unitVertices headRestrict tailRestrict pointFrom cellMap emptyLine rowBack)
open FusionFieldTheory.Dualizable (HasEdgesIn EdgeClasses separableEdges TCReading)
open FusionFieldTheory.RotationSphere (arrowsInto sourceIncl)
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)
open Module (finrank)

/-- The map to constant families over the circle, on the bicategories of labels. -/
private abbrev circleLabels {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hM : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))) :=
  targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hM
    (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) circle)) oneLabel

/-- The map of a part into the models of truncations, on the bicategories of labels. -/
private abbrev partLabels {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
    (ι : D ⟶ A) :=
  targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
    (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  (hd : HasDuals (D ⋙ truncation 2 1))
  {Fc : Set (EdgeClasses A)} (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  {R : TCReading k (LabelBicat hN oneLabel)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E}
  (hR : ∀ s t : c ⟶ c, HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
    (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two s) (R.two t) ↔ Nontrivial (s ⟶ t))
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g' : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}

-- The clauses of the loops, of the selected square and of the sides are long types.
set_option maxHeartbeats 400000 in
include P hD hd hFc hι T hR in
/-- **The right adjoint at selected loops.** -/
theorem homMk_eq_of_selectedLoops
    (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
    (hcut : planeInclusion ≫ g' =
      Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
        (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g')))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a} {lL : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    (hlL : lL.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)
    (e₀ : Bicategory.Equivalence ((partLabels hC hN ι).obj a) (R.pt (vect k)))
    (e₁ : Bicategory.Equivalence ((partLabels hC hN ι).obj b) (R.pt E))
    (j₁ : (partLabels hC hN ι).map f₁ ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv)
    (j₂ : (partLabels hC hN ι).map f₂ ≅ e₁.hom ≫ R.one T.evaluation ≫ e₀.inv)
    -- the selection of a family
    {adjc : Bicategory.Adjunction (R.one c) (R.one T.evaluation)}
    {adj' : Bicategory.Adjunction (R.one T.evaluation) (R.one c)}
    {V : R.one c ≫ R.one T.evaluation ⟶ 𝟙 (R.pt (vect k))} {Y : c ⟶ c}
    (hY : R.two Y ▷ R.one T.evaluation ≫ adj'.counit = V) (hcap : adjc.unit ≫ V = 𝟙 _)
    (hone : ∀ adj₁ : Bicategory.Adjunction (R.one c) (R.one T.evaluation),
      (∀ f : regular (vect k) ⟶ regular (vect k),
        adj₁.unit ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adj₁.unit ≫ V = 𝟙 _)
    (θA : G → (Y ⟶ Y)) {j : c ⟶ c} (σ : j ⟶ Y) [IsSplitMono σ]
    {f₀ : regular (vect k) ⟶ regular (vect k)}
    (hf₀ : adjc.unit ≫ R.two j ▷ R.one T.evaluation ≫ adj'.counit =
      (R.unit (vect k)).inv ≫ R.two f₀ ≫ (R.unit (vect k)).hom)
    (hne : finrank k ((show FGModuleCat.{0} k from
      f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0)
    (huniq : ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one T.evaluation),
      (∀ {X : c ⟶ c} (τ : l ⟶ X), τ ≠ 0 → IsSplitMono τ) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ R.two l ▷ R.one T.evaluation ≫ adj'.counit =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      (∀ f : regular (vect k) ⟶ regular (vect k),
        η ≫ V = (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from f.toFunctor.obj
            (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≤ 1) →
      (∀ γ, ∃ τ : l ⟶ Y, τ ≠ 0 ∧ τ ≫ θA γ = τ) → Nonempty (l ≅ j))
    -- the loops
    {W₁ : G → (joinIndex ⋙ collapsedCurves ⟶
      onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
    (hW₁h : ∀ γ, (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₁ γ) ≫
        headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
      pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) p ≫
        constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle)
    (hW₁t : ∀ γ, (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₁ γ) ≫
        tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
      Functor.whiskerRight joinRight curves ≫ strictHom u ≫
        constPower (model (D ⋙ truncation 2 1)) circle)
    {adjF : Bicategory.Adjunction f₂ f₁}
    (hadjF : (partLabels hC hN ι).map₂ adjF.counit = (conjugateMapCompIso (partLabels hC hN ι)
      e₀ e₁ j₁ j₂).hom ≫
      e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
        ((partLabels hC hN ι).mapId a).inv)
    {v : G → ((circleLabels hC hM).map lL ⟶ 𝟙 ((circleLabels hC hM).obj a))}
    (hval : ∀ γ {v₁ : levelPoint (pinned (diagramCells
          (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0} {e : LabelBicat hM oneLabel},
      imageAt (pinnedι _) v₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) v₁ = e.mark →
      ∃ Q : e ⟶ (circleLabels hC hM).obj a, IsInvertible Q ∧
        IsRowValue (W₁ γ) v₁
          ((arcCurve CircleValue.collapse).app (op ⦋0⦌)
            (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)))
          (Bicategory.whiskerLeft (c := (circleLabels hC hM).obj a) Q (v γ) ≫ (ρ_ Q).hom))
    (hiff : ∀ (γ : G) (κ : f₁ ⟶ f₁) (l : c ⟶ c),
      (partLabels hC hN ι).map₂ κ ≫ j₁.hom = j₁.hom ≫ (e₀.hom ◁ R.two l) ▷ e₁.inv →
      (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((circleLabels hC hM).map₂ ((isoOfCell (rowComp h₁.symm h₂.symm hlL.symm)).hom ≫
            κ ▷ f₂ ≫ adjF.counit) ≫ ((circleLabels hC hM).mapId a).hom) (v γ) ↔
        ∃ τ : l ⟶ Y, τ ≠ 0 ∧ τ ≫ θA γ = τ))
    -- the selected square
    {k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hkcol : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
        (op ⦋0⦌) k₀ =
      (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))))
    {w : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.Cell
      (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (levelMap
        (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
      (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k₀) {adjU : Bicategory.Adjunction f₁ f₂}
    (hφ : ∃ φ : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
        oneLabel).isPinned.Cell (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1))))
          (levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
          (idArr a).edge,
      IsIso φ ∧ w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) =
        φ ≫ (show (idArr a).point ⟶ (compArr f₁ f₂).point from adjU.unit))
    (hU : (partLabels hC hN ι).map₂ adjU.unit ≫ (conjugateMapCompIso (partLabels hC hN ι)
      e₀ e₁ j₁ j₂).hom =
      ((partLabels hC hN ι).mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫
        adjc.unit ▷ e₀.inv))
    (hsel : ∀ (γ : G)
      {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
      {e : LabelBicat hM oneLabel},
      imageAt (pinnedι _) u₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) u₁ = e.mark →
      ∃ (a : LabelBicat hM oneLabel) (f₀ g₀ : a ⟶ a)
        (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
          (imageAt (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) = f₀.edge)
        (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
          (imageAt (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) = g₀.edge)
        (hfx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
          (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
            (pinPoint (pointCell π 0 0))))
        (Q : e ⟶ a) (V : Q ≫ g₀ ⟶ Q),
        IsRowValue (W₁ γ) u₁
          ((arcCurve CircleValue.collapse).app (op ⦋0⦌)
            (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V ∧
        HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          (Bicategory.whiskerLeft Q (g := f₀) (h := 𝟙 a) (idleIso f₀ hfx).hom ≫
            (Bicategory.rightUnitor Q).hom)
          (Bicategory.whiskerLeft Q (g := f₀) (h := g₀)
            (HoPoint.edgeHom (p := f₀.point) (q := g₀.point)
              (imageAt (pinnedMap (diagramCellsMap
                (constPower (model (D ⋙ truncation 2 1)) circle))) k₀) hf hg : f₀ ⟶ g₀) ≫ V))
    -- the circle at a point
    {φ₀ : forgetLast ⋙ collapsedCurves ⟶ model (D ⋙ truncation 2 1)}
    {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (hφ₀ : Functor.whiskerLeft forgetLast CircleValue.collapse ≫ φ₀ = strictHom u)
    (hWh : W₀ ≫ headRestrict (model (D ⋙ truncation 2 1)) =
      pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) p)
    (hWt : W₀ ≫ tailRestrict (model (D ⋙ truncation 2 1)) =
      Functor.whiskerRight joinRight collapsedCurves ≫ φ₀)
    {ζ : (collapsedCurves.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌}
    (hq : ∀ {T : SSet.{0}} (k : T ⟶ emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))),
      k ≫ emptyCurves.ι.app _ ≫ curves.map (rowBack 1 0) ≫ CircleValue.collapse.app _ =
        SSet.const ((collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ))
    {d : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 1}
    {Φ : (closedArcs : SSet.{0}) ⟶
      arrowsInto (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) d}
    (hτ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model (D ⋙ truncation 2 1)))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hτc : (Φ ≫ hoPullback.snd _ _) ≫
        squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    {q₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    (hq₀h : imageAt (pinnedι _) q₀ = headValue
      ((unitVertices (D ⋙ truncation 2 1) p).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0)
    {Fa : a ⟶ a} (hFa : Fa.edge = d)
    (hFab : IsBoundary W₀ q₀ ((collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ)
      (pinPoint (pointCell π 0 0)) Fa.edge)
    (hcls : ∀ t : (closedArcs : SSet.{0}) _⦋0⦌, ∃ l : a ⟶ a,
      l.edge = (Φ ≫ hoPullback.snd _ _).app _ t ∧
      ∃ V : Fa ≫ l ⟶ Fa, IsRowValue W₀ q₀ ((arcCurve CircleValue.collapse).app _ t) V ∧
        ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
            l.edge d) _⦋0⦌,
          (sourceIncl (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) d l.edge).app _ r =
              Φ.app _ t →
          ∀ v : l ⟶ Fa, HoPoint.arrow v = ⟨l.edge, d, SSet.π₀.mk r⟩ →
            ∃ ι : 𝟙 a ≅ Fa,
              v = (Bicategory.leftUnitor l).inv ≫ Bicategory.whiskerRight ι.hom l ≫ V)
    (hx : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
        (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) d _).app (op ⦋0⦌) r =
          Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)) →
      ∀ v : (⟨edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2⟩ : HoPoint
          ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
            oneLabel).isPinned.segal 1)) ⟶ ⟨d⟩,
        HoPoint.arrow v =
            ⟨edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2, d,
              SSet.π₀.mk r⟩ →
        ∃ (x : a ⟶ a) (ψ : f₁ ≫ f₂ ⟶ x)
          (o : x.point ⟶ (⟨d⟩ : HoPoint ((isMarked_label
            (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.segal 1)))
          (t : (partLabels hC hN ι).map x ≅ e₀.hom ≫ 𝟙 _ ≫ e₀.inv),
          IsIso o ∧
          v = bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
              (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) ≫
            (show (f₁ ≫ f₂).point ⟶ x.point from ψ) ≫ o ∧
          (partLabels hC hN ι).map₂ ψ ≫ t.hom =
            (conjugateMapCompIso (partLabels hC hN ι) e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (V ▷ e₀.inv))
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
    (hWl : (mapSpace.precomp levelInclusion (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice)
        (model _)).app (op ⦋0⦌) ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u))
    (hWe : (mapSpace.precomp orientedEmpty.ι (model _)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
      (mapSpace.precomp (toPoint orientedEmpty.toDiagram) (model _)).app (op ⦋0⦌)
        (mapSpace.ofHom π)) :
    ∀ {k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      imageAt (pinnedι _) k' = cornerBox (oldCorner (oldPart (minimumConfiguration W))) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) k' =
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) k₀ →
      HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
        HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k₀ →
      SSet.π₀.mk (((strictHom W).app _).app (op ⦋0⦌) sphereMember) =
          SSet.π₀.mk (pointCell π 1 1) ∧
      ∀ {o : (D.obj oneLabel).Obj} {u' v' : ((D.obj oneLabel).homSpace o o).Obj}
      (d : (((D.obj oneLabel).homSpace o o).homSpace u' v').Obj)
      (b g₁ : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj),
      HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) d g₁ →
      ∀ {hC' : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
        {p₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
        {kl kb : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
      imageAt (pinnedι _) kl = ((strictHom W).app _).app (op ⦋0⦌) lowerMember →
      imageAt (pinnedι _) kb = ((strictHom W).app _).app (op ⦋0⦌) upperMember →
      imageAt (pinnedι _) p₀ = pointCell π 0 0 →
      markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
        ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) kl = (idleColumn p₀, idleColumn p₀) →
      (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
          (op ⦋0⦌) kb = (idleColumn p₀, idleColumn p₀) →
      ∀ {U V U' V' : HoPoint ((isMarked_label hC' oneLabel).isPinned.segal 1)}
        (iu : U ≅ U') (iv : V ≅ V') (x : U' ⟶ V') (y n : V' ⟶ U'),
      HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D) →
      HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b)).map (modelLabels D) →
      HoPoint.arrow n = (labelArrow D (appendObj ⦋0⦌ _ g₁)).map (modelLabels D) →
      HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl →
      HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb →
      ∀ {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
        {e a : LabelBicat hM oneLabel} {F G₀ : a ⟶ a},
      imageAt (pinnedι _) u₁ = headValue (unitHead circle D p 1) 0 →
      markOf (pinnedMark _) u₁ = e.mark →
      ∀ (hfx : F.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (mapPoint
          (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) p₀))
        {Kd : F ⟶ G₀} {Kb Kn : G₀ ⟶ F},
      cellArrowOf hM Kd = (HoPoint.arrow (iu.hom ≫ x ≫ iv.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      cellArrowOf hM Kb = (HoPoint.arrow (iv.hom ≫ y ≫ iu.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      cellArrowOf hM Kn = (HoPoint.arrow (iv.hom ≫ n ≫ iu.inv)).map ((pinnedMap
        (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))).app (op ⦋1⦌)) →
      ∀ (v : G → (G₀ ⟶ F)),
      (∀ g, ∃ (Q : e ⟶ a) (V₁ : Q ≫ G₀ ⟶ Q), IsInvertible Q ∧
        IsBoundary (W₁ g) u₁
          (((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
            HigherCat.pointVertex)
          (mapPoint (pinnedMap (diagramCellsMap
            (constPower (model (D ⋙ truncation 2 1)) circle))) p₀) Q.edge ∧
        IsRowValue (W₁ g) u₁ ((CircleValue.collapse.app _).app (op ⦋0⦌)
          ((rowCurves 1 1).app (op ⦋0⦌)
          (((fieldBord (structureClassType 2 (Signs 2))).map
            (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).app (op ⦋0⦌) lowerMember))) V₁ ∧
        Bicategory.whiskerLeft Q (g := G₀) (h := 𝟙 a) (v g ≫ (idleIso F hfx).hom) ≫
          (Bicategory.rightUnitor Q).hom = V₁) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (𝟙 F) (Kd ≫ v g)) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) (v g) Kb) →
      (∀ g, HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) Kn (v g)) →
      hoCat.homMk g₁ = hoCat.homMk b := by
  intro k' hk' hcol harr
  have hkv : ∀ j : Fin 2, columnAt j k' = idleColumn (pinPoint (pointCell π 0 0)) := fun j ↦ by
    fin_cases j
    · exact congrArg Prod.fst (hcol.trans hkcol)
    · exact congrArg Prod.snd (hcol.trans hkcol)
  have hG₀ : orientedEmpty.ι ≫ strictHom W = toPoint orientedEmpty.toDiagram ≫ π := by
    have e := hWe
    rw [← ofHom_strictHom, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom] at e
    exact mapSpace.ofHom_injective e
  have h : levelInclusion ≫ strictHom W =
      Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom u := by
    simpa only [Category.comp_id] using levelInclusion_strictHom_comp hWl (𝟙 _)
  let ψ := constPower (model (D ⋙ truncation 2 1)) circle
  have hψ := levelInclusion_strictHom_comp hWl ψ
  have hk := imageAt_eq_value_minimumMember hk'
  have hC₂ := Local.isSymmetricMonoidalComplete_curry_model hC
  -- the theory at a point, on the curves
  have hW₀ : IsStrictBoundary (strictHom u)
      (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₀) 1
      ((unitVertices (D ⋙ truncation 2 1) p).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) := by
    refine isStrictBoundary_of_eq _ _ _ ?_ ?_ 1
    · rw [Category.assoc, hWh, ← Category.assoc, CircleValue.pointFrom_unique
        (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ pointFrom _)]
    · rw [Category.assoc, hWt, ← hφ₀]
      ext d : 2
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ₀.app d) (CircleValue.collapse.naturality _).symm).trans
          (Category.assoc _ _ _))
  -- curves without points at the boundary of the point
  have hζ : ((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)
      HigherCat.pointVertex = (collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌) ζ := by
    obtain ⟨κ⟩ : Nonempty ((emptyLines.obj (lineIndex 0 ⦋0⦌)) _⦋0⦌) :=
      ⟨(CircleValue.unitLines.app _).app (op ⦋0⦌) HigherCat.pointVertex⟩
    have hκ : (Rotation.emptyPart (frameType 1 1)).Mem
        (labelCut (SegalGamma.unitHom oneLabel : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) κ.1) :=
      (Rotation.emptyPart (frameType 1 1)).mem_app _ κ.2
    have hline : CircleValue.rowLine 1 0 ≫ rowBack 1 0 = 𝟙 _ := by
      refine Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
      fin_cases i
      exact Category.comp_id (𝟙 ⦋0⦌)
    let y : (emptyCurves.toDiagram.obj (Local.Index.mk 1 (cellIndex 0 0))) _⦋0⦌ :=
      ⟨(curves.map (CircleValue.rowLine 1 0)).app (op ⦋0⦌) _,
        (Rotation.emptyPart (frameType 1 1)).mem_app (CircleValue.rowLine 1 0) hκ⟩
    have e := hq (T := Δ[0]) (SSet.const y)
    rw [SSet.const_comp] at e
    refine Eq.trans ?_ (HigherCat.eq_of_const_eq e)
    have hline' : (curves.map (rowBack 1 0)).app (op ⦋0⦌)
        ((curves.map (CircleValue.rowLine 1 0)).app (op ⦋0⦌)
          (labelCut (SegalGamma.unitHom oneLabel : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) κ.1)) =
        labelCut (SegalGamma.unitHom oneLabel : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) κ.1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((curves.map_comp _ _).symm.trans
        ((congrArg curves.map hline).trans (curves.map_id _))) (op ⦋0⦌)) _).trans rfl
    refine Eq.trans ?_ (congrArg ((CircleValue.collapse.app
      (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌)) hline'.symm)
    refine Eq.symm ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.condition (f := (Rotation.emptyPart (frameType 1 1)).ι)
        (g := toPointLines emptyLines)) (lineIndex 1 ⦋0⦌)) (op ⦋0⦌))
      (⟨_, hκ⟩ : (emptyLines.obj (lineIndex 1 ⦋0⦌)) _⦋0⦌)).trans ?_)
    exact congrArg (((pushout.inr _ _ : pointLines ⟶ collapsedCurves).app
      (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  have hFinv : CobordismLow.DimensionTwo.DualPart.IsInvertible Fa :=
      IsBoundary.isInvertible_of_labelCut
    (SegalGamma.unitHom oneLabel : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) hFab
  rw [← hζ] at hFab
  -- the frame
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hl : ∀ {X : c ⟶ c} (τ : 𝟙 c ⟶ X), τ ≠ 0 → IsSplitMono τ := fun τ hτ0 ↦
    Boundary.isSplitMono_of_ne_zero R T
      (Separable.isSeparable_product T hV.separable (FinTensorCat.isSeparable_mop _ hV.separable))
      (Dualizable.exists_eq_smul_id_product T hV.scalar
        (Dualizable.exists_eq_smul_id_mop hV.scalar))
      hV.scalar adjc ⟨λ_ (𝟙 c)⟩ ⟨λ_ (𝟙 c)⟩ hτ0
  obtain ⟨φ, _, hφ⟩ := hφ
  obtain ⟨zl, zu, Fr, g, g₀, hgu, hfu, hfx', β, γ, θ, adj₂, hθ, hzl, hzu, hlv, huv, hfl, hgl,
      ⟨hg₀L, hβ⟩, hup, hval', hfix, hsphere, hmain⟩ :=
    exists_frames_homMk_eq P hD hFc hι (hC := hC) R hR h hG₀ hu hcut
      (q := CircleValue.collapse) (r := pushout.inr _ _) pushout.condition hd hL hLp ha adjF h₁ h₂
      hk hkv (edgeOf_self _) (hw.trans harr.symm) hφ hW₀ hq₀h hFinv hFab e₀ e₁ j₁ hl
  suffices hone' : adjU.unit ≫ θ ≫ adj₂.counit = 𝟙 _ from
    ⟨hsphere hone', fun {o u' v'} d' b' g₁ hadj {hC' p₀ kl kb} hkl hkb hp₀ hm₀ hcl hcb
      {U₀ V₀ U' V'} iu iv x y n hx' hy' _ hxl hyb ↦ by
      intros
      exact hmain hone' d' b' g₁ hadj hkl hkb hp₀ hm₀ hcl hcb iu iv x y hx' hy' hxl hyb⟩
  have hedge : ∀ {X₁ X₂ : a ⟶ a}, X₁.edge = X₂.edge → X₁ = X₂ := fun {X₁ X₂} e ↦ by
    obtain ⟨_, _, _⟩ := X₁
    obtain ⟨_, _, _⟩ := X₂
    subst e
    rfl
  obtain rfl : g₀ = lL := hedge (hg₀L.symm.trans hlL.symm)
  have hβ' : β.hom = (isoOfCell (rowComp h₁.symm h₂.symm hlL.symm)).hom :=
    hβ.trans (isoOfCell_rowComp_hom h₁.symm h₂.symm hlL.symm).symm
  -- the fixed cell over the circle
  obtain ⟨l, hle, V₀, hV₀, hclsl⟩ := hcls (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))
  have hlong := arcEdge_topCut hcut planeVertex hL hLp (Φ ≫ hoPullback.snd _ _) hτ hτc
  obtain rfl : l = g₀ := hedge ((hle.trans hlong).trans hg₀L)
  obtain ⟨x₁, χ, hθχ, t, hχ⟩ := exists_fixed_circleCell h₁ h₂ hg₀L hFa hlong hclsl
    (fun x χ ↦ ∃ t : (partLabels hC hN ι).map x ≅ e₀.hom ≫ 𝟙 _ ≫ e₀.inv,
      (partLabels hC hN ι).map₂ χ ≫ t.hom =
      (conjugateMapCompIso (partLabels hC hN ι) e₀ e₁ j₁ j₂).hom ≫ e₀.hom ◁ (V ▷ e₀.inv))
    (fun r hr v hv ↦ by
      obtain ⟨x, χ, o, t, ho, hvx, hχ⟩ := hx r hr v hv
      exact ⟨x, χ, o, ho, hvx, t, hχ⟩)
    hβ (fun ι' {x} χ o _ e ↦ hfix hW₀ hq₀h hFab hV₀ ι' χ o e)
  -- the upper side is selected
  refine unit_comp_movedCounit_eq_id_of_selection (hMAK := hMA) P hD hFc hι T e₀ e₁ j₁ j₂ hU hadjF
    hY hcap hone θA σ hf₀ hne huniq β (v := v)
    (fun γ₀ κ l hκ e ↦ (hiff γ₀ κ l hκ).1 (by rw [← hβ']; exact e)) t hχ hθχ γ hup fun γ₀ ↦ ?_
  have hF := CobordismLow.DimensionOne.isInjectivelyFibrant_power (L := circle)
    (Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC))
  let z₀ : (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit SSet.{0}) ⟶
      onLevels colLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle) :=
    unitVertices (D ⋙ truncation 2 1) p ≫
      constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle
  obtain ⟨Uh, uu, hUh, huu, huue, huN⟩ := exists_headPins hM z₀
  obtain ⟨a₀, fs, gs, hfs, hgs, hfsx, Qs, Vs, hVs, hsels⟩ := hsel γ₀ (huu 1) (huue 1)
  obtain ⟨Q, hQ, hw₀⟩ := hval γ₀ (huu 1) (huue 1)
  have hW : IsStrictBoundary (strictHom u ≫ ψ)
      (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ W₁ γ₀) 1 (unitHead circle D p 1) :=
    isStrictBoundary_of_eq _ _ z₀ (hW₁h γ₀) (hW₁t γ₀) 1
  have hpins : ∀ (z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌),
      ∃ Z : ((orientedMembers hψ 1).Pins 1 1) _⦋0⦌,
        (pullback.snd _ _ : (orientedMembers hψ 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) Z =
          (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z := fun z ↦ by
    obtain ⟨Z, -, hZ⟩ := (orientedMembers hψ 1).exists_pins
      ((imageAt_pinnedι_pinnedMap _ _).trans (congrArg (imageAt (diagramCellsMap ψ))
        ((orientedMembers h 1).imageAt_fst_eq_value z)))
    exact ⟨Z, hZ⟩
  obtain ⟨Zl, hZl⟩ := hpins zl
  obtain ⟨Zu, hZu⟩ := hpins zu
  have hsq := fun Z Z' hZ hZ' ↦ hasSquareTwoCells_sides_of_constPower (hMA := hMA) hD hd hG₀ hψ
    (r := pushout.inr _ _) pushout.condition (hW₁h γ₀) (hW₁t γ₀) hUh huu huue huN hF
    (fun x y ↦ Boundary.hasCyclicClassesAt_circle P hD hFc hι x y) hk hcol harr hkcol hfs hgs hfsx
    hVs hsels (z := Z) (z' := Z') hZ hZ'
  obtain ⟨zk, -, hzk⟩ := (orientedMembers h 1).exists_pins hk
  exact hasTwoCells_upper_of_selected hC hF ψ h hψ hG₀ (r := pushout.inr _ _) pushout.condition hW
    (huu 1) (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
    (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D)) hzl hzu hzk hlv huv hfl hgl
    hgu hfu hfx' ((congrArg startOf hlL).trans ((IsPinned.levelMap_levelMap (by decide) L).trans
      (hLp 0))) (huue 1)
    (fun Z hZ ↦ (hsq Z Zu hZ (hZu.trans hzu)).1) (fun Z hZ ↦ (hsq Zl Z (hZl.trans hzl) hZ).2) γ
    (fun {Q'} hQb V V' hV hV' ↦ hval' ψ hW (huu 1) hQb V V' hV hV') hQ hw₀

end FusionFieldTheory.Extension
