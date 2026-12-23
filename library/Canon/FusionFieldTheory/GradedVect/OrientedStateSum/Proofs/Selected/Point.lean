/-
The selected point at a part together with the data which select it.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.ArcBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Cap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.LiftFamily
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SecondRegular
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedPoint

/-!
# The data of the selected point

The selected cap of a plane theory at a part of the target, as in the fixed point of the rotations
at `Vec_G^ω`, with everything which selects it: the cap at the regular boundary with the
translations of the two factors, the halves of its circle with their classes, the loops of the
halves with the label they fix, and the family along the loops by whose values on the arc the
square of the cap is selected. Over all lifts the family has one cell on that arc, which with the
square selects the idle comparison along every loop and inverts it at the member.

## Main results

* `FusionFieldTheory.SelectedPointData`: the selected point with its data.
* `FusionFieldTheory.exists_selectedPointData`: **it exists.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherBord Canon.Bordism CobordismLow
open TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeCap planeCapBoundary planeVertex edgeRows edgeColumns
  isSymmetricMonoidalComplete_edge_model)
open FusionFieldTheory.Extension (targetMap modelMap levelInclusion orientedSlice upperEdge
  lowerEdge boundarySlices minimumConfiguration startOf_upperEdge)
open FusionFieldTheory.Dualizable (labelReading TCReading)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex joinRight lifts proj)
open FusionFieldTheory.CircleValue (collapsedCurves pointFrom unitVertices headRestrict
  tailRestrict arcCurve powerAt constPower_powerAt)
open FusionFieldTheory.Extension (HasTwoCells IsRowValue headValue idleIso targetHom
  targetMap_section_obj)
open CobordismLow.DimensionOne (constPower)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hA : IsSymmetricMonoidalComplete A) (P : TCPresentation k A)
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)) (hD : HasDuals (D ⋙ truncation 2 1))
  (hD₃ : IsSymmetricMonoidalComplete D) {Fc : Set (Dualizable.EdgeClasses A)}
  (hFc : Fc ⊆ Dualizable.separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ Dualizable.HasEdgesIn Fc m K z)
  (hF : ∀ n K, IsComponentInclusion (((Functor.whiskerRight ι (truncation 2 1)).app n).app K))
  (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
    ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
  (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (hreg : regularFields ≫ g = forgetColour ≫ strictHom u)
  {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) {E : FinTensorCat.{0, 0, 1} k}
  (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {x₀ : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0}
  (hel : HasAdjointElbows (Local.isSymmetricMonoidalComplete_curry_model hC) x₀)
  (hx₀ : SSet.π₀.mk ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
      hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj ⟨x₀⟩).mark =
    SSet.π₀.mk ((toModelReading hN (labelReading P hA₂)).pt (VecG.finTensorCat k ω)).mark)


/-- The map of the labels of the part to those of the target. -/
abbrev partLabels
    (hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)) (ι : D ⟶ A) :=
  targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
    (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel

/-- The labels read as constant families over the circle. -/
abbrev circleLabels (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)) :=
  targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
    (isSymmetricMonoidalComplete_modelPower circle hC)
    (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) circle)) oneLabel

/-- The labels read as constant families over a space of parameters. -/
abbrev powerLabels (S : SSet.{0}) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)) :=
  targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
    (isSymmetricMonoidalComplete_modelPower S hC)
    (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel

/-- A square read as a constant family of squares over the circle. -/
abbrev circleSquare
    (k₀ : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌) :=
  imageAt (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle))) k₀

variable (u g π) in
/-- A selected point: a cap at the regular boundary with halves of its circle and a selection by
loops, the collapsed family restricted along the loops with its values on the arc, and a cap of a
plane theory which they select, at which the loop of one turn bounds, the sides of every oriented
theory over the curves are adjoint and its sphere has value one. -/
structure SelectedPointData
    (pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    (L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2)
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    (c : FinBimodCat k (FinTensorCat.vect k) E) where
  /-- The unit over no labels. -/
  origin : LabelBicat hN noLabel
  /-- The cap at the regular boundary. -/
  cap : Boundary.RegularCap (toModelReading hN (labelReading P hA₂)) T c origin
  /-- The coevaluation is left adjoint to the evaluation. -/
  adj : cap.reading.one c ⊣ cap.reading.one T.evaluation
  /-- The halves of its circle. -/
  halves : Boundary.CircleHalves T cap.reading adj cap.circle cap.cupCell
  /-- The loops of the circle. -/
  loop : G → (halves.left ≫ halves.right ⟶ halves.left ≫ halves.right)
  /-- The selection. -/
  selection : Boundary.LoopSelection halves loop
  /-- The first end of the short edges is the unit. -/
  e₀ : Bicategory.Equivalence ((partLabels hN hC ι).obj a)
    (cap.x (FinTensorCat.vect k))
  /-- The second end is the object of the pair. -/
  e₁ : Bicategory.Equivalence ((partLabels hN hC ι).obj b) (cap.x E)
  /-- The first short edge is the coevaluation. -/
  j₁ : (partLabels hN hC ι).map f₁ ≅
    (e₀.hom ≫ cap.reading.one c) ≫ e₁.inv
  /-- The second short edge is the evaluation. -/
  j₂ : (partLabels hN hC ι).map f₂ ≅
    e₁.hom ≫ cap.reading.one T.evaluation ≫ e₀.inv
  /-- The long edge. -/
  long : a ⟶ a
  long_edge : long.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2
  /-- The family of all lifts with its loops. -/
  lifting : LiftFamily u pp G
  /-- The pinned edge of the member is, up to invertible ends, the image of a 1-morphism under the
  unit over the regular boundary. -/
  base_regular : ∃ (a' : LabelBicat hC oneLabel)
      (fl : Codiagonal.unitLabel pp hC oneLabel ⟶ a')
      (f : (⟨Codiagonal.sourceMark (Functor.curry.obj (model (D ⋙ truncation 2 1)))
          (CircleValue.modelUnit pp)⟩ :
          LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) ((1 : ℕ) : SegalGamma)) ⟶
        ⟨Codiagonal.targetMark (Functor.curry.obj (model (D ⋙ truncation 2 1)))
          (CircleValue.rowPoint (CircleValue.rowTrack (strictHom u)))⟩)
      (D₀ : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC)
          (Extension.toModel (D ⋙ truncation 2 1)) ((1 : ℕ) : SegalGamma)).obj
            (Codiagonal.unitLabel pp hC ((1 : ℕ) : SegalGamma)) ⟶ _)
      (D₁ : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC)
          (Extension.toModel (D ⋙ truncation 2 1)) ((1 : ℕ) : SegalGamma)).obj a' ⟶ _)
      (il : (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
          (Codiagonal.unitLabel pp hC oneLabel) ⟶
        (labelReading P hA₂).pt (FinTensorCat.vect k))
      (jl : (labelReading P hA₂).pt (VecG.finTensorCat k ω) ⟶
        (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj a'),
    f.edge = (CircleValue.pinnedValue lifting.values lifting.values_head lifting.values_tail ≫
        Codiagonal.edgePins _ _ _).app (op ⦋0⦌) lifting.base ∧
      IsInvertible D₀ ∧ IsInvertible D₁ ∧
      Nonempty ((Extension.targetHom (Extension.toModel (D ⋙ truncation 2 1)) rfl rfl).obj fl ≫
        D₁ ≅ D₀ ≫ f) ∧
      IsInvertible il ∧ IsInvertible jl ∧
      Nonempty ((targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map fl ≅
        il ≫ (labelReading P hA₂).one (vectRegular (VecG.finTensorCat k ω)) ≫ jl)
  /-- A 1-morphism over the values at a downward point is, between invertible 1-morphisms, the
  second boundary of the cap. -/
  second_regular : ∀ {n : CobordismLow.DimensionOne.Lists.Name}
      {d : (CobordismLow.DimensionOne.openBord.obj
        (CobordismLow.DimensionOne.Index.mk 1 0)) _⦋0⦌},
    (CobordismLow.DimensionOne.toListBord.app _).app (op ⦋0⦌) d =
        CobordismLow.DimensionOne.Lists.familyVertex
          (CobordismLow.DimensionOne.Lists.singlePoint false n) →
    ∀ {x y : LabelBicat hN oneLabel} {f : x ⟶ y},
    SSet.π₀.mk (mapPoint (pinnedι (labelCells (model (A ⋙ truncation 2 1)) 1)) f.edge) =
        SSet.π₀.mk ((CircleValue.familyAt (lifting.values ≫ Functor.whiskerLeft
            (onLevels shiftLevels) (Canon.InjectiveReplacement.map
              (Functor.uncurry.map (Functor.whiskerRight ι (truncation 2 1))))) 1
          (CircleValue.pointAt ((CircleValue.openCurves.app _).app (op ⦋0⦌) d))).app (op ⦋0⦌)
            lifting.base) →
    ∃ (U : cap.x (FinTensorCat.vect k) ⟶ x)
      (V : y ⟶ cap.x (VecG.finTensorCat k ω).mop),
      IsInvertible U ∧ IsInvertible V ∧ Nonempty (U ≫ f ≫ V ≅ cap.v)
  /-- The family along the loops. -/
  family : G → (joinIndex ⋙ collapsedCurves ⟶
    onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom circle))
  family_eq : ∀ γ, family γ = lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
    (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (lifting.loop γ)))
  family_head : ∀ γ, (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ family γ) ≫
      headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
    pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) pp ≫
      constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) circle
  family_tail : ∀ γ, (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ family γ) ≫
      tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom circle) =
    Functor.whiskerRight joinRight CircleValue.curves ≫ strictHom u ≫
      constPower (model (D ⋙ truncation 2 1)) circle
  /-- The counit of the short edges. -/
  adjF : Bicategory.Adjunction f₂ f₁
  adjF_counit : (partLabels hN hC ι).map₂ adjF.counit =
    (conjugateMapCompIso (partLabels hN hC ι) e₀ e₁ j₁ j₂).hom ≫
      e₀.hom ◁ (halves.adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
        ((partLabels hN hC ι).mapId a).inv
  /-- The values of the family on the arc of the cap. -/
  arc : G → ((circleLabels hC).map long ⟶
    𝟙 ((circleLabels hC).obj a))
  rowValue : ∀ γ
    {v₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
    {e : LabelBicat (isSymmetricMonoidalComplete_modelPower circle hC) oneLabel},
    imageAt (pinnedι _) v₁ = headValue (Extension.unitHead circle D pp 1) 0 →
    markOf (pinnedMark _) v₁ = e.mark →
    ∃ Q : e ⟶ (circleLabels hC).obj a,
      DimensionTwo.DualPart.IsInvertible Q ∧
      IsRowValue (family γ) v₁
        ((arcCurve CircleValue.collapse).app (op ⦋0⦌)
          (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)))
        (Bicategory.whiskerLeft (c := (circleLabels hC).obj a) Q (arc γ) ≫ (ρ_ Q).hom)
  arc_iff : ∀ (γ : G) (κ : f₁ ⟶ f₁) (l : c ⟶ c),
    (partLabels hN hC ι).map₂ κ ≫ j₁.hom =
        j₁.hom ≫ (e₀.hom ◁ cap.reading.two l) ▷ e₁.inv →
      (HasTwoCells (isSymmetricMonoidalComplete_modelPower circle
        (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
          (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
          ((circleLabels hC).map₂
            ((isoOfCell (Extension.rowComp h₁.symm h₂.symm long_edge.symm)).hom ≫
              κ ▷ f₂ ≫ adjF.counit) ≫ ((circleLabels hC).mapId a).hom) (arc γ) ↔
        ∃ σ : l ⟶ halves.left ≫ halves.right, σ ≠ 0 ∧ σ ≫ loop γ = σ)
  /-- The cap of the plane theory. -/
  corner : (mapSpace (Local.part Local.pairCorner).toDiagram (model (D ⋙ truncation 2 1))) _⦋0⦌
  /-- Its square. -/
  square : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌
  square_image :
    imageAt (pinnedι (diagramCells (model (D ⋙ truncation 2 1)))) square = cornerBox corner
  square_columns : (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
      (op ⦋0⦌) square =
    (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0)))
  /-- The cell of the square. -/
  cell : (isMarked_pinned
    (isSegalSpace_cells_row (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
    (isSegalSpace_cells_column
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
      (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (levelMap
        (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
      (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)
  cell_arrow : HoPoint.arrow cell = HoArrow.ofEdge square
  /-- The unit of the short edges under the square. -/
  adjU : f₁ ⊣ f₂
  cell_unit : ∃ φ : (isMarked_pinned
      (isSegalSpace_cells_row (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (levelMap
          (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
        (idArr a).edge,
    IsIso φ ∧ cell ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide)
      (by decide) (eqToHom (congrArg HoPoint.mk h₁.symm))
        (eqToHom (congrArg HoPoint.mk h₂.symm)) = φ ≫ adjU.unit
  adjU_unit : (partLabels hN hC ι).map₂ adjU.unit ≫
      (conjugateMapCompIso (partLabels hN hC ι) e₀ e₁ j₁ j₂).hom =
    ((partLabels hN hC ι).mapId a).hom ≫
      e₀.unit.hom ≫ e₀.hom ◁ ((λ_ e₀.inv).inv ≫ selection.cap.unit ▷ e₀.inv)
  selects : ∀ (γ : G)
    {v₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
    {e : LabelBicat (isSymmetricMonoidalComplete_modelPower circle hC) oneLabel},
    imageAt (pinnedι _) v₁ = headValue (Extension.unitHead circle D pp 1) 0 →
    markOf (pinnedMark _) v₁ = e.mark →
    ∃ (a' : LabelBicat (isSymmetricMonoidalComplete_modelPower circle hC) oneLabel)
          (f₀ g₀ : a' ⟶ a')
      (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
        (circleSquare square) = f₀.edge)
      (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
        (circleSquare square) = g₀.edge)
      (hfx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
        (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
          (pinPoint (pointCell π 0 0))))
      (Q : e ⟶ a') (V : Q ≫ g₀ ⟶ Q),
      IsRowValue (family γ) v₁
        ((arcCurve CircleValue.collapse).app (op ⦋0⦌)
          (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V ∧
      HasTwoCells (isSymmetricMonoidalComplete_modelPower circle
        (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        (Bicategory.whiskerLeft Q (g := f₀) (h := 𝟙 a') (idleIso f₀ hfx).hom ≫ (ρ_ Q).hom)
        (Bicategory.whiskerLeft Q (g := f₀) (h := g₀)
          (HoPoint.edgeHom (p := f₀.point) (q := g₀.point)
            (circleSquare square) hf hg :
            f₀ ⟶ g₀) ≫ V)
  /-- The bottom of the square, a degenerate edge. -/
  bottom : a ⟶ a
  bottom_edge : bottom.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
    (pinPoint (pointCell π 0 0))
  /-- The square as a cell into the long edge. -/
  squareCell : bottom ⟶ long
  squareCell_arrow : cellArrowOf (Local.isSymmetricMonoidalComplete_curry_model hC) squareCell =
    HoArrow.ofEdge square
  /-- The value of the family over all lifts on the arc of the cap. -/
  arcBase : (powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC).map long ⟶
    𝟙 ((powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC).obj a)
  arcBase_rowValue : ∃ (q : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0)
      (P : (powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC).obj a ⟶
        (powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC).obj a),
    imageAt (pinnedι _) q = headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0 ∧
    markOf (pinnedMark (diagramCells (model (D ⋙ truncation 2 1)))) q = a.mark ∧
    DimensionTwo.DualPart.IsInvertible P ∧
    IsRowValue lifting.collapsed (Extension.targetPin (constPower (model (D ⋙ truncation 2 1))
        (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))) (m := 1) q)
      ((arcCurve CircleValue.collapse).app (op ⦋0⦌)
        (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)))
      (Bicategory.whiskerLeft
        (c := (powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC).obj a) P arcBase ≫
          (ρ_ P).hom)
  selects_arcBase : ∀ γ : G,
    let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
    let Tm := targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
      (isSymmetricMonoidalComplete_modelPower circle hC) (Functor.curry.map
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (lifting.loop γ)))) oneLabel
    HasTwoCells (isSymmetricMonoidalComplete_modelPower circle
        (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
      (Tm.map₂ (Φ.map₂ (idleIso bottom bottom_edge).hom ≫ (Φ.mapId a).hom))
      (Tm.map₂ (Φ.map₂ squareCell ≫ arcBase))
  /-- At the member the square followed by this value is inverted. -/
  isIso_arcBase : IsIso ((targetHom
    (hC := isSymmetricMonoidalComplete_modelPower _ hC)
    (hC' := Local.isSymmetricMonoidalComplete_curry_model hC)
    (Functor.curry.map (powerAt lifting.base (model (D ⋙ truncation 2 1))))
    (targetMap_section_obj (constPower_powerAt lifting.base) a)
    (targetMap_section_obj (constPower_powerAt lifting.base) a)).map
      ((powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC).map₂ squareCell ≫
        arcBase))
  /-- At the member the values on the two short arcs of the cap are the two halves of its
  circle. -/
  shortArcs : ∃ (q : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0)
      (Fa : a ⟶ a) (F₁ R₁ : a ⟶ b) (w : Fa ≫ R₁ ≅ F₁) (cf : f₁ ⟶ R₁) (cg : R₁ ≫ f₂ ⟶ 𝟙 a)
      (m : (partLabels hN hC ι).map R₁ ≅ (e₀.hom ≫ cap.reading.one (vectRegular E)) ≫ e₁.inv),
    imageAt (pinnedι _) q = headValue
      ((unitVertices (D ⋙ truncation 2 1) pp).app (Local.Index.mk 1 (cellIndex 0 0)) ≫
        (model (D ⋙ truncation 2 1)).map (CircleValue.headCell 1 0 0)) 0 ∧
    markOf (pinnedMark (diagramCells (model (D ⋙ truncation 2 1)))) q = a.mark ∧
    DimensionTwo.DualPart.IsInvertible Fa ∧
    IsRowValue (lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (powerAt lifting.base (model (D ⋙ truncation 2 1)))) q
      (Extension.cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (Fa ◁ cf ≫ w.hom) ∧
    IsRowValue (lifting.collapsed ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (powerAt lifting.base (model (D ⋙ truncation 2 1)))) q
      (Extension.cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve CircleValue.collapse planeVertex))
      (w.inv ▷ f₂ ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom) ∧
    (partLabels hN hC ι).map₂ cf ≫ m.hom =
      j₁.hom ≫ (e₀.hom ◁ cap.reading.two halves.left) ▷ e₁.inv ∧
    (partLabels hN hC ι).map₂ cg ≫ ((partLabels hN hC ι).mapId a).hom ≫ e₀.unit.hom ≫
        e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso (partLabels hN hC ι) e₀ e₁ m j₂).hom ≫ e₀.hom ◁
        ((cap.reading.two halves.right ▷ cap.reading.one T.evaluation ≫ halves.adj'.counit) ▷
          e₀.inv)
  corner_boundary : (cornerBoundaryMap (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) corner =
    (mapSpace.precomp (planeCapBoundary planeVertex) (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
      (mapSpace.ofHom g)
  /-- The plane theory. -/
  plane : fieldBord (frameType 2 2) ⟶ model (D ⋙ truncation 2 1)
  plane_regular : planeRegular.ι ≫ plane = g
  plane_boundary : (cornerBoundaryMap (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCap planeVertex) (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
        (mapSpace.ofHom plane)) =
    (mapSpace.precomp (planeCapBoundary planeVertex) (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
      (mapSpace.ofHom g)
  plane_restrict : (restrictFields (D ⋙ truncation 2 1)).app (op ⦋0⦌) ((Bridge.coherentNatIso _
      (Functor.uncurry.obj (D ⋙ truncation 2 1))).inv.app (op ⦋0⦌) (mapSpace.ofHom plane)) =
    (forgetColourTheory (D ⋙ truncation 2 1)).app (op ⦋0⦌) u
  plane_cap :
    SSet.π₀.mk (strictVertex (cornerBoundaryMap (model (D ⋙ truncation 2 1))) _ plane_boundary) =
      SSet.π₀.mk
        (strictVertex (cornerBoundaryMap (model (D ⋙ truncation 2 1))) corner corner_boundary)
  nullTurn : letI := fieldsFibreModObj (D ⋙ truncation 2 1) u
    IsNullTurn (orbitAt planeRotations
        (strictVertex (restrictFields (D ⋙ truncation 2 1)) _ plane_restrict) ≫
      discFibreEvaluation (D ⋙ truncation 2 1) u)
  sphere :
    ∀ (W : (coherentNat (fieldBord (structureClassType 2 (Extension.Signs 2)))
        (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌),
      (mapSpace.precomp levelInclusion (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice)
          (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) →
      (mapSpace.precomp orientedEmpty.ι (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (mapSpace.precomp (toPoint orientedEmpty.toDiagram)
          (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom π) →
      ∀ k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌,
        imageAt (pinnedι _) k' =
          cornerBox (oldCorner (oldPart (minimumConfiguration W))) →
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
            (op ⦋0⦌) k' =
          (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
            (op ⦋0⦌) square →
        HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
          HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) square →
        SSet.π₀.mk (((strictHom W).app _).app (op ⦋0⦌) Extension.sphereMember) =
          SSet.π₀.mk (pointCell π 1 1)
  sides :
    ∀ (W : (coherentNat (fieldBord (structureClassType 2 (Extension.Signs 2)))
        (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌),
      (mapSpace.precomp levelInclusion (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (mapSpace.precomp (Functor.whiskerLeft forgetLast orientedSlice)
          (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
            ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) u) →
      (mapSpace.precomp orientedEmpty.ι (model (D ⋙ truncation 2 1))).app (op ⦋0⦌)
          ((Bridge.coherentNatIso _ _).hom.app (op ⦋0⦌) W) =
        (mapSpace.precomp (toPoint orientedEmpty.toDiagram)
          (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom π) →
      ∀ k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌,
        imageAt (pinnedι _) k' =
          cornerBox (oldCorner (oldPart (minimumConfiguration W))) →
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
            (op ⦋0⦌) k' =
          (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
            (op ⦋0⦌) square →
        HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) k' =
          HoArrow.ofEdge (X := pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) square →
        ∀ hend : endOf (upperEdge (boundarySlices W)) =
          startOf (lowerEdge (boundarySlices W)),
        Nonempty (Bicategory.Adjunction (valueArr
          (edgeRows (isSymmetricMonoidalComplete_edge_model hD₃))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD₃))
          (lowerEdge (boundarySlices W)) rfl rfl)
        (valueArr
          (edgeRows (isSymmetricMonoidalComplete_edge_model hD₃))
          (edgeColumns (isSymmetricMonoidalComplete_edge_model hD₃))
          (upperEdge (boundarySlices W))
          (startOf_upperEdge (boundarySlices W)) hend))

set_option maxHeartbeats 800000 in
-- The clauses of the family, of the selection and of the sides are long types.
set_option backward.isDefEq.respectTransparency false in
include hA hF harr hC hD hu hg hcut hreg hel hx₀ hD₃ hFc hι in
/-- **The selected point with its data.** -/
theorem exists_selectedPointData
    (pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {a' : LabelBicat hC oneLabel} (fl : Codiagonal.unitLabel pp hC oneLabel ⟶ a')
    {il : (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj
        (Codiagonal.unitLabel pp hC oneLabel) ⟶
      (labelReading P hA₂).pt (FinTensorCat.vect k)}
    {jl : (labelReading P hA₂).pt (VecG.finTensorCat k ω) ⟶
      (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj a'}
    (hil : IsInvertible il) (hjl : IsInvertible jl)
    (hπ₀ : SSet.π₀.mk (Codiagonal.rowObject (D ⋙ truncation 2 1) oneLabel a'.mark) =
      SSet.π₀.mk ((coherentNat.evalAt
      (CobordismLow.objectIndex 1) (CobordismGeneral.Assembly.framesPoint 1)).app (op ⦋0⦌)
        (CircleValue.rowsTheory u)))
    (hfl : Nonempty ((targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map fl ≅
      il ≫ (labelReading P hA₂).one (vectRegular (VecG.finTensorCat k ω)) ≫ jl))
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
        (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    {c : FinBimodCat k (FinTensorCat.vect k) E}
    (adj₀ : (toModelReading hN (labelReading P hA₂)).one c ⊣
      (toModelReading hN (labelReading P hA₂)).one T.evaluation)
    (i₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
    (i₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b)
        ((toModelReading hN (labelReading P hA₂)).pt E))
    (j₀ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
        (i₀.hom ≫ (toModelReading hN (labelReading P hA₂)).one c) ≫ i₁.inv) :
    Nonempty (SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c) := by
  obtain ⟨⟨pr⟩, -⟩ := nonempty_productPairs_toModelReading P hA₂ hN
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  let o₀ : LabelBicat hA₂ noLabel := (targetMap hC hA₂
    (Functor.whiskerRight ι (truncation 2 1)) noLabel).obj
      (Codiagonal.unitLabel pp hC noLabel)
  let o : LabelBicat hN noLabel := (targetMap hA₂ hN (Extension.toModel _) noLabel).obj o₀
  have ho : SSet.π₀.mk ((labelMap hN (SegalGamma.unitHom oneLabel)).obj o).mark =
      SSet.π₀.mk ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)).mark :=
    (congrArg (fun x => SSet.π₀.mk x.mark) (Extension.labelMap_obj_targetMap (hC := hA₂)
      (hC' := hN) (Extension.toModel _) (SegalGamma.unitHom oneLabel) o₀)).trans
      (Bridge.π₀_mk_app_eq (((Bridge.cellsMap 1 ((Extension.toModel (A ⋙ truncation 2 1)).app
        oneLabel)).app (op ⦋0⦌)).app (op ⦋0⦌)) (Dualizable.π₀_unit_eq_pt_vect hA₂ P o₀))
  obtain ⟨xR, eR, ux, zu, tR, wm, wt, wt', zt, hu', ht', hv, hue, hzu, hxR, hl, hleq, hr', hreq,
      κR, hκR, uR, huR, vR, hvR, hju, hjv, hbend, βR, εR, hev, hzig, hwit⟩ :=
    Boundary.exists_regularSelectedCap T hA₂ pr o ho
      (fun _ _ => exists_toModelReading_one_iso _
        (Dualizable.exists_labelReading_one_iso P hA₂))
      (isSeparable_finTensorCat_vecG (ω := ω)) adj₀ hC hD hel
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) hx₀
  obtain ⟨adjR⟩ :=
    TCReading.nonempty_adjunction_conj (toModelReading hN (labelReading P hA₂)) eR adj₀
  have hFabs : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1)))
      oneLabel).obj ((targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC)
        (Extension.toModel (D ⋙ truncation 2 1)) oneLabel).obj
          (Codiagonal.unitLabel pp hC oneLabel)) =
      xR (FinTensorCat.vect k) := by
    exact (targetMap_modelMap_unitLabel (Functor.whiskerRight ι (truncation 2 1)) pp).trans hv
  obtain ⟨adjb⟩ := hbend
  obtain ⟨ju, hju⟩ := hju
  obtain ⟨jv, hjv⟩ := hjv
  let R := (toModelReading hN (labelReading P hA₂)).conj eR
  obtain ⟨Hl⟩ : Nonempty (Boundary.CircleHalves T R adjR (βR ≫ κR.hom.app (vR, uR)) εR) := by
    exact Boundary.exists_circleHalves.{0} ((toModelReading hN (labelReading P hA₂)).conj eR) T
      hu' ht' hl hr' κR adjR (eqToIso huR) (eqToIso hvR) ju hju jv hjv βR εR hzig
  let KR := (βR ≫ (Boundary.exchangeIso (wm := wm)
    (Boundary.swap_eq_self (ux (FinTensorCat.vect k)) o hue) rfl).hom.app (vR, uR)) ▷
    ((toModelReading hN (labelReading P hA₂)).conj eR).one T.evaluation ≫ εR
  obtain ⟨x, ee, gg, W, HW, hh, htl, φS, WS, HS, s₀, fp, ⟨hx, hxX⟩,
      ⟨he', hg', hH0, hH1, hHh, hgs⟩, ⟨hφS, hWSb, hHS0, hHS1, hHSh, hHSt, hWSp⟩, hsx, hfe,
      hcomp, hcompr, hDp, hloops⟩ :=
    CircleValue.exists_selectedFamily hu hC hD pp fl hπ₀
  obtain ⟨φ₀, K₁, K₂, ζ, dd, Φ, γ, Gm, H, ⟨hK10, -, hK12, -, hK22⟩, ⟨hφ₀, hWh, hWt, hq⟩, hΦ, hΦp,
      hd, hQ, hpath, hH, hG₀, hG₁, hG₂,
      hGt, hHv, q₀, hq₀, hdv, hQv⟩ :=
    CircleValue.exists_arcMemberAt hu hC _ hH0 hH1 hHh hφS hHS0 hHS1 hHSh s₀
  obtain ⟨e₀, e₁, j₁, j₂, hx', hhalves⟩ :=
    exists_arcSquares hC (Functor.whiskerRight ι (truncation 2 1)) (labelReading P hA₂) hcut
      planeVertex hD hL hLp ha h₁ h₂ pp hxX hsx he' hgs hK10
      hK12 hK22 hφ₀ hWh hWt hq hΦ hΦp hd hQ hpath hH hG₀ hG₁ hGt hHv hq₀ hdv hQv hil hjl hfl ux
      hu' ht' hv hue hzu hxR huR hvR hev adjb βR εR (by subst hleq hreq; exact hzig) hFabs
  have hM₁ := isSymmetricMonoidalComplete_modelPower circle hC
  have hMA₁ :=
    isSymmetricMonoidalComplete_modelPower circle (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌)
  obtain ⟨Fa, hFa, hFab, hq₀h, hq₀m, hcls⟩ :=
    CircleValue.exists_arcRowValue CircleValue.collapse ζ (a := a)
    hC hq hWh hWt hφ₀ ha hΦ hΦp hd hQ hpath hH hG₀ hG₁ hGt hHv hq₀ hdv hQv
  have hlm : ∀ i : Fin 2, markOf (pinnedMark _) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)) = a.mark := fun i =>
    (congrArg (markOf _) ((Bridge.IsPinned.levelMap_levelMap (by fin_cases i <;> decide) L).trans
      (hLp i))).trans ((markOf_pinPoint _).trans ha.symm)
  let lL : a ⟶ a :=
    ⟨edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2,
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hlm 0),
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hlm 1)⟩
  let Sel : (G → (Hl.left ≫ Hl.right ⟶ Hl.left ≫ Hl.right)) → Prop := fun A₀ =>
    Nonempty (Boundary.LoopSelection Hl A₀)
  obtain ⟨D₀, D₁, hD₀, hD₁, hg₁⟩ := hDp
  obtain ⟨r, ⟨hrb, hr, hrmul, hrinj⟩, hsep⟩ :=
    exists_middleLoops hC (Functor.whiskerRight ι (truncation 2 1)) hF harr (labelReading P hA₂) T
      hD pp hxX _ s₀ hsx he' hgs hH0 hH1 hh htl hfe hD₀ hD₁ hg₁ (fun ρ _ hρ => hloops ρ hρ)
      hil hjl hfl ux hu' ht' hv hue hzu hxR huR hvR ju hju jv hjv hev adjb βR εR
      (by subst hleq hreq; exact hzig) hFabs CobordismLow.Slices.capColour rfl
  have hu₁' : R.two Hl.left = (βR ≫ (Boundary.exchangeIso (wm := wm)
      (Boundary.swap_eq_self (ux (FinTensorCat.vect k)) o hue) rfl).hom.app (vR, uR)) ≫
        Hl.iso.hom := by
    subst hκR; exact Hl.two_left
  have h := exists_selectedLoops (hM := hM₁) (hMA := hMA₁) hF harr hC hcut planeVertex pp hφS hWSb
    hL hLp h₁ h₂ (lL := lL) rfl hq₀h hq₀m (R := R) e₀ e₁ j₁ j₂ Hl.adj' Sel r
    (fun {hMS} adjF => (exists_selectionCore P hFc hι hD₃ hC (hM := hM₁) (hMA := hMA₁) planeVertex
          hh htl hHS0 hHS1 hHSh hHSt s₀ eR e₀ e₁ j₁ j₂ Hl.adj' Hl.iso hu₁' Hl.two_right hhalves r
          ⟨hrb, hr, hrmul⟩ hsep Sel fun {B₂} _ {p} Tt {d d' t} iw iw' h1 h2 h3 φ ψ h4 h5 h6 => by
            have := h4
            have := h5
            exact Hl.exists_loopSelection hwit Tt iw iw' h1 h2 h3 φ ψ h6) adjF)
  obtain ⟨W₁, hW₁, hW₁h, hW₁t, adjF, A₀, v, hadjF, ⟨S⟩, hval, hiff, vS, PS, hPS, hVS,
    hshort, hres⟩ := h
  let LF : LiftFamily u pp G :=
    { realised := x, joins := ee, shifts := gg, values := W, homotopy := HW, values_head := hh,
      values_tail := htl, joins_unit := he', shifts_head := hg', isShiftedUpToPath := hgs,
      homotopy_zero := hH0, homotopy_one := hH1, homotopy_head := hHh, collapsedTheory := φS,
      collapsed := WS, collapsing := HS, collapsed_tail := hφS.2.2,
      collapsedTheory_collapse := hφS.1, collapsed_head := hφS.2.1, collapsing_start := hHS0,
      collapsing_stop := hHS1, collapsing_head := hHSh, collapsing_tail := hHSt,
      collapsed_point := hWSp, base := s₀, value_base := hsx,
      isComponentEquivalence_pinnedValue := hcomp,
      isComponentEquivalence_pinnedValue_moved := hcompr, loop := r, loop_base := hrb,
      loop_mul := hrmul, loop_injective := hrinj }
  have := S.isSplitMono_σ
  have hone : S.cap.unit ≫ KR = 𝟙 _ := by
    subst hκR; exact S.cap_closes
  have hKR : IsIso (S.cap.unit ≫ KR) := by rw [hone]; exact IsIso.id _
  obtain ⟨y, k₀, wk, adjU, hy, hk₀, hyg, t, htg, hc, ht, hcap, hnull⟩ :=
    exists_selectedTurn P hA₂ hF harr hC hD hu hg hcut hreg planeVertex ω T hL hLp ha h₁ h₂
      adj₀ i₀ i₁ j₀ e₀ e₁ j₁ j₂ _ S.cap Φ hΦ hΦp hx'
  have hfm : ∀ i : Fin 2, markOf (pinnedMark _) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))) = a.mark := fun i =>
    (congrArg (markOf _) (levelMap_const_levelMap_σ _ i)).trans ((markOf_pinPoint _).trans ha.symm)
  let fa : a ⟶ a :=
    ⟨levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)),
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hfm 0),
      (congrArg (markOf _) (congrArg (levelMap · _) (by decide))).trans (hfm 1)⟩
  have hY : R.two (Hl.left ≫ Hl.right) ▷ R.one T.evaluation ≫ Hl.adj'.counit = KR := by
    subst hκR
    exact Boundary.whiskerRight_halves_comp_counit R T Hl.adj' Hl.two_left Hl.two_right
  have hR : ∀ {C' E' : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C' E'} (x y : M ⟶ N),
      Extension.HasTwoCells (Local.isSymmetricMonoidalComplete_curry_model
          (isSymmetricMonoidalComplete_fixLast hA ⦋1⦌))
        (Extension.modelHom_comp_eq_id (identityArrow_arrowSource A))
        (Extension.modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two x) (R.two y) ↔
          Nontrivial (x ⟶ y) := fun x y =>
    (Extension.hasTwoCells_conj_two_iff _ _ _ eR x y).trans
      (Extension.hasTwoCells_modelReading_two_iff P hA x y)
  let K : Boundary.RegularCap (toModelReading hN (labelReading P hA₂)) T c o :=
    { x := xR, e := eR, ux, zu, t := tR, wm, wt, wt', zt, units := hu', factors := ht',
      unit_obj := hv, unit_pair := hue, unit_triple := hzu, ends := hxR, hl, hl_eq := hleq,
      hr := hr',
      hr_eq := hreq, κ := κR, κ_eq := hκR, u := uR, u_eq := huR, v := vR, v_eq := hvR, ju,
      ju_translation := hju, jv, jv_translation := hjv, bend := adjb, capCell := βR,
      cupCell := εR,
      isEvaluation := hev, zigzag := hzig, closes := hwit }
  have hsel : ∀ (γ : G)
      {v₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
      {e : LabelBicat hM₁ oneLabel},
      imageAt (pinnedι _) v₁ = headValue (Extension.unitHead circle D pp 1) 0 →
      markOf (pinnedMark _) v₁ = e.mark →
        ∃ (a' : LabelBicat (isSymmetricMonoidalComplete_modelPower circle hC) oneLabel)
          (f₀ g₀ : a' ⟶ a')
          (hf : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
            (circleSquare k₀) = f₀.edge)
          (hg : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle)) _⦋1⦌)
            (circleSquare k₀) = g₀.edge)
          (hfx : f₀.edge = levelMap (SimplexCategory.σ (0 : Fin 1))
            (mapPoint (pinnedMap (diagramCellsMap (constPower (model (D ⋙ truncation 2 1)) circle)))
              (pinPoint (pointCell π 0 0))))
          (Q : e ⟶ a') (V : Q ≫ g₀ ⟶ Q),
          IsRowValue (W₁ γ) v₁
            ((arcCurve CircleValue.collapse).app (op ⦋0⦌)
              (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V ∧
          HasTwoCells (isSymmetricMonoidalComplete_modelPower circle
            (isSymmetricMonoidalComplete_fixLast hD₃ ⦋1⦌))
            (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
            (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
            (Bicategory.whiskerLeft Q (g := f₀) (h := 𝟙 a') (idleIso f₀ hfx).hom ≫ (ρ_ Q).hom)
            (Bicategory.whiskerLeft Q (g := f₀) (h := g₀)
              (HoPoint.edgeHom (p := f₀.point) (q := g₀.point)
                (circleSquare k₀) hf hg :
                f₀ ⟶ g₀) ≫ V) := fun γ v₁ e hv hve => by
    obtain ⟨Q, hQi, hQr⟩ := hval γ hv hve
    obtain ⟨hf, hg', hfx, htwo⟩ := Extension.exists_selection_of_turn P hD₃ hFc hι
        hR e₀ e₁ j₁ j₂
        hk₀.2.2.2.2.2 hadjF S.σ (S.σ_loop γ) S.cap_label S.finrank_value h₁ h₂ (f := fa) (g := lL)
        rfl rfl wk hk₀.2.2.1 hk₀.2.2.2.2.1 (v := v γ) (hiff γ) hQi
    exact ⟨_, _, _, hf, hg', hfx, Q, _, hQr, htwo⟩
  have hloop := fun (W : (coherentNat (fieldBord (structureClassType 2 (Extension.Signs 2)))
      (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌) hWl hWe
      (k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hk' : imageAt (pinnedι _) k' =
        cornerBox (oldCorner (oldPart (minimumConfiguration W)))) =>
    Extension.homMk_eq_of_selectedLoops P hD₃ (hC := hC) hD hFc hι T hR hu hcut hL hLp ha h₁ h₂
    (lL := lL) rfl e₀ e₁ j₁ j₂ hY hone (fun adj₁ h₁' => by subst hκR; exact hwit adj₁ h₁') A₀ S.σ
    S.cap_label S.finrank_value
    (fun l η hs h₁' h₂' h₃' => by subst hκR; exact S.nonempty_iso_of_fixed l η hs h₁' h₂' h₃')
    hW₁h hW₁t hadjF hval hiff hk₀.2.1 hk₀.2.2.1 hk₀.2.2.2.2.1 hk₀.2.2.2.2.2
    hsel hφ₀ hWh hWt hq hΦ hΦp hq₀h hFa hFab hcls hx' (W := W) hWl hWe hk'
  obtain ⟨φu, hφu, hφ'⟩ := hk₀.2.2.2.2.1
  obtain ⟨sq, -, -, -, hsq⟩ := Extension.exists_cells_of_bracket (f := fa) (g := lL) h₁.symm
    h₂.symm (DimensionTwo.DualPart.edgeOf_self _).symm rfl wk φu hφ'
  have hsa : ∀ γ, HasTwoCells hMA₁
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
      (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
      ((targetMap (isSymmetricMonoidalComplete_modelPower _ hC) hM₁ (Functor.curry.map
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel).map₂
        ((powerLabels _ hC).map₂ (idleIso fa rfl).hom ≫ ((powerLabels _ hC).mapId a).hom))
      ((targetMap (isSymmetricMonoidalComplete_modelPower _ hC) hM₁ (Functor.curry.map
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel).map₂
        ((powerLabels _ hC).map₂ sq ≫ vS)) := fun γ => by
    obtain ⟨hf, hg', hfx, htwo⟩ := Extension.exists_selection_of_turn P hD₃ hFc hι
      hR e₀ e₁ j₁ j₂
      hk₀.2.2.2.2.2 hadjF S.σ (S.σ_loop γ) S.cap_label S.finrank_value h₁ h₂ (f := fa) (g := lL)
      rfl rfl wk hk₀.2.2.1 hk₀.2.2.2.2.1 (v := v γ) (hiff γ)
      (isInvertible_id ((circleLabels hC).obj a))
    exact (hres γ _ _).1 (Extension.hasTwoCells_of_selected _ _ _ sq rfl (hsq.trans hk₀.2.2.1)
      (isInvertible_id _) hf hg' hfx htwo)
  have hbase := CircleValue.isIso_map_arcValue hC hcut planeVertex hL hLp s₀ hq₀m hFa hΦ hΦp hcls
    (long := lL) rfl hPS hVS sq (x := edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1))))
      fa.edge 0 1)
    (DimensionTwo.DualPart.edgeOf_self _).symm hsq hk₀.2.2.2.1
  obtain ⟨QS, RS, wS, uS, cS, hVf, hVg⟩ := hshort
  obtain ⟨Fa₁, F₁, w₁, hFa₁, hf₁, hg₁'⟩ := Extension.exists_halves_section
    (constPower_powerAt s₀) hPS wS uS cS hVf hVg
  obtain ⟨m₀, hm₁, hm₂⟩ := hhalves w₁ hf₁ hg₁'
  obtain ⟨m, hm₁', hm₂'⟩ := exists_halves_iso (partLabels hN hC ι) e₀ e₁ j₁ j₂ m₀ Hl.iso hm₁ hm₂
    hu₁' Hl.two_right
  refine ⟨{ origin := o, cap := K, adj := adjR, halves := Hl, loop := A₀, selection := S,
            e₀, e₁, j₁, j₂, long := lL, long_edge := rfl, lifting := LF,
            base_regular := ⟨a', fl, fp, D₀, D₁, il, jl, hfe, hD₀, hD₁, hg₁, hil, hjl, hfl⟩,
            second_regular := fun {_ _} hd' {_ _ _} hf₂ => exists_secondRegular hC
              (Functor.whiskerRight ι (truncation 2 1)) (labelReading P hA₂) hD pp hxX _ s₀ hsx he'
              hgs hH0 hH1 hd' hil hjl hfl ux hu' ht' hv hue hzu hxR huR hvR hev adjb βR εR
              (by subst hleq hreq; exact hzig) hFabs hf₂,
            family := W₁, family_eq := hW₁, family_head := hW₁h,
            family_tail := hW₁t, adjF, adjF_counit := hadjF, arc := v, rowValue := hval,
            arc_iff := hiff, corner := y, square := k₀, square_image := hk₀.1,
            square_columns := hk₀.2.1, cell := wk, cell_arrow := hk₀.2.2.1, adjU,
            cell_unit := hk₀.2.2.2.2.1, adjU_unit := hk₀.2.2.2.2.2, selects := hsel,
            bottom := fa, bottom_edge := rfl, squareCell := sq,
            squareCell_arrow := hsq.trans hk₀.2.2.1, arcBase := vS,
            arcBase_rowValue := ⟨q₀, PS, hq₀h, hq₀m, hPS, hVS⟩, selects_arcBase := hsa,
            isIso_arcBase := hbase,
            shortArcs :=
              ⟨q₀, Fa₁, F₁, _, w₁, _, _, m, hq₀h, hq₀m, hFa₁, hf₁, hg₁', hm₁', hm₂'⟩,
            corner_boundary := hyg, plane := t, plane_regular := htg, plane_boundary := hc,
            plane_restrict := ht, plane_cap := hcap, nullTurn := hnull,
            sphere := fun W hWl hWe k' hk' hcol harr' => (hloop W hWl hWe k' hk' hcol harr').1,
            sides := fun W hWl hWe k' hk' hcol harr' hend => ?_ }⟩
  exact
    Extension.nonempty_adjunction_sides_of_selectedLoops P hD₃ hD hFc hι (hM := hM₁)
      (hMA := hMA₁) hu (W₀ := W₁) hW₁h hW₁t hk₀.2.1 hsel hWl hWe
      (fun a b c => (hloop W hWl hWe _ a b c).2)
      hk' hcol harr' hend

end FusionFieldTheory
