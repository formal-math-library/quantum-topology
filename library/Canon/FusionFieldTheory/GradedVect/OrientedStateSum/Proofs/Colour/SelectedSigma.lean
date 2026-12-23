/-
The squares over the lifts at a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCaps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedSlabSquare

/-!
# The squares over the lifts at a selected point

A slab of the lifts over the selected square, read in the two-level lax coslice, is a family of
squares with the sides of the cap whose image is the pushed selected square.

## Main results

* `FusionFieldTheory.Colour.exists_selectedSigma`: **the family of squares.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace decalage pairIndex pairHom
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (model toPoint)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismGeneral.Values (planeVertex)
open HigherCat.NUpleSimplicialSpace (truncation)
open TensorCat
open FusionFieldTheory.Codiagonal (lifts proj)
open FusionFieldTheory.Extension (modelUnit)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory

open FusionFieldTheory.CircleValue (curves rowBack arcCurve)
open FusionFieldTheory.Codiagonal (CubeCells pairIndex shiftTail readCell)
open FusionFieldTheory.Extension (cutsAt)

noncomputable section

namespace FusionFieldTheory.Colour

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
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
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)

variable {GZ : Canon.GammaSpace.{0} 3}

/-- A map of models at the cells of a square. -/
theorem diagramCellsMap_app_square {Z Z' : CobordismLow.Local.Index 2 ⥤ SSet.{0}} (φ : Z ⟶ Z')
    (x : (((diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    (((diagramCellsMap φ).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) x =
      (φ.app (CobordismLow.Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) x :=
  rfl

/-- **The squares over the lifts at a selected point.** Along parameters
on which the square followed by the value on the arc is the idle comparison there is a slab of the
lifts whose square has the sides of the cap and lies over the pushed selected square. -/
theorem exists_selectedSigma
    (r : CosliceTwo.doubleBase (CosliceTwo.firstTwo.obj GZ) ⟶
      Functor.curry.obj (model (D ⋙ truncation 2 1)))
    (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))
    {T₀ : SSet.{0}} (l : T₀ ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
    {point : TwoDim.pointDiagram ⟶ model (CosliceTwo.familyObj (CosliceTwo.levels GZ))}
    (hW : Functor.whiskerRight emptyCurves.ι (tensorRight T₀) ≫
        strictHom (familyTheory (l ≫ selectedCurves S.lifting ρ)) =
      Canon.mapSpace.proj _ T₀ ≫ toPoint emptyCurves.toDiagram ≫ point)
    (hB : Canon.IsInjectivelyFibrant (Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ)))
    (hBc : IsSymmetricMonoidalComplete
      (Functor.curry.obj (Functor.uncurry.obj (CosliceTwo.firstTwo.obj GZ))))
    (hA : let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
      let Tm := Extension.targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
        (isSymmetricMonoidalComplete_modelPower T₀ hC) (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (MonoidalClosed.pre l))) oneLabel
      Tm.map₂ (Φ.map₂ (Extension.idleIso S.bottom S.bottom_edge).hom ≫ (Φ.mapId a).hom) =
        Tm.map₂ (Φ.map₂ S.squareCell ≫ S.arcBase)) :
    let κ := (arcCurve (𝟙 curves)).app (op ⦋0⦌)
      (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))
    ∃ c₀ : CubeCells (CosliceTwo.firstTwo.obj GZ) 1 T₀,
      c₀.point = CircleValue.exactPoint ρ pp ∧
      c₀.column = readCell (q := pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
        (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) (pinPoint (pointCell π 0 0))))) ∧
      c₀.cube ≫ ((CosliceTwo.firstTwo.obj GZ).obj (1 : ℕ)).map
          (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
        readCell (q := pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
          (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) S.square))) ∧
      c₀.endEdge 0 = S.lifting.exactValue l ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
        (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)) ∧
      c₀.endEdge 1 = S.lifting.exactValue l ρ κ ∧
      let σ := CosliceTwo.cubeSquare c₀ ≫
        modelSquare (CosliceTwo.familyObj (CosliceTwo.levels GZ))
      σ ≫ squareColumns (diagramCells (model _)) (op ⦋1⦌) =
          lift (SSet.const (pointCell point 0 1)) (SSet.const (pointCell point 0 1)) ∧
        σ ≫ squareRows (diagramCells (model _)) =
          lift (SSet.const (pointCell point 1 0))
            (lift (SSet.const ((topCut.app (op ⦋0⦌) (cornerSquare planeVertex)).1)) (𝟙 T₀) ≫
              (strictHom (familyTheory (l ≫ selectedCurves S.lifting ρ))).app
                (CobordismLow.Local.Index.mk 1 (cellIndex 1 0))) ∧
        σ ≫ squaresMap (levelsForget r) = SSet.const (pushedSquare S (targetPush ρ r)) := by
  intro κ
  obtain ⟨c₀, hp, hcol, hx, h₀, h₁⟩ := S.exists_selectedSlab l ρ hB hBc hA
  obtain ⟨hc, hrows⟩ := S.lifting.cubeSquare_sides l ρ c₀
    (topCut.app (op ⦋0⦌) (cornerSquare planeVertex)) hW h₀ h₁
  refine ⟨c₀, hp, hcol, hx, h₀, h₁, hc, hrows,
    (cubeSquare_image r c₀ hx).trans (congrArg SSet.const ?_)⟩
  rw [S.square_image]
  refine Eq.trans ?_ (diagramCellsMap_app_square _ _).symm
  simp only [targetPush, NatTrans.comp_app, ConcreteCategory.comp_apply]

end FusionFieldTheory.Colour
