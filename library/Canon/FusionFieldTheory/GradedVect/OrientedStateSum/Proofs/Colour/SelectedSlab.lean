/-
The slab of the lifts at a selected point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedCubeCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The slab of the lifts at a selected point

At a selected point, along parameters on which the square followed by the value of the family of all
lifts on the arc of the cap is the idle comparison, the lifts with exact boxes have a slab over the
pushed square whose ends are their values at the curve standing still and at the arc.

## Main results

* `FusionFieldTheory.SelectedPointData.exists_selectedSlab`: **the slab at the selected point.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension
  (targetMap targetHom targetHomId targetMap_section_obj idleIso cutsAt)
open FusionFieldTheory.Codiagonal (lifts proj)
open FusionFieldTheory.CircleValue (powerAt constPower_powerAt arcCurve)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {Fc : Set (Dualizable.EdgeClasses A)} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (FinTensorCat.vect k) E}

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

set_option backward.isDefEq.respectTransparency false in
/-- **The slab at a selected point.** Along parameters on which the square followed by the value on
the arc is the idle comparison there is a slab over the pushed square, at the unit and with
constant last column, whose edges at the ends are the values of the lifts with exact boxes at the
curve standing still and at the arc. -/
theorem SelectedPointData.exists_selectedSlab
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {K : SSet.{0}} (l : K ⟶ lifts (proj (D ⋙ truncation 2 1)) (rowsBase u))
    (ρ : model (D ⋙ truncation 2 1) ⟶ Functor.uncurry.obj B)
    (hB : Canon.IsInjectivelyFibrant (Functor.uncurry.obj B))
    (hBc : IsSymmetricMonoidalComplete (Functor.curry.obj (Functor.uncurry.obj B))) :
    let Φ := powerLabels (lifts (proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
    let Tm := targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
      (isSymmetricMonoidalComplete_modelPower K hC) (Functor.curry.map
        (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (MonoidalClosed.pre l))) oneLabel
    Tm.map₂ (Φ.map₂ (idleIso S.bottom S.bottom_edge).hom ≫ (Φ.mapId a).hom) =
        Tm.map₂ (Φ.map₂ S.squareCell ≫ S.arcBase) →
    let κ := (arcCurve (𝟙 CircleValue.curves)).app (op ⦋0⦌)
      (topCut.app (op ⦋0⦌) (cornerSquare CobordismGeneral.Values.planeVertex))
    ∃ cu : Codiagonal.CubeCells B 1 K,
      cu.point = CircleValue.exactPoint ρ pp ∧
      cu.column = Codiagonal.readCell (q := Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
        (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) (pinPoint (pointCell π 0 0))))) ∧
      cu.cube ≫ (B.obj (1 : ℕ)).map
          (Codiagonal.shiftTail.app (Codiagonal.pairIndex ⦋1⦌ ⦋1⦌)).op =
        Codiagonal.readCell (q := Codiagonal.pairIndex ⦋1⦌ ⦋1⦌) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)
          (SSet.const ((ρ.app _).app (op ⦋0⦌) (imageAt (pinnedι _) S.square))) ∧
      cu.endEdge 0 = S.lifting.exactValue l ρ (cutsAt (SimplexCategory.σ (0 : Fin 1))
        (cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ)) ∧
      cu.endEdge 1 = S.lifting.exactValue l ρ κ := by
  intro Φ Tm hA κ
  obtain ⟨q, P, hq, -, -, hV⟩ := S.arcBase_rowValue
  have hκ : (CircleValue.collapse.app _).app (op ⦋0⦌) κ =
      (arcCurve CircleValue.collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌)
        (cornerSquare CobordismGeneral.Values.planeVertex)) := rfl
  refine S.lifting.exists_cubeCells l ρ hC hB hBc S.bottom_edge S.square ?_ S.squareCell
    S.squareCell_arrow S.arcBase hq P κ (hκ ▸ hV) hA
  intro i
  fin_cases i
  exacts [congrArg Prod.fst S.square_columns, congrArg Prod.snd S.square_columns]

end FusionFieldTheory
