/-
The circle of a point where the values are constant is an equivalence.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StartValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Circles at units

Values of the chains which are constant along a map into the source, up to homotopy, give
invertible edges of vertices: the edge of a vertex lies in the component of a degenerate one.  So
the circle of a point in the component of a point of the units is an equivalence.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.isInvertible_circleArr`: edges of vertices.
* `FusionFieldTheory.CosliceTwo.SquareValues.isInvertible_pointCircle`: **the circle of a point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (toUnit toUnit_unique)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

namespace SquareValues

variable {F₀ F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {φ : F₀ ⟶ F}
  {c : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ Y}

/-- **An edge of a vertex where the values are constant is invertible.** -/
theorem isInvertible_circleArr {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
    {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}
    (hY : Canon.IsInjectivelyFibrant Y)
    (hv : SameClass ((chainsInto ◁ φ) ≫ V.value) (toUnit _ ≫ c)) {N : ℕ}
    (D : RectangleData F ⦋N⦌)
    (f i : Fin (N + 1)) (hi : i ≤ f) (w : (F₀.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌)
    (hw : SSet.π₀.mk (D.point (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
        (isBelow_vertexLe fun _ ↦ hi)) = SSet.π₀.mk ((φ.app _).app (op ⦋0⦌) w)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible
      (show V.circleObj (hW := isMarked_pinned hr hc) D i ⟶ V.lastObj D from
        V.circleArr D f i hi) := by
  let t : pairIndex ⦋0⦌ ⦋1⦌ ⟶ pairIndex ⦋0⦌ ⦋0⦌ :=
    pairHom (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))
  refine isInvertible_of_π₀_eq_degenerate hr hc _ ((c.app _).app (op ⦋0⦌) PUnit.unit) ?_
  refine (congrArg SSet.π₀.mk (pinnedι_pinPoint (V.vertexPaths D (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i)
    (isBelow_vertexLe fun _ ↦ hi)))).trans ?_
  have hpt : SSet.π₀.mk (D.point (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
      (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ hi)) =
      SSet.π₀.mk ((φ.app (op (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
        ((F₀.map t.op).app (op ⦋0⦌) w)) :=
    (congrArg SSet.π₀.mk ((D.map_point (SimplexCategory.const ⦋0⦌ ⦋N⦌ f)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (isBelow_vertexLe fun _ ↦ hi) (𝟙 ⦋0⦌)
      (SimplexCategory.σ (0 : Fin 1))).trans (D.point_congr (Category.id_comp _)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)) _ _)).symm).trans
      ((congrArg (SSet.mapπ₀ (F.map t.op)) hw).trans (congrArg SSet.π₀.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality t.op) (op ⦋0⦌)) w).symm))
  refine ((congrArg SSet.π₀.mk (V.valueMap_app (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) _).symm).trans
    ((congrArg (SSet.mapπ₀ (V.valueMap (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌))) hpt).trans
      (congrArg SSet.π₀.mk (V.valueMap_app (q := op (pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) _)))).trans ?_
  exact (π₀_mk_app_eq_of_sameClass hY hv (j := op (pairIndex ⦋0⦌ ⦋1⦌))
    (show ((chainsTimes F₀).obj _) _⦋0⦌ from (𝟙 ⦋1⦌, (F₀.map t.op).app (op ⦋0⦌) w))).trans
    (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app (c.naturality t.op) (op ⦋0⦌)) PUnit.unit))

end SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ' : Canon.IsInjectivelyFibrant Z)

namespace SquareValues

variable {m : ℕ} {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {F₀ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) (closedSteps m o))
  {φ : F₀ ⟶ endsDomain Z m (totalPoint Z m z)}
  {c : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ closedSteps m o}

include hZ' in
/-- **The circle of a point is an equivalence** when the point is in the component of one along
which the values are constant. -/
theorem isInvertible_pointCircle {hr : ∀ a, IsSegalSpace ((stepSpace (closedSteps m o)).obj a)}
    {hc : ∀ b, IsSegalSpace (stepSpace (closedSteps m o) ⋙ (evaluation _ _).obj b)}
    (hv : SameClass ((chainsInto ◁ φ) ≫ V.value) (toUnit _ ≫ c))
    (p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌)
    (w : (F₀.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌)
    (hw : SSet.π₀.mk ((surfaceData p).point (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (isBelow_self _)) =
      SSet.π₀.mk ((φ.app _).app (op ⦋0⦌) w)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible
      (V.pointCircle (hW := isMarked_pinned hr hc) p) :=
  isInvertible_circleArr (hr := hr) (hc := hc) V
    (isInjectivelyFibrant_closedSteps m o hZ') hv _ _ _ _ w hw

end SquareValues

end FusionFieldTheory.CosliceTwo
