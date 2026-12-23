/-
The components of the sides of surfaces among the closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StartValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Surfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubReadings

/-!
# The components of sides

Under its pins the side of a surface is the value at the first end of the interval of the
rectangle of the surface.  So when the values at that end are, after a map of diagrams, a reading
of the edges of the base, the component of the side depends only on the line of the surface in the
base; where that line is, up to homotopy, a line of the first two directions moved by the units,
it is the component of the row of that line.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.pinnedι_sideArr`: the side under its pins.
* `FusionFieldTheory.CosliceTwo.SquareValues.π₀_mk_sideArr_of_base`: **sides through the base.**
* `FusionFieldTheory.CosliceTwo.SquareValues.π₀_mk_sideArr_of_row`: **sides over rows.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

section General

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {N : ℕ} (D : RectangleData F ⦋N⦌)

/-- Under its pins a side is the value at the first end of the interval at its rectangle. -/
theorem pinnedι_sideArr (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    mapPoint (pinnedι (stepSpace Y)) (V.sideArr (hW := hW) D f i j hij hj).edge =
      ((atChain 0 F ≫ V.value).app (op (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
        (D.point (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.mkOfLe i j hij)
          (isBelow_vertexLe (mkOfLe_le hij hj))) :=
  pinnedι_pinPoint _

end General

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y H : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} (hH : Canon.IsInjectivelyFibrant H) (ψ : Y ⟶ H)
  {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ H}
  (hg : SameClass ((atChain 0 _ ≫ V.value) ≫ ψ) (endsBase z₀ ≫ g))
  {N : ℕ} {φ : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋N⦌)) _⦋0⦌}

include hH hg in
/-- **The component of a side** is that of its line in the base, read. -/
theorem π₀_mk_sideArr_of_base (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    SSet.π₀.mk ((ψ.app (op (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
        (mapPoint (pinnedι (stepSpace Y))
          (V.sideArr (hW := hW) (surfaceData φ) f i j hij hj).edge)) =
      SSet.π₀.mk (((lineOfSurface z₀ ⦋N⦌ ≫
          (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
              (op (lineLevel ⦋N⦌))) ≫
        edgesRestrict (baseFamily (firstTwo.obj Z)) (K := lineLevel ⦋N⦌)
          (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.mkOfLe i j hij)
          (isBelow_vertexLe (mkOfLe_le hij hj)) ≫ g.app _).app (op ⦋0⦌) φ) := by
  rw [V.pinnedι_sideArr]
  refine (π₀_mk_app_eq_of_sameClass hH hg _).trans ?_
  rw [← Category.assoc, ← surfaceRestrict_endsBase z₀ _ _
    (isBelow_vertexLe (mkOfLe_le hij hj))]
  rfl

include hH hg in
/-- **The component of a side over a row**: when the line in the base is, up to homotopy, a line of
the first two directions moved by the units, the side is the row of that line, read. -/
theorem π₀_mk_sideArr_of_row {κ : baseClosedRows Z ⟶ H}
    (hκ : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g) κ)
    (x : ((relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).obj
      (op (lineLevel ⦋N⦌))) _⦋0⦌)
    (hx : SSet.π₀.mk ((lineOfSurface z₀ ⦋N⦌ ≫
        (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) φ) =
      SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) x))
    (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) :
    SSet.π₀.mk ((ψ.app (op (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
        (mapPoint (pinnedι (stepSpace Y))
          (V.sideArr (hW := hW) (surfaceData φ) f i j hij hj).edge)) =
      SSet.π₀.mk ((κ.app (op (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
        ((rowRestrict Z (K := lineLevel ⦋N⦌) (SimplexCategory.mkOfLe i j hij) ⦋0⦌).app (op ⦋0⦌)
          x)) := by
  refine (V.π₀_mk_sideArr_of_base hH ψ hg f i j hij hj).trans ?_
  let q : (relHom (familyObjUnit (baseFamily (firstTwo.obj Z)))).obj (op (lineLevel ⦋N⦌)) ⟶
      H.obj (op (pairIndex ⦋0⦌ ⦋1⦌)) :=
    edgesRestrict (baseFamily (firstTwo.obj Z)) (K := lineLevel ⦋N⦌)
      (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.mkOfLe i j hij)
      (isBelow_vertexLe (mkOfLe_le hij hj)) ≫ g.app _
  refine (Bridge.π₀_mk_app_eq q hx).trans ?_
  refine Eq.trans ?_ (π₀_mk_app_eq_of_sameClass hH hκ _)
  refine congrArg SSet.π₀.mk ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.app _)
      (relHomMap_doubleUnit_edgesRestrict Z (K := lineLevel ⦋N⦌)
        (SimplexCategory.const ⦋0⦌ ⦋N⦌ f) (SimplexCategory.mkOfLe i j hij)
        (isBelow_vertexLe (mkOfLe_le hij hj)))).trans (Category.assoc _ _ _))) (op ⦋0⦌)) x

end FusionFieldTheory.CosliceTwo.SquareValues
