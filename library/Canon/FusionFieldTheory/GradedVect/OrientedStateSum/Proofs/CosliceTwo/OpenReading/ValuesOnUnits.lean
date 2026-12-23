/-
Values of a surface at a point which are a unit line.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LegLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictBaseValues

/-!
# Values which are unit lines

The values of a hub at a point are its objects.  So where a family of values sends the point of a
surface to the unit of a cell, the surface has the values of a unit line, constantly in the
length; values strict at that point are of this kind.

## Main results

* `FusionFieldTheory.CosliceTwo.pointFromZero_surfaceValues`: **values of a unit line.**
* `FusionFieldTheory.CosliceTwo.exists_unitLine_of_strictPoint`: **values strict at the point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit)
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X) {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}

/-- **Values of a unit line**: surfaces whose value at the point is that of a unit line have,
constantly in the length, the values of that line. -/
theorem pointFromZero_surfaceValues (w : endsDomain Z m (totalPoint Z m z) ⟶ hubPairs u)
    (p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌)
    (ze : ((unitLineDiagram (truncated U)).obj (op ⦋0⦌)) _⦋0⦌)
    (h : (w.app (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))).app (op ⦋0⦌)
        ((surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)) =
      ((unitLines (truncatedMap u)).app (op ⦋0⦌) ≫
        hubRow u (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)).app (op ⦋0⦌) ze) :
    pointFromZero p ≫ surfaceValues w =
      pointFromZero ze ≫ unitLines (truncatedMap u) ≫ hubRows u := by
  refine (pointFromZero_comp p _).trans (Eq.trans ?_ (pointFromZero_comp ze _).symm)
  refine congrArg pointFromZero ?_
  have := isIso_valueRect_zero (hubPairs u)
  let v := valueRect (hubPairs u) (n := ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)
  have hv : Function.Injective (v.app (op ⦋0⦌)) :=
    (((isIso_iff_bijective _).1 (inferInstance : IsIso (v.app (op ⦋0⦌))))).1
  refine hv ?_
  have e₁ := rectangleValues_surfaceValues w (𝟙 ((surfaces Z m z).obj (op ⦋0⦌))) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (isBelow_self _)
  rw [← comp_valueRect, Category.id_comp] at e₁
  have e₂ := rectangleValues_hubRows u ((unitLines (truncatedMap u)).app (op ⦋0⦌)) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (isBelow_self _)
  rw [← comp_valueRect] at e₂
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋0⦌)) p).trans (Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ (op ⦋0⦌)) ze).symm)
  exact h

/-- The unit of a cell with no steps is that of a unit line, on the leg the same cell. -/
theorem exists_unitLine_hubRow
    (v : ((U.curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))) _⦋0⦌) :
    ∃ ze : ((unitLineDiagram (truncated U)).obj (op ⦋0⦌)) _⦋0⦌,
      ((unitLines (truncatedMap u)).app (op ⦋0⦌) ≫
          hubRow u (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)).app (op ⦋0⦌) ze =
        ((hubPairs u).map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌)
          (((relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) v) ∧
        (∀ q : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ hubPlace.obj (zeroIndex 2),
          (unitLeg U).app (op ⦋0⦌) ze = ((U.curry.obj (op ⦋1⦌)).map q.op).app (op ⦋0⦌) v) := by
  let i : (appendZeroFunctor 2 1).obj ((consFunctor 1).obj (⦋1⦌, lineLevel ⦋0⦌)) ⟶
      (consFunctor 2).obj (⦋1⦌, hubPlace.obj (zeroIndex 2)) :=
    fun j ↦ match j with
      | 0 => 𝟙 ⦋1⦌
      | 1 => SimplexCategory.const _ _ 0
      | 2 => SimplexCategory.const _ _ 0
  refine ⟨(U.map i.op).app (op ⦋0⦌) v, ?_, fun q ↦ ?_⟩
  rotate_left
  · have e : U.map i.op ≫ unitLeg U = (U.curry.obj (op ⦋1⦌)).map q.op :=
      (congrArg (U.map i.op ≫ ·) (U.map_comp _ _).symm).trans ((U.map_comp _ _).symm.trans
        (congrArg U.map (Quiver.Hom.unop_inj (funext fun j ↦ by
          fin_cases j
          · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
          · exact SimplexCategory.isTerminalZero.hom_ext _ _
          · exact SimplexCategory.isTerminalZero.hom_ext _ _))))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) v
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (unitLines_hubRow u
    (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌)) (op ⦋0⦌)) _).trans ?_
  have hnat : (U.curry.obj (op ⦋1⦌)).map (hubPlace.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))).op ≫
      (relUnit u).app (op (hubPlace.obj (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))) =
      (relUnit u).app (hubPlace.op.obj (op (zeroIndex 2))) ≫
        (hubPairs u).map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op :=
    (relUnit u).naturality (hubPlace.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))).op
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌)) v)
  refine congrArg (fun t ↦ ((relUnit u).app _).app (op ⦋0⦌) t) ?_
  have hcell : U.map i.op ≫ rowCell U ⦋1⦌ (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌) (𝟙 ⦋0⦌) =
      (U.curry.obj (op ⦋1⦌)).map (hubPlace.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))).op :=
    (U.map_comp _ _).symm.trans (congrArg U.map (Quiver.Hom.unop_inj (funext fun j ↦ by
      fin_cases j
      · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
      · exact SimplexCategory.isTerminalZero.hom_ext _ _)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hcell (op ⦋0⦌)) v

/-- **Values strict at the point of a surface**: when the point is sent to the unit of a cell,
the values of the surface are those of a unit line, which is that cell on the leg. -/
theorem exists_unitLine_of_strictPoint (w : endsDomain Z m (totalPoint Z m z) ⟶ hubPairs u)
    (p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌)
    (v : ((U.curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))) _⦋0⦌)
    (h : (surfacePointOf p ≫ w).app (op (zeroIndex 2)) =
      SSet.const (((relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) v)) :
    ∃ ze : ((unitLineDiagram (truncated U)).obj (op ⦋0⦌)) _⦋0⦌,
      pointFromZero p ≫ surfaceValues w =
        pointFromZero ze ≫ unitLines (truncatedMap u) ≫ hubRows u ∧
        (∀ q : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ hubPlace.obj (zeroIndex 2),
          (unitLeg U).app (op ⦋0⦌) ze = ((U.curry.obj (op ⦋1⦌)).map q.op).app (op ⦋0⦌) v) := by
  obtain ⟨ze, hze, hleg⟩ := exists_unitLine_hubRow u v
  refine ⟨ze, pointFromZero_surfaceValues u w p ze (Eq.trans ?_ hze.symm), hleg⟩
  let E := endsDomain Z m (totalPoint Z m z)
  let pt := (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _)
  let o := (E.map zeroToPair.op).app (op ⦋0⦌) pt
  have ho : (w.app (op (zeroIndex 2))).app (op ⦋0⦌) o =
      ((relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) v := by
    have h' := congrArg (· ≫ 𝟙 _) h
    simp only [Category.comp_id, NatTrans.comp_app, surfacePointOf, pointMapOf_zero,
      SSet.const_comp] at h'
    simpa [o, pt, E] using ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) PUnit.unit
  have hE : E.map zeroToPair.op ≫ E.map (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op = 𝟙 _ :=
    (E.map_comp _ _).symm.trans ((congrArg E.map (Quiver.Hom.unop_inj (funext fun j ↦ by
      fin_cases j <;> exact SimplexCategory.isTerminalZero.hom_ext _ _))).trans (E.map_id _))
  refine Eq.trans ?_ (congrArg _ ho)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (w.naturality (toZero (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)).op) (op ⦋0⦌)) o)
  exact congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app hE (op ⦋0⦌)) pt).symm

end FusionFieldTheory.CosliceTwo
