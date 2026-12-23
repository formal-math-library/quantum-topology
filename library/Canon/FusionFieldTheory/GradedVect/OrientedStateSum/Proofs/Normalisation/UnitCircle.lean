/-
The circle of a point whose line is a unit, and the faces of lines of closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitVertex
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.DeadDiscs

/-!
# Circles of points over units

A point of the surfaces whose line is a unit comes, up to paths, from the label zero, so its circle
is an equivalence.  A face of a cell with unit faces along the line has unit faces.

## Main results

* `FusionFieldTheory.CosliceTwo.hasUnitFaces_lineHom`: **faces along the line.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isInvertible_pointCircle_of_unitLine`: **circles of
  points over units.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A face of a cell with unit faces along the line has unit faces. -/
theorem hasUnitFaces_lineHom {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    {a b : SimplexCategory} (c : b ⟶ a) {q : (lengthCells A a) _⦋0⦌}
    (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q) :
    closedCells.HasUnitFaces 1 (n := 1) A (lineLevel b)
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op).app (op ⦋0⦌) q) := by
  let f := loopIndexMap 1 (n := 1) (lineHom c)
  let e := closedCells.unitCell A (loopIndex 1 (n := 1) (lineLevel a)) q
  refine closedCells.hasUnitFaces_of_haveSameFaces 1 A _ _
    (((A.obj (0 : ℕ)).map f.op).app (op ⦋0⦌) e) fun L φ i hi hφ => ?_
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
  have h' := h L (φ ≫ f) 0 Nat.zero_lt_one fun x y => by
    change (f 0).toOrderHom ((φ 0).toOrderHom x) = (f 0).toOrderHom ((φ 0).toOrderHom y)
    rw [hφ x y]
  rw [op_comp, Functor.map_comp, NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
  refine h'.trans (congrArg (((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)) ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality f.op) (op ⦋0⦌)).symm e

namespace SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))

include hZ hZ' hV in
/-- **The circle of a point over a unit is an equivalence.** -/
theorem isInvertible_pointCircle_of_unitLine
    {hr : ∀ a, IsSegalSpace ((stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))).obj a)}
    {hc : ∀ b, IsSegalSpace
      (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1)) ⋙ (evaluation _ _).obj b)}
    (p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌)
    (w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    (hp : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible
      ((V 1).pointCircle (hW := isMarked_pinned hr hc) p) := by
  have hT : ∀ n, CobordismLow.Local.IsTarget ((levels Z).obj n) :=
    fun n => isTarget_levels hZ hZ' n
  let u : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) := SegalGamma.unitHom ((1 : ℕ) : SegalGamma)
  obtain ⟨p₀, hp₀⟩ := exists_π₀_mk_line (z₀ := z₀) (m := 0) ⦋0⦌ hT
    (((relUnit (familyLineUnit (levels Z) 0)).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
  refine isInvertible_pointCircle_of_unit (hr := hr) (hc := hc) hZ hZ' hV p p₀
    (π₀_mk_eq_of_line ⦋0⦌ hT ?_)
  refine Eq.trans (congrArg SSet.π₀.mk hp)
    (Eq.trans ?_ (Handles.π₀_mk_app_eq_of_square
      (Handles.lineOfSurfaceAt_label (z₀ := z₀) u ⦋0⦌) hp₀).symm)
  refine congrArg SSet.π₀.mk ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (relUnit_app_map (u := familyLineUnit (levels Z) 0) (u' := familyLineUnit (levels Z) 1) (𝟙 _)
      ((familyObj (levels Z)).map u) (familyLineUnit_comp (levels Z) u) _) (op ⦋0⦌)) w).symm

end SquareValues

end FusionFieldTheory.CosliceTwo
