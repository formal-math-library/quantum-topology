import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapElbows

/-!
# The two halves of a cut circle in a theory of coloured curves

In a theory of coloured curves the cut circle is a triangle whose short sides are its two elbows,
and these meet at the value of the two middle points with a label each.  The elbows bend the
endomorphisms of the first of these points by equivalences, so the triangle has scalars.

## Main results

* `CobordismLow.Slices.edgeOf_curveCell_circle`: the sides of the triangle of a circle.
* `CobordismLow.Slices.endOf_curveCell_lower`, `startOf_curveCell_upper`: their common end.
* `CobordismLow.Slices.hasScalars_curveCell_circle`: the triangle of a circle has scalars.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismLow.Slices

variable {Y : Type} [TopologicalSpace Y] {Z : Local.Diagram 2}
  (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z)

/-- The fold of the value of two points is that of their fold. -/
theorem mapPoint_fold_curveCell
    (c : ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌) :
    Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map gammaFold)) (curveCell u c) =
      curveCell u (((Opens.fieldBord (colouredFrameType Y)).map DimensionOne.foldTwo).app (op ⦋0⦌)
        c) := by
  refine (mapPoint_curveCell u gammaFold c).trans ?_
  have e : curveArrow gammaFold (𝟙 ⦋0⦌) = DimensionOne.foldTwo :=
    Prod.ext (SegalGamma.hom_ext (by decide +revert)) rfl
  rw [e]

/-- An end of the value of a curve is the value of its end. -/
theorem levelMap_δ_curveCell
    (c : ((Opens.fieldBord (colouredFrameType Y)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌)
    (i : Fin 2) :
    HigherCat.Bridge.levelMap
        (W := NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
        (SimplexCategory.δ i) (curveCell u c) =
      curveCell u (((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow i)).app
        (op ⦋0⦌) c) :=
  levelMap_curveCell u _ c

/-- **The lower elbow ends at the fold of its two ends.** -/
theorem endOf_curveCell_lower (f : C(ℝ, Y)) :
    endOf (W := NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
        (curveCell u (((recolour f).app _).app (op ⦋0⦌) openLowerVertex.1)) =
      Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map gammaFold))
        (curveCell u (((recolour f).app _).app (op ⦋0⦌) openLowerEnds.1)) := by
  refine (levelMap_δ_curveCell u _ 0).trans ?_
  refine Eq.trans ?_ (mapPoint_fold_curveCell u _).symm
  exact congrArg (curveCell u) ((ConcreteCategory.congr_hom (NatTrans.congr_app
      ((recolour f).naturality (DimensionOne.endArrow 0)) (op ⦋0⦌)) openLowerVertex.1).symm.trans
    ((congrArg (((recolour f).app _).app (op ⦋0⦌)) map_lowerElbow_target).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((recolour f).naturality DimensionOne.foldTwo) (op ⦋0⦌)) openLowerEnds.1)))

/-- **The upper elbow starts at the fold of its two ends.** -/
theorem startOf_curveCell_upper (f : C(ℝ, Y)) :
    startOf (W := NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
        (curveCell u (((recolour f).app _).app (op ⦋0⦌) lineArrowVertex)) =
      Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map gammaFold))
        (curveCell u (((recolour f).app _).app (op ⦋0⦌) lineEndsVertex)) := by
  refine (levelMap_δ_curveCell u _ 1).trans ?_
  refine Eq.trans ?_ (mapPoint_fold_curveCell u _).symm
  exact congrArg (curveCell u) ((ConcreteCategory.congr_hom (NatTrans.congr_app
      ((recolour f).naturality (DimensionOne.endArrow 1)) (op ⦋0⦌)) lineArrowVertex).symm.trans
    ((congrArg (((recolour f).app _).app (op ⦋0⦌)) map_lineElbow_source).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((recolour f).naturality DimensionOne.foldTwo) (op ⦋0⦌)) lineEndsVertex)))

/-- **The short sides of the triangle of a circle are its two elbows.** -/
theorem edgeOf_curveCell_circle (g : C(UnitCircle, Y)) :
    edgeOf (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
          (curveCell u (circleVertex g)) 0 1 =
        curveCell u (((recolour (g.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1) ∧
      edgeOf (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
          (curveCell u (circleVertex g)) 1 2 =
        curveCell u (((recolour (g.comp (circlePoint 1))).app _).app (op ⦋0⦌) lineArrowVertex) := by
  have h : ∀ (i j : Fin 3) (q : Fin 2),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left = SimplexCategory.Hom.mk (shortEdge q) →
      edgeOf (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
          (curveCell u (circleVertex g)) i j =
        curveCell u (((Opens.fieldBord (colouredFrameType Y)).map
          (((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk (shortEdge q)) :
            DimensionOne.Index.mk 1 2 ⟶ DimensionOne.Index.mk 1 1))).app (op ⦋0⦌)
              (circleVertex g)) := fun i j q e ↦ by
    refine (congrArg (fun θ ↦ HigherCat.Bridge.levelMap
      (W := NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma))) θ
      (curveCell u (circleVertex g))) e).trans ?_
    exact levelMap_curveCell u _ _
  exact ⟨(h 0 1 0 (by decide)).trans (congrArg (curveCell u) (map_circleVertex_lower g)),
    (h 1 2 1 (by decide)).trans (congrArg (curveCell u) (map_circleVertex_upper g))⟩

/-- **The circle has scalars.** -/
theorem hasScalars_curveCell_circle (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (hF : Canon.IsInjectivelyFibrant Z) (g : C(UnitCircle, Y)) :
    HasScalars (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
      (curveCell u (circleVertex g)) := by
  obtain ⟨h₀, h₁⟩ := edgeOf_curveCell_circle u g
  have e := congrArg (curveCell u) (recolour_lowerEnds g)
  have hlo := isEquivalence_bend_lowerCell hZ hF u (g.comp (circlePoint 0)) (o := ⟨_⟩) rfl
    (endOf_curveCell_lower u _)
  have hs : startOf (W := NUpleSimplicialSpace.cells 1
        ((Functor.curry.obj Z).obj ((1 : ℕ) : SegalGamma)))
      (curveCell u (((recolour (g.comp (circlePoint 1))).app _).app (op ⦋0⦌) lineArrowVertex)) =
      Bridge.mapPoint (cellsMap 1 ((Functor.curry.obj Z).map gammaFold))
        (curveCell u (((recolour (g.comp (circlePoint 0))).app _).app (op ⦋0⦌)
          openLowerEnds.1)) :=
    (startOf_curveCell_upper u _).trans (congrArg _ e.symm)
  have hup := isEquivalence_bendOut_upperCell hZ hF u (g.comp (circlePoint 1)) (o := ⟨_⟩)
    (startOf_curveCell_upper u _) rfl
  have hup' : ∀ w, w = middleUpper hZ u (g.comp (circlePoint 1)) →
      ∀ hw : _ = ((labelMap hZ gammaFold).obj w).mark,
        (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hZ w)
          ((valueArr (isSegalSpace_cells_row hZ oneLabel) (isSegalSpace_cells_column hZ oneLabel)
            (upperCell u (g.comp (circlePoint 1))) (x := ((labelMap hZ gammaFold).obj w).mark) hw
            rfl) : _ ⟶ (⟨_⟩ : LabelBicat hZ oneLabel))).IsEquivalence := by
    rintro _ rfl _
    exact hup
  exact hasScalars_of_isEquivalence (hC := hZ) (hbend := hlo)
    (hbendOut := hup' _ (congrArg MarkedBicat.mk e) hs) _
    ⟨curveCell u (((recolour (g.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerEnds.1)⟩
    (a := ⟨_⟩) (c := ⟨_⟩) h₀ h₁ rfl (endOf_curveCell_lower u _) hs rfl

end CobordismLow.Slices
