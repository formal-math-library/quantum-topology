/-
Moves of rectangles which do not move their points are invertible.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedInvertible

/-!
# Invertible moves in the closed cells

The cell of a rectangle with one step in each direction is invertible as soon as the point of the
rectangle lies, up to a path, among the points with no step in the first direction: the values in
the closed cells are natural in the grid, and an arrow of a row whose cell moves along the grid is
invertible.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.isIso_rowCell_of_π₀_eq`,
  `FusionFieldTheory.CosliceTwo.SquareValues.isIso_moveCircle_of_π₀_eq`: **invertible moves.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues F (closedSteps (Z := Z) m o))

/-- A point joined to one without steps in the first direction has such a value, up to a path. -/
theorem exists_π₀_valueAt_eq (c : ⦋1⦌ ⟶ ⦋1⦌) {x : (F.obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌}
    {y : (F.obj (op (pairIndex ⦋0⦌ ⦋1⦌))) _⦋0⦌}
    (hy : SSet.π₀.mk x = SSet.π₀.mk ((F.map sideStep).app (op ⦋0⦌) y)) :
    ∃ w, SSet.π₀.mk (((hoPullbackFunctor.fst (stepEnds Z m)
        (pointMapOf _ (endsPoint m o))).app (op (pairIndex ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌)
          (V.valueAt (q := op (pairIndex ⦋1⦌ ⦋1⦌)) c x)) =
      SSet.π₀.mk (((stepCells Z m ⦋1⦌).map sideStep).app (op ⦋0⦌) w) := by
  let p := hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m o))
  let ψ : F.obj (op (pairIndex ⦋1⦌ ⦋1⦌)) ⟶ (stepCells Z m ⦋1⦌).obj (op (pairIndex ⦋1⦌ ⦋1⦌)) :=
    lift (SSet.const (show (chainsInto.obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌ from c)) (𝟙 _) ≫
      V.value.app (op (pairIndex ⦋1⦌ ⦋1⦌)) ≫ p.app (op (pairIndex ⦋1⦌ ⦋1⦌))
  have h := congrArg (SSet.mapπ₀ ψ) hy
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine ⟨(p.app (op (pairIndex ⦋0⦌ ⦋1⦌))).app (op ⦋0⦌)
    (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋1⦌)) c y), h.trans (congrArg SSet.π₀.mk ?_)⟩
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (p.naturality sideStep) (op ⦋0⦌)) (V.valueAt _ y))
  refine Eq.trans (congrArg ((p.app (op (pairIndex ⦋1⦌ ⦋1⦌))).app (op ⦋0⦌))
    (show V.valueAt (q := op (pairIndex ⦋1⦌ ⦋1⦌)) c ((F.map sideStep).app (op ⦋0⦌) y) =
      (((closedSteps m o).map sideStep).app (op ⦋0⦌))
        (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋1⦌)) c y) from
      (congrArg (V.valueAt (q := op (pairIndex ⦋1⦌ ⦋1⦌)) · _) (Category.id_comp c).symm).trans
        (V.map_valueAt sideStep c y).symm)) rfl

variable {n : SimplexCategory} (D : RectangleData F n)
  (hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) m o))))

include hZ

/-- **The cell of a rectangle whose point is joined to one without steps in the first direction
is invertible.** -/
theorem isIso_rowCell_of_π₀_eq {f₀ f₁ : ⦋0⦌ ⟶ n} (c : ⦋1⦌ ⟶ ⦋1⦌) (f g : ⦋1⦌ ⟶ n)
    (h : IsBelow f g) (e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ f = f₀)
    (e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ f = f₁) (h₀ : IsBelow f₀ g) (h₁ : IsBelow f₁ g)
    {y : (F.obj (op (pairIndex ⦋0⦌ ⦋1⦌))) _⦋0⦌}
    (hy : SSet.π₀.mk (D.point f g h) = SSet.π₀.mk ((F.map sideStep).app (op ⦋0⦌) y)) :
    IsIso (V.rowCell D hW c f g h e₀ e₁ h₀ h₁) := by
  obtain ⟨hrows, hcols⟩ := isSegalSpace_stepSpace_closedSteps m o hZ
  refine isIso_of_isIso_image hrows hcols (e := V.rowPoint D c f₀ g h₀)
    (e' := V.rowPoint D c f₁ g h₁) _ ?_
  rw [pinnedImage]
  refine (congrArg (fun t ↦ HoArrow.IsIso (HoArrow.map _ t)) (HoPoint.arrow_edgeHom _ _ _)).mpr ?_
  rw [HoArrow.map_ofEdge]
  refine (HoArrow.isIso_ofEdge_iff _).2 ?_
  refine (congrArg (IsInvertible ((stepSpace (closedSteps m o)).obj (op ⦋1⦌)))
    (pinnedι_pinPoint (V.vertexPaths D c f g h))).mpr ?_
  exact isInvertible_closedRow hZ (V.exists_π₀_valueAt_eq c hy)

variable {N : ℕ} (D' : RectangleData F ⦋N⦌)

/-- **The move of the edge of a vertex is invertible** when its rectangle is joined to one without
steps in the first direction. -/
theorem isIso_moveCircle_of_π₀_eq (f f' i : Fin (N + 1)) (hf : f ≤ f') (hi : i ≤ f)
    {y : (F.obj (op (pairIndex ⦋0⦌ ⦋1⦌))) _⦋0⦌}
    (hy : SSet.π₀.mk (D'.point (SimplexCategory.mkOfLe f f' hf) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i)
        fun _ z ↦ by fin_cases z; exacts [hi, hi.trans hf]) =
      SSet.π₀.mk ((F.map sideStep).app (op ⦋0⦌) y)) :
    IsIso (V.moveCircle (hW := hW) D' f f' i hf hi) :=
  V.isIso_rowCell_of_π₀_eq hZ D' hW _ _ _ _ _ _ _ _ hy

end FusionFieldTheory.CosliceTwo.SquareValues
