/-
Dead lines in a target presented by bimodule categories.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LastHubs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian
import Canon.Other.Proofs.Category.AdjointEquivalence

/-!
# Dead lines in a presented target

The values of the squares exist at the points of surfaces at units and follow the changes of
label.  When the hub of one circle is presented by bimodule categories and the closed cells map to
it cartesian on edges, whiskering keeps null cells and every circle is there the image of a
bimodule category, so dead lines obey their rules with no assumption on the objects: a composite
with a dead part is dead, a degenerate line is dead only at a zero circle, and the fold of a pair
from circles in one component is dead with its first part.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_surfaceValues`: values at the points of surfaces.
* `FusionFieldTheory.CosliceTwo.whiskersNull_closedSteps`: whiskering keeps null cells.
* `FusionFieldTheory.CosliceTwo.SquareValues.IsDeadLine.fold_of_starts`: **folds.**
* `FusionFieldTheory.CosliceTwo.exists_deadRules`: **the rules of dead lines.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Dualizable (pt objMark twoPt isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open FusionFieldTheory.Handles (labelHubMap markMapToHub)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3}

/-- **Values at the points of surfaces at units**: the values of the squares in the closed cells
are found there, the first ones read at the corners, and the changes of label carry values and
heads. -/
theorem exists_surfaceValues (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z)
    (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) :
    ∃ (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
      (V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
        (closedSteps (Z := Z) m (unitStep y m))),
      (∀ m : ℕ, MovesAtStart (V m)) ∧
      (∀ (m : ℕ) (a : SimplexCategoryᵒᵖ), (firstLine.op ⋙ closedSteps m (unitStep y m)).map
          (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ (V m).head.app a =
        CartesianMonoidalCategory.fst _ _ ≫ (firstLine.op ⋙ closedSteps m (unitStep y m)).map
          (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
      (∀ m : ℕ, (V m).base =
        ((closedStepsPoint m (unitStep y m)).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) ∧
      (∀ m : ℕ, ∃ (φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌)
          (Φ : levelsModel Z m ⦋0⦌ ⟶ stepCells Z m ⦋1⦌)
          (C : levelsModel Z m ⦋1⦌ ⟶ stepCells Z m ⦋1⦌),
        toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m ∧
        Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m ≫ Φ =
          (((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m) ≫ φ ∧
        unitStep y m = (Φ.app (op (zeroIndex 2))).app (op ⦋0⦌)
          (totalPoint Z m (unitPointAt z₀ m)) ∧
        SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C)
          (arrowCorner Z m ≫ φ) ∧
        SameClass (atChain 0 _ ≫ (V m).value ≫
            hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m (unitStep y m))))
          (endsArrow Z m (totalPoint Z m (unitPointAt z₀ m)) ≫ C)) ∧
      (∃ Ψ₀, IsEdgeRead Z Ψ₀ ∧ ∀ m : ℕ, SameClass
        ((V m).value ≫ hoPullbackFunctor.fst (stepEnds Z m)
          (pointMapOf _ (endsPoint m (unitStep y m))))
        (chainsInto ◁ endsArrow Z m (totalPoint Z m (unitPointAt z₀ m)) ≫
          Ψ₀.app (m : SegalGamma))) ∧
      ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
        SquareValues.IsCarried (V m) (V m')
          (endsLabel f (levelsFamily_map_totalPoint f
            (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
          (closedLabel f y) := by
  obtain ⟨y, V, hV, hΨ, hc⟩ := exists_closedValues hZ hZ' (totalPoint Z 0 z₀)
  suffices key : ∀ (p : ∀ m : ℕ, ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌),
      unitObject (totalPoint Z 0 z₀) = p →
      ∀ (hp : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
        (((levelsFamily Z ⦋0⦌).map f).app (op (zeroIndex 2))).app (op ⦋0⦌) (p m) = p m'),
      ∃ V : ∀ m : ℕ, SquareValues (endsDomain Z m (p m)) (closedSteps (Z := Z) m (unitStep y m)),
        (∀ m : ℕ, MovesAtStart (V m)) ∧
        (∀ (m : ℕ) (a : SimplexCategoryᵒᵖ), (firstLine.op ⋙ closedSteps m (unitStep y m)).map
            (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ (V m).head.app a =
          CartesianMonoidalCategory.fst _ _ ≫ (firstLine.op ⋙ closedSteps m (unitStep y m)).map
            (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
        (∀ m : ℕ, (V m).base =
          ((closedStepsPoint m (unitStep y m)).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) ∧
        (∀ m : ℕ, ∃ (φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌)
            (Φ : levelsModel Z m ⦋0⦌ ⟶ stepCells Z m ⦋1⦌)
            (C : levelsModel Z m ⦋1⦌ ⟶ stepCells Z m ⦋1⦌),
          toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m ∧
          Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m ≫ Φ =
            (((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m) ≫ φ ∧
          unitStep y m = (Φ.app (op (zeroIndex 2))).app (op ⦋0⦌)
            (p m) ∧
          SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C)
            (arrowCorner Z m ≫ φ) ∧
          SameClass (atChain 0 _ ≫ (V m).value ≫
              hoPullbackFunctor.fst (stepEnds Z m) (pointMapOf _ (endsPoint m (unitStep y m))))
            (endsArrow Z m (p m) ≫ C)) ∧
        (∃ Ψ₀, IsEdgeRead Z Ψ₀ ∧ ∀ m : ℕ, SameClass
          ((V m).value ≫ hoPullbackFunctor.fst (stepEnds Z m)
            (pointMapOf _ (endsPoint m (unitStep y m))))
          (chainsInto ◁ endsArrow Z m (p m) ≫ Ψ₀.app (m : SegalGamma))) ∧
        ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
          SquareValues.IsCarried (V m) (V m') (endsLabel f (hp f)) (closedLabel f y) from
    ⟨y, key _ (funext fun m ↦ levelsFamily_map_totalPoint (SegalGamma.unitHom (m : ℕ)) rfl)
      fun f ↦ levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)⟩
  rintro p rfl hp
  exact ⟨V, fun m ↦ (hV m).1, fun m ↦ (hV m).2.1, fun m ↦ (hV m).2.2.1, fun m ↦ (hV m).2.2.2, hΨ,
    fun f ↦ isCarried_endsLabel f (hp f) (hc f)⟩

section Labels

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{0, 0, 1} k}
  {g : (A.obj (1 : ℕ)).Obj} (hobj : P.obj C = g) {H : NUpleSimplicialSpace.{0} 2}
  (hH : IsCompleteNFoldSegal H) (Θ : (A.obj (1 : ℕ)).homSpace g g ⟶ H)
  (hΘ : ∀ K, IsWeakEquivalence (Θ.app K))

include hobj in
/-- The labels of bimodule categories among the arrows at a point named by the presentation. -/
theorem exists_labels : ∃ L : FinBimodCat k C C → ((A.obj (1 : ℕ)).homSpace g g).Obj,
    ∀ M, L M ≍ P.one M := by
  subst hobj
  exact ⟨fun M ↦ P.one M, fun _ ↦ HEq.rfl⟩

include hobj hΘ in
/-- Marks of a hub of the arrows at such a point are labels, up to equivalence. -/
theorem exists_label_equivalence (L : FinBimodCat k C C → ((A.obj (1 : ℕ)).homSpace g g).Obj)
    (hL : ∀ M, L M ≍ P.one M) (b : MarkedBicat (isMarked_cells hH)) :
    ∃ M, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete g g) hH Θ).pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete g g) (L M))) b) := by
  subst hobj
  obtain ⟨M, hM⟩ := Handles.exists_twoPt_equivalence P hH Θ hΘ b
  refine ⟨M, ?_⟩
  rw [eq_of_heq (hL M)]
  exact hM

end Labels

section Null

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {g : (A.obj (1 : ℕ)).Obj} (hobj : P.obj (vect k) = g)
  {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Θ : (A.obj (1 : ℕ)).homSpace g g ⟶ H) (hΘ : ∀ K, IsWeakEquivalence (Θ.app K))
  {Y : SimplicialObject (SimplicialObject SSet.{0})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} (ψ : Y ⟶ H.cells 1)
  (hψ : IsCartesianOnEdges ψ)

include hobj hH hΘ hψ in
/-- **Whiskering keeps null cells** over a hub presented by bimodule categories. -/
theorem whiskersNull_closedSteps : WhiskersNull (MarkedBicat (isMarked_pinned hr hc)) := by
  subst hobj
  exact fun p _ _ _ h ↦ Handles.isNullHom_whiskerLeft P hH Θ hΘ (hr := hr) (hc := hc) ψ hψ p h

end Null

namespace SquareValues

variable {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) (closedSteps (Z := Z) m o))
  {hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) m o)))}

/-- Points of surfaces in one component have circles with marks in one component. -/
theorem π₀_mk_circleObj_eq {p q : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
    (h : SSet.π₀.mk p = SSet.π₀.mk q) :
    SSet.π₀.mk (V.circleObj (surfaceData p) 0 : MarkedBicat hW).mark =
      SSet.π₀.mk (V.circleObj (surfaceData q) 0 : MarkedBicat hW).mark := by
  let i := SimplexCategory.const ⦋0⦌ ⦋0⦌ 0
  let l := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  let T := surfaceRestrict Z m z i i (isBelow_self i) ≫
    V.valueMap (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) l
  have hT : ∀ r, T.app (op ⦋0⦌) r = (V.circleObj (surfaceData r) 0 : MarkedBicat hW).mark :=
    fun r ↦ V.valueMap_app (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌)) l _
  rw [← hT, ← hT]
  exact π₀_mk_app_eq T h

end SquareValues

/-- The start of a surface of length one. -/
abbrev surfaceStart {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    (φ : ((surfaces Z m z).obj (op ⦋1⦌)) _⦋0⦌) : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌ :=
  ((surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) φ

section Rules

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    SquareValues.IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))
  {k : Type} [Field k] [PerfectField k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hC : ∀ m : SegalGamma, IsCompleteNFoldSegal (relHom (F.map (SegalGamma.unitHom m))))
  {Θ : ∀ m : SegalGamma, (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) ⟶
    relHom (F.map (SegalGamma.unitHom m))}
  (hΘ : ∀ m K, IsWeakEquivalence ((Θ m).app K))
  (hΘn : ∀ {m m' : SegalGamma} (f : m ⟶ m'), labelHubMap e f ≫ Θ m' =
    Θ m ≫ relHomMap (𝟙 _) (F.map f) (Handles.map_unitHom_comp F f))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (hω : IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))))

include hV hobj hC hΘ hΘn hω in
/-- **The fold of a pair with a dead first part is dead** when the two parts start in one
component of circles. -/
theorem SquareValues.IsDeadLine.fold_of_starts
    (φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌)
    (hstart : SSet.π₀.mk (surfaceStart (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) =
      SSet.π₀.mk (surfaceStart (labelSurface (SegalGamma.segalMorphism 2 (1 : Fin 2)) φ)))
    (h : (V 1).IsDeadLine
      (isMarked_pinned (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
        (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2)
      (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) :
    (V 1).IsDeadLine
      (isMarked_pinned (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
        (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2)
      (labelSurface SegalGamma.fold φ) := by
  obtain ⟨L, hL⟩ := exists_labels P hobj
  have hs := isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ
  let hW := isMarked_pinned hs.1 hs.2
  let G := markMapToHub (hC (1 : ℕ)) hs.1 hs.2 (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))
  let ψ : Fin 2 → ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌ :=
    fun β ↦ labelSurface (SegalGamma.segalMorphism 2 β) φ
  have hc : ∀ β, ((V 1).circleObj (surfaceData (surfaceStart (ψ β))) 0 : MarkedBicat hW) =
      (V 1).circleObj (surfaceData (ψ β)) 0 := fun β ↦ by
    unfold surfaceStart
    rw [surfaceData_map]
    exact (V 1).circleObj_comap (surfaceData (ψ β)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) 0
  obtain ⟨Q, ⟨EQ⟩⟩ := exists_label_equivalence P hobj (hC (1 : ℕ)) (Θ (1 : ℕ)) (hΘ _) L hL
    (G.pseudofunctor.obj ((V 1).circleObj (surfaceData (ψ 0)) 0))
  have hmove : Nonempty (Bicategory.Equivalence
      (G.pseudofunctor.obj ((V 1).circleObj (surfaceData (ψ 0)) 0))
      (G.pseudofunctor.obj ((V 1).circleObj (surfaceData (ψ 1)) 0))) := by
    refine Extension.nonempty_equivalence_of_π₀_eq
      (fun a ↦ (hC (1 : ℕ)).1.1.isSegalSpace_cells_row (by omega) a)
      (fun b ↦ (hC (1 : ℕ)).1.1.isSegalSpace_cells_column one_pos (by omega) b) ?_
    refine π₀_mk_app_eq _ ?_
    rw [← hc 0, ← hc 1]
    exact (V 1).π₀_mk_circleObj_eq hstart
  refine IsDeadLine.fold hZ hV P hobj L hL (Q := Q) hC hΘ hΘn ω hω φ (fun β ↦ ?_)
    (fun β ↦ nonempty_lastObj_equivalence hZ hV P hobj L hL hC hΘ hΘn ω _) h
  fin_cases β
  · exact ⟨EQ⟩
  · exact ⟨Canon.AdjointEquivalence.trans EQ hmove.some⟩

end Rules

/-- **The rules of dead lines in a presented target.** There are values at the points of surfaces
at units, following the changes of label, for which dead surfaces of length one at one circle are
dead by components, pass to composites, are dead when degenerate only at zero circles, and pass
from the first part of a pair to its fold when the parts start in one component. -/
theorem exists_deadRules (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)
    {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
    {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
    (α : symmMonoidalFun.resolution A ⟶ F)
    (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))
    (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
    (hω : ∀ y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌,
      IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
        (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))) :
    ∃ (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
      (V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
        (closedSteps (Z := Z) m (unitStep y m)))
      (hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))))),
      (∀ m : ℕ, MovesAtStart (V m)) ∧
      (∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
        SquareValues.IsCarried (V m) (V m')
          (endsLabel f (levelsFamily_map_totalPoint f
            (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
          (closedLabel f y)) ∧
      (∀ x x', SSet.π₀.mk x = SSet.π₀.mk x' →
        ((V 1).IsDeadLine hW x ↔ (V 1).IsDeadLine hW x')) ∧
      (∀ (ℓ : ((relHom (familyLineUnit (levels Z) 1)).obj (op (lineLevel ⦋2⦌))) _⦋0⦌)
        (φ : Fin 3 → ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)) _⦋0⦌),
        (∀ i : Fin 3, SSet.π₀.mk ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌) (φ i)) =
          SSet.π₀.mk (((relHom (familyLineUnit (levels Z) 1)).map
            (lineHom (a := ⦋1⦌) (b := ⦋2⦌) (SimplexCategory.δ i)).op).app (op ⦋0⦌) ℓ)) →
        (V 1).IsDeadLine hW (φ 2) ∨ (V 1).IsDeadLine hW (φ 0) → (V 1).IsDeadLine hW (φ 1)) ∧
      (∀ p, (V 1).IsDeadLine hW (((surfaces Z 1 (unitPointAt z₀ 1)).map
          (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌) p) →
        IsZero ((V 1).circleHom (surfaceData p) hW 0)) ∧
      ∀ φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌,
        SSet.π₀.mk (surfaceStart (SquareValues.labelSurface
            (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) =
          SSet.π₀.mk (surfaceStart (SquareValues.labelSurface
            (SegalGamma.segalMorphism 2 (1 : Fin 2)) φ)) →
        (V 1).IsDeadLine hW
            (SquareValues.labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ) →
          (V 1).IsDeadLine hW (SquareValues.labelSurface SegalGamma.fold φ) := by
  obtain ⟨y, V, hm, -, -, -, -, hV⟩ := exists_surfaceValues hZ hZ' z₀
  obtain ⟨hC, Θ, -, hΘ, hΘn⟩ :=
    Handles.exists_circleHubs P.monoidal.1 P.monoidal.2 e kF α hα
  have hs := isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  have hp : WhiskersNull (MarkedBicat (isMarked_pinned hs.1 hs.2)) :=
    whiskersNull_closedSteps P hobj (hC (1 : ℕ)) (Θ (1 : ℕ)) (hΘ _) (hr := hs.1) (hc := hs.2) _
      (hω y)
  exact ⟨y, V, isMarked_pinned hs.1 hs.2, hm, hV,
    fun _ _ h ↦ SquareValues.isDeadLine_iff_of_π₀_eq hZ (hm 1) hp hT h,
    fun ℓ φ hφ h ↦ SquareValues.IsDeadLine.of_triangle_line hZ hp hT (hm 1) ℓ φ hφ h,
    fun p ↦ (SquareValues.isDeadLine_degenerate_iff p).1,
    fun φ h h' ↦ SquareValues.IsDeadLine.fold_of_starts hZ hV P hobj hC hΘ hΘn ω (hω y) φ h h'⟩

end FusionFieldTheory.CosliceTwo
