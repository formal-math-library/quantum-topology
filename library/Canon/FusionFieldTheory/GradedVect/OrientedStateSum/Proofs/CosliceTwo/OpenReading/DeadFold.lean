/-
The folds of pairs of lines with a dead part.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CircleHubs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.ZeroPairs
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian

/-!
# The fold of a pair with a dead part

A surface of length one at the label of two circles, from a pair of circles of one label to the
unit, has two projections and a fold.  The changes of label carry its cell, and in the hubs of the
circles the fold of a pair with a null part is null.  So when the first projection is dead, so is
the fold.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsDeadLine.fold`: **folds of pairs with a dead part.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt)
open FusionFieldTheory.Boundary (cellsMarkMap)
open FusionFieldTheory.Handles (isNullHom_fold stepSpaceMap_closedLabel_hub)
open FusionFieldTheory.Handles (labelHubMap markMapToHub)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))
  {k : Type} [Field k] [PerfectField k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  (L : FinBimodCat k (vect k) (vect k) →
    ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
  (hL : ∀ M, L M ≍ P.one M) {Q : FinBimodCat k (vect k) (vect k)}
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

/-- A change of label on surfaces at the units. -/
abbrev labelSurface {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (φ : ((surfaces Z m (unitPointAt z₀ m)).obj (op ⦋1⦌)) _⦋0⦌) :
    ((surfaces Z m' (unitPointAt z₀ m')).obj (op ⦋1⦌)) _⦋0⦌ :=
  ((surfacesLabel f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)).app (op ⦋1⦌)).app (op ⦋0⦌) φ

include hV hobj hL hC hΘ hΘn hω in
/-- **The fold of a pair of lines with a dead part is dead**: at the label of two circles, when
both projections go from the circle of one label to the unit and the first is dead. -/
theorem IsDeadLine.fold (φ : ((surfaces Z 2 (unitPointAt z₀ 2)).obj (op ⦋1⦌)) _⦋0⦌)
    (hcirc : ∀ β : Fin 2, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) (hC (1 : ℕ))
          (Θ (1 : ℕ))).pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete _ _) (L Q)))
      ((markMapToHub (hC (1 : ℕ)) (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
          (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2
          (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
            (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))).pseudofunctor.obj
        ((V 1).circleObj (surfaceData (labelSurface (SegalGamma.segalMorphism 2 β) φ)) 0))))
    (hlast : ∀ β : Fin 2, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) (hC (1 : ℕ))
          (Θ (1 : ℕ))).pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete _ _) (L (regular (vect k)))))
      ((markMapToHub (hC (1 : ℕ)) (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
          (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2
          (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
            (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))).pseudofunctor.obj
        ((V 1).lastObj (surfaceData (labelSurface (SegalGamma.segalMorphism 2 β) φ))))))
    (h : (V 1).IsDeadLine
      (isMarked_pinned (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
        (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2)
      (labelSurface (SegalGamma.segalMorphism 2 (0 : Fin 2)) φ)) :
    (V 1).IsDeadLine
      (isMarked_pinned (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1
        (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2)
      (labelSurface SegalGamma.fold φ) := by
  have hs := fun m : ℕ ↦ isSegalSpace_stepSpace_closedSteps (Z := Z) m (unitStep y m) hZ
  let D := surfaceData φ
  let hW₂ := isMarked_pinned (hs 2).1 (hs 2).2
  refine ((V 2).isDeadLine_label_iff SegalGamma.fold _ (hr := (hs 2).1) (hc := (hs 2).2)
    (hr' := (hs 1).1) (hc' := (hs 1).2) (hV SegalGamma.fold) φ).2 ?_
  refine isNullHom_fold P hobj L hL (Q := Q) (hC (2 : ℕ)) (hC (1 : ℕ)) (Θ (2 : ℕ)) (Θ (1 : ℕ))
    (hΘ _)
    (hΘ _) (χ := fun β ↦ relHomMap (𝟙 _) (F.map (SegalGamma.segalMorphism 2 β))
      (Handles.map_unitHom_comp F _))
    (χm := relHomMap (𝟙 _) (F.map SegalGamma.fold) (Handles.map_unitHom_comp F _))
    (fun β ↦ hΘn _) (hΘn _) _ _ hω
    (g := fun β ↦ stepSpaceMap (closedLabel (SegalGamma.segalMorphism 2 β) y))
    (fun β ↦ stepSpaceMap_closedLabel_hub ω y (SegalGamma.segalMorphism 2 β))
    (stepSpaceMap_closedLabel_hub ω y SegalGamma.fold)
    (fun b ↦ cond b ((V 2).circleObj (hW := hW₂) D 0) ((V 2).lastObj D)) (fun b β ↦ ?_)
    (((V 2).isDeadLine_label_iff (SegalGamma.segalMorphism 2 (0 : Fin 2)) _ (hr := (hs 2).1)
      (hc := (hs 2).2) (hr' := (hs 1).1) (hc' := (hs 1).2) (hV _) φ).1 h)
  cases b
  · refine (congrArg (fun t ↦ Nonempty (Bicategory.Equivalence _
      ((markMapToHub (hC (1 : ℕ)) (hs 1).1 (hs 1).2 _).pseudofunctor.obj t))) ?_).mp (hlast β)
    rw [surfaceData_surfacesLabel]
    exact (lastObj_map (hV _) D).symm
  · refine (congrArg (fun t ↦ Nonempty (Bicategory.Equivalence _
      ((markMapToHub (hC (1 : ℕ)) (hs 1).1 (hs 1).2 _).pseudofunctor.obj t))) ?_).mp (hcirc β)
    rw [surfaceData_surfacesLabel]
    exact (circleObj_map (hV _) D 0).symm

end FusionFieldTheory.CosliceTwo.SquareValues
