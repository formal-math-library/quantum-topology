/-
The circles of points coming from the label zero are equivalences.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CompleteOver
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Circles from the label zero

At the label zero the closed cells have one component at every place.  So for values which follow
the changes of label the circle of a point in the component of the image of one from the label
zero lies over an idle edge and is an equivalence.

## Main results

* `FusionFieldTheory.CosliceTwo.subsingleton_π₀_closedSteps_zero`: one component at the label zero.
* `FusionFieldTheory.CosliceTwo.SquareValues.isInvertible_pointCircle_of_unit`: **circles of
  points from the label zero.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (toUnit toUnit_unique)
open FusionFieldTheory.Codiagonal (IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- At the label zero the closed cells have one component at every place. -/
theorem subsingleton_π₀_closedSteps_zero (o : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    Subsingleton (SSet.π₀ ((closedSteps (Z := Z) 0 o).obj q)) := by
  have hk : ∀ n, SSet.KanComplex ((stepCells Z 0 n).obj q) := fun n ↦
    (isInjectivelyFibrant_stepCells 0 hZ' n).kanComplex_obj q
  have : SSet.KanComplex ((stepCells Z 0 ⦋0⦌ ⊗ stepCells Z 0 ⦋0⦌).obj q) :=
    (Canon.isInjectivelyFibrant_tensor (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)
      (isInjectivelyFibrant_stepCells 0 hZ' ⦋0⦌)).kanComplex_obj q
  have : SSet.KanComplex ((𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})).obj q) :=
    isInjectivelyFibrant_tensorUnit.kanComplex_obj q
  have := hk ⦋1⦌
  have h₀ := isWeakEquivalence_toUnit_stepCells hZ ⦋0⦌ q
  have h₂ : HigherCat.IsWeakEquivalence
      (toUnit ((stepCells Z 0 ⦋0⦌ ⊗ stepCells Z 0 ⦋0⦌).obj q)) := by
    change HigherCat.IsWeakEquivalence
      (toUnit ((stepCells Z 0 ⦋0⦌).obj q ⊗ (stepCells Z 0 ⦋0⦌).obj q))
    rw [toUnit_unique (toUnit _) ((toUnit ((stepCells Z 0 ⦋0⦌).obj q) ⊗ₘ
      toUnit ((stepCells Z 0 ⦋0⦌).obj q)) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
    exact (isWeakEquivalence_tensorHom h₀ h₀).comp (isWeakEquivalence_of_isIso _)
  let g := (pointMapOf (stepCells Z 0 ⦋0⦌ ⊗ stepCells Z 0 ⦋0⦌) (endsPoint 0 o)).app q
  have hg : HigherCat.IsWeakEquivalence g := by
    refine IsWeakEquivalence.of_comp_right h₂ ?_
    rw [toUnit_unique (g ≫ toUnit _) (𝟙 (𝟙_ SSet.{0}))]
    exact isWeakEquivalence_id _
  have hfst : HigherCat.IsWeakEquivalence (hoPullback.fst ((stepEnds Z 0).app q) g) :=
    isWeakEquivalence_hoPullback_fst_of_right _ hg
  refine ⟨fun a b ↦ hfst.bijective_mapπ₀.1
    ((isWeakEquivalence_toUnit_stepCells hZ ⦋1⦌ q).bijective_mapπ₀.1 ?_)⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  exact ((congrArg _ (SSet.mapπ₀_mk _ a)).trans (SSet.mapπ₀_mk _ _)).trans
    ((congrArg _ (SSet.mapπ₀_mk _ b)).trans (SSet.mapπ₀_mk _ _)).symm

namespace SquareValues

variable {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))

include hZ hZ' hV in
/-- **The circle of a point from the label zero is an equivalence.** -/
theorem isInvertible_pointCircle_of_unit {m : ℕ}
    {hr : ∀ a, IsSegalSpace ((stepSpace (closedSteps (Z := Z) m (unitStep y m))).obj a)}
    {hc : ∀ b, IsSegalSpace
      (stepSpace (closedSteps (Z := Z) m (unitStep y m)) ⋙ (evaluation _ _).obj b)}
    (p : ((surfaces Z m (unitPointAt z₀ m)).obj (op ⦋0⦌)) _⦋0⦌)
    (p₀ : ((surfaces Z 0 (unitPointAt z₀ 0)).obj (op ⦋0⦌)) _⦋0⦌)
    (hp : SSet.π₀.mk p = SSet.π₀.mk (((surfacesLabel (SegalGamma.unitHom (m : ℕ))
      (familyTotalLabel_unit (levels Z) (SegalGamma.unitHom (m : ℕ)) ⦋0⦌ z₀)).app (op ⦋0⦌)).app
        (op ⦋0⦌) p₀)) :
    CobordismLow.DimensionTwo.DualPart.IsInvertible
      ((V m).pointCircle (hW := isMarked_pinned hr hc) p) := by
  let f : @Quiver.Hom SegalGamma _ (0 : ℕ) (m : ℕ) := SegalGamma.unitHom (m : ℕ)
  let ψ := stepSpaceMap (closedLabel f y)
  let x₀ : levelPoint (stepSpace (closedSteps (Z := Z) 0 (unitStep y 0))) 0 :=
    ((closedStepsPoint 0 (unitStep y 0)).app (op (Codiagonal.pairIndex ⦋0⦌ ⦋0⦌))).app (op ⦋0⦌)
      PUnit.unit
  refine isInvertible_of_π₀_eq_degenerate hr hc _ (mapPoint ψ x₀) ?_
  let i := SimplexCategory.const ⦋0⦌ ⦋0⦌ 0
  let j := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  let T := surfaceRestrict Z m (unitPointAt z₀ m) i j (isBelow_vertexLe fun _ ↦ le_rfl) ≫
    (V m).valueMap (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌)
  refine (congrArg SSet.π₀.mk ((pinnedι_pinPoint _).trans
    ((V m).valueMap_app (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) _).symm)).trans ?_
  refine (Bridge.π₀_mk_app_eq T hp).trans ?_
  have hval : T.app (op ⦋0⦌) (((surfacesLabel f
      (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)).app (op ⦋0⦌)).app (op ⦋0⦌) p₀) =
      mapPoint (stepSpaceMap (closedLabel f y))
        (show levelPoint (stepSpace (closedSteps (Z := Z) 0 (unitStep y 0))) 1 from
          (V 0).rectValue (surfaceData p₀) (𝟙 ⦋1⦌) i j (isBelow_vertexLe fun _ ↦ le_rfl)) := by
    refine ((V m).valueMap_app (q := op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌)) (𝟙 ⦋1⦌) _).trans ?_
    refine Eq.trans ?_ (map_rectValue_eq (hV f) (surfaceData p₀) (𝟙 ⦋1⦌) i j _).symm
    rw [← surfaceData_surfacesLabel f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀) p₀]
    rfl
  rw [hval]
  refine (Bridge.π₀_mk_app_eq _ ((subsingleton_π₀_closedSteps_zero hZ hZ' (unitStep y 0)
    (op (Codiagonal.pairIndex ⦋0⦌ ⦋1⦌))).elim _
      (SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)))).trans (congrArg SSet.π₀.mk ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (ψ.naturality (SimplexCategory.σ (0 : Fin 1)).op) (op ⦋0⦌)) (op ⦋0⦌)) x₀

end SquareValues

end FusionFieldTheory.CosliceTwo
