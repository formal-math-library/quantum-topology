/-
The values at the points of surfaces start at the reading of the base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CellFibres
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ConstantSteps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadTarget

/-!
# The first values at the points of surfaces

Values of squares over closed steps which are the closed point at the last chain and whose cells
are read as those of the squares of the levels are homotopic to the values of the levels at the
same step: the cells agree relative to the last chain, and the paths to the closed point are
unique relative to it.  So their first values are the reading of the base into the hub.

## Main results

* `FusionFieldTheory.CosliceTwo.sameClass_value_of_cells`: values with one cell are homotopic.
* `FusionFieldTheory.CosliceTwo.exists_sameClass_endsBase`: **the first values read the base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- **Values at one closed point with homotopic cells are homotopic.** -/
theorem sameClass_value_of_cells {D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (V V' : SquareValues D (closedSteps (Z := Z) 1 (unitStep y 1)))
    (hV : V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit)
    (hV' : V'.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit)
    (h : SameClass
      (V.value ≫ hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))
      (V'.value ≫
        hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))) :
    SameClass V.value V'.value := by
  have hF := isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌
  have h₀ := isInjectivelyFibrant_stepCells 1 hZ' ⦋0⦌
  let p := hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1)))
  have hlast : ∀ U : SquareValues D (closedSteps (Z := Z) 1 (unitStep y 1)),
      U.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
        PUnit.unit →
      atChain 1 D ≫ U.value = toUnit D ≫ closedStepsPoint 1 (unitStep y 1) := fun U hU ↦
    U.value_last.trans (congrArg (toUnit D ≫ ·)
      ((congrArg (pointMapOf _) hU).trans (eq_pointMapOf _).symm))
  have hp : closedStepsPoint 1 (unitStep y 1) ≫ p =
      pointMapOf (stepCells Z 0 ⦋1⦌) y ≫ (stepFamily Z ⦋1⦌).map (SegalGamma.unitHom (1 : ℕ)) :=
    (hoPullbackMk_fst _ _ _ _ _).trans (pointMapOf_comp y _).symm
  have hz : Canon.mapSpace.ofHom (atChain 1 D ≫ V.value ≫ p) =
      Canon.mapSpace.ofHom (toUnit D ≫ pointMapOf (stepCells Z 0 ⦋1⦌) y ≫
        (stepFamily Z ⦋1⦌).map (SegalGamma.unitHom (1 : ℕ))) :=
    congrArg Canon.mapSpace.ofHom ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ p) (hlast V hV)).trans ((Category.assoc _ _ _).trans
        (congrArg (toUnit D ≫ ·) hp))))
  exact sameClass_of_fibre hF (Canon.isInjectivelyFibrant_tensor h₀ h₀) (atChain 1 D)
    (isWeakEquivalence_precomp_atChain_stepPairs hZ hZ' 1 D 1)
    ((hlast V hV).trans (hlast V' hV').symm)
    (π₀_mk_strictVertex_atChain_eq hZ hZ' D y hz _ _ h)

variable (E : UnitExtensions Z) {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
    (closedSteps (Z := Z) 1 (unitStep y 1)))
  (hV : V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
    PUnit.unit)
  {Ψ : chainsTimes (levelsModel Z 1 ⦋1⦌) ⟶ stepCells Z 1 ⦋1⦌}
  (hΨ : SameClass (E.levelsSquareAt 1 ≫ hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1))
    (chainsInto ◁ Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ Ψ))
  (h : SameClass (V.value ≫ hoPullbackFunctor.fst (stepEnds Z 1)
      (pointMapOf _ (endsPoint 1 (unitStep y 1))))
    (chainsInto ◁ endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ Ψ))

include hZ hZ' hV hΨ h in
/-- **The first values are read in the hub by every reading of the base, and the unit values are
the closed point.** -/
theorem sameClass_endsBase_of_cells :
    (∀ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1,
      SameClass
        (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
        (baseClosedHub Z) →
      SameClass ((atChain 0 _ ≫ V.value) ≫
          closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl)
        (endsBase z₀ ≫ g)) ∧
    ∀ {W : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
      (x : W ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
      (z : W ⟶ ((modelFamily (levels Z)).obj (op ⦋1⦌)).obj ((0 : ℕ) : SegalGamma)),
      x ≫ endsEdges z₀ = z ≫ familyUnit (modelFamily (levels Z)) →
      SameClass (chainsInto ◁ x ≫ V.value) (toUnit _ ≫ closedStepsPoint 1 (unitStep y 1)) := by
  obtain ⟨V', -, -, hV', hg, hu, hcell⟩ := exists_baseValues hZ hZ' E z₀ y
  have k : SameClass V.value V'.value :=
    sameClass_value_of_cells hZ hZ' V V' hV hV' (h.trans (hcell Ψ hΨ).symm)
  exact ⟨fun g hg' ↦ (Canon.mapSpace.π₀_mk_ofHom_comp_right
      (Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 0 _) k) _).trans (hg g hg'),
    fun x z hxz ↦ (Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ x) k).trans (hu x z hxz)⟩

include hZ hZ' hV hΨ h in
/-- **The first values are a reading of the base.** -/
theorem exists_sameClass_endsBase :
    ∃ r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶
        closedSteps (Z := Z) 1 (unitStep y 1),
      SameClass (atChain 0 _ ≫ V.value) (endsBase z₀ ≫ r) := by
  obtain ⟨g, hg⟩ := exists_hubBaseReading hZ hZ'
  have hY : Canon.IsInjectivelyFibrant (closedSteps (Z := Z) 1 (unitStep y 1)) :=
    isInjectivelyFibrant_closedSteps 1 _ hZ'
  have hH : Canon.IsInjectivelyFibrant (hubCells Z 1) := isInjectivelyFibrant_hubCells hZ'
  let c := closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl
  have hc : Canon.IsLevelwiseWeakEquivalence c := fun q ↦
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_closedHubMap rfl hZ hZ' q)
  obtain ⟨r, hr⟩ := exists_sameClass_lift hY hH hc g
  refine ⟨r, sameClass_of_postcomp hY hH hc ?_⟩
  exact ((sameClass_endsBase_of_cells hZ hZ' E V hV hΨ h).1 g hg).trans
    ((Canon.mapSpace.π₀_mk_ofHom_comp_left _ hr).symm.trans
      (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.assoc _ _ _).symm))

end FusionFieldTheory.CosliceTwo
