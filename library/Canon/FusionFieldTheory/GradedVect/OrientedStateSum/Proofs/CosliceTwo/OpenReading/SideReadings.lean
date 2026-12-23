/-
The first values at a unit as readings of the edges of the base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseValues

/-!
# The first values as readings of the base

The first values of squares which are read at the corners are, as cells, readings of the first
edges of the base family, because the corners forget: on the closed rows this reading is the
degeneracy in the top direction.  So the cell of a side is the cell of its row.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_π₀_mk_unitStep`: the image of a step from the label zero is
  degenerate up to paths.
* `FusionFieldTheory.CosliceTwo.exists_sideReading`: **first values read at the base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (pairIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)

include hZ in
/-- The image at a label of a step from the label zero lies in the component of a degenerate
step. -/
theorem exists_π₀_mk_unitStep (m : ℕ) (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌) :
    ∃ u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌,
      SSet.π₀.mk (unitStep y m) = SSet.π₀.mk
        (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app (op (zeroIndex 2))).app (op ⦋0⦌) u) := by
  obtain ⟨c, -⟩ := (isWeakEquivalence_toUnit_stepCells hZ ⦋0⦌ (op (zeroIndex 2))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  obtain ⟨v₀, rfl⟩ := SSet.π₀.mk_surjective c
  have hsub : Subsingleton (SSet.π₀ ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2)))) := by
    have : Subsingleton (SSet.π₀ (𝟙_ SSet.{0})) :=
      ⟨fun a b ↦ by induction a with | _ a => induction b with | _ b => rfl⟩
    exact (isWeakEquivalence_toUnit_stepCells hZ ⦋1⦌ _).bijective_mapπ₀.1.subsingleton
  let σ := SimplexCategory.σ (0 : Fin 1)
  have h : SSet.π₀.mk y =
      SSet.π₀.mk (((stepMove Z 0 σ).app (op (zeroIndex 2))).app (op ⦋0⦌) v₀) :=
    Subsingleton.elim (α := SSet.π₀ _) _ _
  refine ⟨((stepsUnit Z m ⦋0⦌).app (op (zeroIndex 2))).app (op ⦋0⦌) v₀, ?_⟩
  refine (congrArg (SSet.mapπ₀ ((stepsUnit Z m ⦋1⦌).app (op (zeroIndex 2)))) h).trans
    (congrArg SSet.π₀.mk ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (stepMove_stepsUnit Z m σ) (op (zeroIndex 2))) (op ⦋0⦌)) v₀

variable (hZ' : Canon.IsInjectivelyFibrant Z) {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
    (closedSteps (Z := Z) 1 (unitStep y 1)))

include hZ hZ' in
/-- **First values read at the base**: values of squares whose first values are read at the
corners are, as cells, read at the edges of the base by the degeneracy of the rows. -/
theorem exists_sideReading {φ : gridModel Z 1 (sidePlace ⦋0⦌) ⟶ stepCells Z 1 ⦋1⦌}
    (hφ : toGridModel Z 1 (sidePlace ⦋0⦌) ≫ φ = pointValue Z 1)
    {Φ : levelsModel Z 1 ⦋0⦌ ⟶ stepCells Z 1 ⦋1⦌}
    (hΦ : Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) 1 ≫ Φ =
      (((toUnder Z).app (op ⦋0⦌)).app ((1 : ℕ) : SegalGamma) ≫ sidePoint Z 1) ≫ φ)
    {C : levelsModel Z 1 ⦋1⦌ ⟶ stepCells Z 1 ⦋1⦌}
    (hC : SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ C) (arrowCorner Z 1 ≫ φ))
    (hy : unitStep y 1 =
      (Φ.app (op (zeroIndex 2))).app (op ⦋0⦌) (totalPoint Z 1 (totalUnitPoint z₀)))
    (hfst : SameClass (atChain 0 _ ≫ V.value ≫
        hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))
      (endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ C)) :
    ∃ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ stepCells Z 1 ⦋1⦌,
      SameClass ((atChain 0 _ ≫ V.value) ≫
          hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))
        (endsBase z₀ ≫ g) ∧
      SameClass
        (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
        (hoPullbackFunctor.fst _ _ ≫ baseRowsValue Z 1 ⦋1⦌) := by
  let B := baseFamily (firstTwo.obj Z)
  have hY := isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌
  obtain ⟨β, hβ⟩ := exists_baseReading 1 hZ hZ'
  obtain ⟨β', hβ'⟩ := exists_sameClass_comp_eq hY
    (i := ((modelFamilyUnit B).app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma))
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (Extension.isWeakEquivalence_modelUnit _ _ q)) β
  let μ := ((modelFamilyMap (levelsBase Z)).app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma)
  let R : levelsModel Z 1 ⦋1⦌ ⟶ stepCells Z 1 ⦋1⦌ := μ ≫ β'
  have hR : SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ R)
      (((levelsBase Z).app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma) ≫ β) := by
    have e : Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫ μ =
        ((levelsBase Z).app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma) ≫
          ((modelFamilyUnit B).app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma) :=
      (congrArg (· ≫ μ) (modelFamilyUnit_app_app (levels Z) (op ⦋1⦌) 1).symm).trans
        (NatTrans.congr_app (NatTrans.congr_app
          (modelFamilyUnit_naturality (levelsBase Z)) (op ⦋1⦌)) ((1 : ℕ) : SegalGamma))
    exact (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β') e).trans
          (Category.assoc _ _ _)))).trans (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hβ')
  obtain ⟨u, hu⟩ := exists_π₀_mk_unitStep hZ 1 y
  rw [hy] at hu
  have hcr := sameClass_corner_levelsBase hZ hZ' hφ hβ hΦ hC hR hu
  refine ⟨hoPullbackFunctor.fst _ _ ≫ β', ?_, ?_⟩
  · have e₁ : endsBase z₀ ≫ hoPullbackFunctor.fst _ _ =
        endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ μ :=
      (Category.assoc _ _ _).trans ((congrArg (endsEdges z₀ ≫ ·) (familyEdgesMap_fst _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ) (endsEdges_fst z₀))))
    have e₂ : endsBase z₀ ≫ hoPullbackFunctor.fst _ _ ≫ β' =
        endsArrow Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ≫ R :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β') e₁).trans (Category.assoc _ _ _))
    exact (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.assoc _ _ _)).trans
      ((hfst.trans hcr).trans (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) e₂.symm))
  · let η := ((modelFamilyUnit B).app (op ⦋1⦌)).app ((1 : ℕ) : SegalGamma)
    have e₁ : baseClosedUnit Z ≫ hoPullbackFunctor.fst _ _ =
        hoPullbackFunctor.fst _ _ ≫ baseRowsUnit Z 1 ⦋1⦌ := by
      rw [baseClosedUnit, closedPointsMap, hoPullbackFunctor.map_fst]
    have e₂ : baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit B) ≫
        hoPullbackFunctor.fst _ _ ≫ β' =
        hoPullbackFunctor.fst _ _ ≫ baseRowsUnit Z 1 ⦋1⦌ ≫ η ≫ β' := by
      refine (congrArg (baseClosedUnit Z ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ β') (familyEdgesMap_fst _)).trans (Category.assoc _ _ _)))).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η ≫ β') e₁).trans
        (Category.assoc _ _ _))
    exact (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) e₂).trans
      ((Canon.mapSpace.π₀_mk_ofHom_comp_left _ (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hβ')).trans
        (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom (hoPullbackFunctor.fst _ _ ≫ t))) hβ))

end FusionFieldTheory.CosliceTwo
