/-
Carried values at the points of surfaces and strict values in their class.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.JoinedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictBaseValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceReadings

/-!
# Strict values of surfaces

The carried values at the points of surfaces read the base and are the closed point on the units.
So values joined to those of one label are the base at the point of surfaces over a unit, and
their first values are still a reading of the base.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_strictSurfaceValues`: **the values.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
  (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
    ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)

include hZ hZ' hpw in
/-- **Carried values and strict values joined to them**, with first values read in the base. -/
theorem exists_strictSurfaceValues :
    ∃ (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
      (V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
        (closedSteps (Z := Z) m (unitStep y m)))
      (V₁ : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (closedSteps (Z := Z) 1 (unitStep y 1))),
      (∀ m : ℕ, MovesAtStart (V m)) ∧
      (∀ m : ℕ, (V m).base =
        ((closedStepsPoint m (unitStep y m)).app (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) ∧
      (∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
        SquareValues.IsCarried (V m) (V m')
          (endsLabel f (levelsFamily_map_totalPoint f
            (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
          (closedLabel f y)) ∧
      SquareValues.IsJoined (V 1) V₁ ∧ MovesAtStart V₁ ∧
      (∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ V₁.head.app a =
          CartesianMonoidalCategory.fst _ _ ≫ (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
      V₁.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
        PUnit.unit ∧
      chainsInto ◁ surfacePointOf p ≫ V₁.value = toUnit _ ≫ pointMapOf _ V₁.base ∧
      (∀ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1,
        SameClass
          (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
          (baseClosedHub Z) →
        SameClass ((atChain 0 _ ≫ V₁.value) ≫
            closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl)
          (endsBase z₀ ≫ g)) ∧
      ∃ r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶
          closedSteps (Z := Z) 1 (unitStep y 1),
        SameClass (atChain 0 _ ≫ V₁.value) (endsBase z₀ ≫ r) := by
  obtain ⟨E⟩ := nonempty_unitExtensions hZ hZ'
  obtain ⟨y, V, hm, hhead, hb, -, ⟨Ψ₀, hΨ₀, hcell⟩, hc⟩ := exists_surfaceValues hZ hZ' z₀
  have hΨ := sameClass_levelsSquareAt_cell hZ hZ' E hΨ₀
  obtain ⟨hg, hu⟩ := sameClass_endsBase_of_cells hZ hZ' E (V 1) (hb 1) hΨ (hcell 1)
  obtain ⟨r, hr⟩ := exists_sameClass_endsBase hZ hZ' E (V 1) (hb 1) hΨ (hcell 1)
  obtain ⟨V₁, hb₁, hh₁, hsame, hmove, hpt, hG⟩ := exists_strictValuesAt hpw hZ' (V 1) (hb 1) hu
  exact ⟨y, V, V₁, hm, hb, hc, ⟨hb₁, hh₁, hG⟩, hmove (hm 1),
    fun a ↦ by rw [hh₁]; exact hhead 1 a, hb₁.trans (hb 1), hpt,
    fun g hg' ↦ (Canon.mapSpace.π₀_mk_ofHom_comp_right
      (Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 0 _) hsame.symm) _).trans (hg g hg'),
    r, (Canon.mapSpace.π₀_mk_ofHom_comp_left (atChain 0 _) hsame.symm).trans hr⟩

end FusionFieldTheory.CosliceTwo
