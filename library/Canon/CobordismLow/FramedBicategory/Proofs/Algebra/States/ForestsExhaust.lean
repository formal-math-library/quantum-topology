/-
The forests exhaust the closed cells of the free fully dual pair.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ChainNormal
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.SeparateSaddles
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.CircleCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.StateTwists

/-!
# Forests exhaust the closed cells of the free fully dual pair

The charts of the free pair are taken with the comparison of loops and circles through the pasting
of cusps which also compares the powers with the right adjoint. The closed 1-morphisms are chains,
the birth, the death, the separate saddles and the two closed cells of a strand are composites of
circle operations in these charts. So once the pastings are, every cell from circles to the unit is
the value of a forest.

## Main results

* `CobordismLow.FreeFramed.strandAdjunction_universalData`: the adjunction of the twists in the
  free pair is the adjunction of the Serre words.
* `CobordismLow.FreeFramed.exists_forest_free`: forests exhaust the cells from circles to the unit.
-/

noncomputable section

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalPresentation.Free

universe w v u in
/-- Adjunctions with equal units and counits are equal. -/
theorem adjunction_ext {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    {x y : f ⊣ g} (hu : x.unit = y.unit) (hc : x.counit = y.counit) : x = y := by
  cases x; cases y; cases hu; cases hc; rfl

/-- The adjunction of the twists in the free pair is the adjunction of the Serre words. -/
theorem strandAdjunction_universalData :
    universalData.strandAdjunction = strandAdjunction := by
  have hL : universalData.adjLeft = leftAdjunction :=
    adjunction_ext (eq_of_heq (universalModel_hom₂ Cell.leftUnit))
      (eq_of_heq (universalModel_hom₂ Cell.leftCounit))
  have hR : universalData.adjRight = rightAdjunction :=
    adjunction_ext (eq_of_heq (universalModel_hom₂ Cell.rightUnit))
      (eq_of_heq (universalModel_hom₂ Cell.rightCounit))
  rw [FullyDualData.strandAdjunction, FullyDualData.besideAdjunction, hL, hR]
  rfl

/-- The loop of a power of the twists as a circle, through the pasting which compares the powers
with the right adjoint. -/
abbrev freeComparison (q : ℤ) :
    loopHom (twistPowers.pow q) ≅
      universalData.circlePowers.circle universalData.adjLeft (q + 1) :=
  circleComparison universalData.stateTwistLeft q

/-- A 1-morphism from the pair to the unit is a twisted evaluation before circles. -/
theorem evChainNormal : EvChainNormal := fun Y ↦ by
  obtain ⟨w, ws, π, hπ⟩ := exists_iso_ev_chain Y
  exact ⟨w, ws, π ≪≫ α_ _ _ _, hπ.trans (by constructor <;> repeat' constructor)⟩

variable
  (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
  (turn : ∀ a b : ℤ,
    universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show a + 1 + (1 - a) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (b + 1) (a + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - a) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show a + 1 + (1 - a) = 2 by ring) =
      universalData.circlePowers.pair universalData.adjLeft universalData.adjRight
          universalData.circlePowersRight (show b + 1 + (1 - b) = 2 by ring) ≫
        universalData.circlePowers.rotate universalData.adjLeft (-a + 1) (b + 1) ▷
          universalData.circlePowers.circle universalData.adjLeft (1 - b) ≫
        universalData.circlePowers.mul universalData.adjLeft
          (show b + 1 + (1 - b) = 2 by ring))

/-- If pastings are composites of circle operations, forests exhaust the cells from circles to the
unit. -/
theorem exists_forest_free
    (hC : PastingsGenerated (freeFrobenius full turn) twistPowers twistChartRight twistChartLeft
      freeComparison)
    (qs : List ℤ) (f : (freeFrobenius full turn).legsObj qs ⟶
      MonoidalCategoryStruct.tensorUnit ((unit : presentation.Free) ⟶ unit)) :
    ∃ T : FramedFrobenius.Forest qs, T.value (freeFrobenius full turn) = f := by
  refine exists_forest_of_charts hC exists_iso_chainHom (fun g₁ g₂ η h ↦ ?_) qs f
  cases h with
  | birth => exact isGeneratedCell_birth isPastingIso_stateTwistLeft full turn hC
  | death =>
    exact isGeneratedCell_death full turn isPastingIso_stateTwistRight circlePowersRight_eq hC
  | split X Y => exact isGeneratedCell_split full turn hC X Y
  | merge X Y => exact isGeneratedCell_merge isPastingIso_stateTwistLeft full turn hC X Y
  | strandUnit q =>
    refine isGeneratedCell_strandUnit hC exists_iso_chainHom evChainNormal ?_ q
    rw [← strandAdjunction_universalData]
    exact congrArg Iso.inv universalData.cancel_strandPowers_false
  | strandCounit q =>
    refine isGeneratedCell_strandCounit hC exists_iso_chainHom evChainNormal ?_ q
    rw [← strandAdjunction_universalData]
    exact congrArg Iso.hom universalData.cancel_strandPowers_true

end CobordismLow.FreeFramed
