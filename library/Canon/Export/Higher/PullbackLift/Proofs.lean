import Canon.Export.Higher.PullbackLift.Statements
import Canon.Bridge.Proofs.Export.Higher.RightProper

/-!
# Proof that strict pullbacks along Kan fibrations are homotopy pullbacks
-/

universe u

open CategoryTheory HomotopicalAlgebra Simplicial HigherCat
open scoped SSet.modelCategoryQuillen

namespace Export

section

-- the statement reaches the quiver of simplicial sets through the category structure alone
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- The comparison map of a pullback along a Kan fibration is a weak homotopy equivalence, and
the square is a homotopy pullback square, over any base.

Route: the comparison map is a weak homotopy equivalence by
`HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst`, the covering homotopy argument
of `Canon.isWeakEquivalence_pullback_lift` without a hypothesis on the base. Right properness is
`Export.RightProper.isHomotopyPullback_of_isPullback`: a fibrewise deformation onto a minimal
fibration (`SSet.exists_minimal_retract`), whose realisation is a Serre fibration
(`SSet.isSerreFibration_toTop_map`), and the Kan replacement by the singular complex of the
realisation, which preserves pullbacks. Departure: the base is arbitrary. -/
theorem isWeakEquivalence_pullbackLift_proved {W E Y B : SSet.{u}} {a : W ⟶ E} {c : W ⟶ Y}
    {p : E ⟶ B} {g : Y ⟶ B} (hf : SSet.modelCategoryQuillen.J.rlp p) (sq : IsPullback a c p g) :
    (∃! φ : W ⟶ HigherCat.hoPullback p g, IsComparisonMap a c p g φ) ∧
      (∀ φ : W ⟶ HigherCat.hoPullback p g, IsComparisonMap a c p g φ →
        HigherCat.IsWeakEquivalence φ) ∧
      HigherCat.IsHomotopyPullback a c p g := by
  have : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2 hf
  have hl : IsComparisonMap a c p g (hoPullback.lift sq.w) :=
    ⟨hoPullback.lift_fst sq.w, hoPullback.lift_snd sq.w, hoPullback.lift_path sq.w⟩
  have huniq : ∀ φ : W ⟶ hoPullback p g, IsComparisonMap a c p g φ → φ = hoPullback.lift sq.w :=
    fun φ h => hoPullback.hom_ext (h.1.trans hl.1.symm) (h.2.1.trans hl.2.1.symm)
      (h.2.2.trans hl.2.2.symm)
  refine ⟨⟨_, hl, huniq⟩, fun φ h => ?_, RightProper.isHomotopyPullback_of_isPullback sq⟩
  rw [huniq φ h]
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst sq

end

end Export
