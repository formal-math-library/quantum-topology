/-
Comparisons coloured by the colours on the left of the two diagrams of a step.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourLifts
import Canon.Bridge.Proofs.Export.LinkHom.BigonMoveRing
import Canon.Bridge.Proofs.Export.LinkHom.ColourShift
import Canon.Bridge.Proofs.Export.LinkHom.ComparisonUnits
import Canon.Bridge.Proofs.Export.LinkHom.DrawnComparisons
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree
import Canon.Export.LinkHom.PointColouring

/-!
# Comparisons at colours on the left

Over a ring with a square root of `-1` every record of a link diagram has a comparison coloured
by the colours on its left, and these colours agree outside the disk of an interaction.

## Main results

* `Export.exists_comparison_isColouredBy`;
* `Export.exists_comparisons_coloursAgreeOutside`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory BarNatan
open BarNatan.OrientedPlanarArcCode
open Canon.ClarkMorrisonWalker (plainFunctor)

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Every record has a comparison coloured by the colours on its left. -/
theorem exists_comparison_isColouredBy (hω : (ω : R) ^ 2 = -1) (X : OrientedTangleDiagram []) :
    ∃ κ : FormalComparison R ω X, κ.IsColouredBy fun q =>
      X.leftColour ((X.toCode.1.codeDartPoint X.toCode.2).symm q) := by
  obtain ⟨g, hg⟩ := exists_ringHom_gaussianI ω hω
  have hl := X.isLeftColouring_leftColour.isCanonicalColour
  obtain ⟨κ, hκ⟩ :=
    Canon.ClarkMorrisonWalker.exists_isComparisonAt (isPlanar_linkTangle X) hl
  obtain ⟨κ', hκ', -⟩ := exists_formalComparison_baseChange X hω hg hl κ hκ.isColouredAt
  obtain ⟨κ₁, -, hcol⟩ :=
    exists_comparison_of_codeComparison κ' hl.toIsColoured fun s => hκ' _
  exact ⟨κ₁, hcol⟩

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}

/-- The two diagrams of an interaction have colours that agree outside its disk, each colouring a
comparison. -/
theorem exists_comparisons_coloursAgreeOutside (hω : (ω : R) ^ 2 = -1)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L') (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J') :
    ∃ (k : ClarkMorrisonWalker.CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool)
      (k' : ClarkMorrisonWalker.CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode → Bool),
      ColoursAgreeOutside (MovieStep.act D σ T J ν hJ J' ν' hJ') k k' ∧
      (∃ κ : FormalComparison R ω (D.composite (withActive L T) J ν hJ), κ.IsColouredBy k) ∧
      ∃ κ' : FormalComparison R ω (D.composite (withActive L' T) J' ν' hJ'),
        κ'.IsColouredBy k' := by
  refine ⟨_, _, fun p q h => ?_, exists_comparison_isColouredBy hω _,
    exists_comparison_isColouredBy hω _⟩
  obtain ⟨u, v, rfl, rfl⟩ : ∃ u v, p = Sum.inl u ∧ q = Sum.inr v := by
    rcases h with ⟨u, v, z, hu, hv, -, -⟩ | ⟨x, hx, hy⟩ | ⟨_, _, hf, -, -⟩
    exacts [⟨_, _, hu, hv⟩, ⟨_, _, hx, hy⟩, hf.elim]
  obtain ⟨u, rfl⟩ := (ClarkMorrisonWalker.codePoint _).surjective u
  obtain ⟨v, rfl⟩ := (ClarkMorrisonWalker.codePoint _).surjective v
  refine Eq.trans ?_ ((leftColour_eq_of_actJoin D T J ν hJ J' ν' hJ' h).symm.trans ?_)
  · exact congrArg (D.composite (withActive L T) J ν hJ).leftColour
      ((ClarkMorrisonWalker.codePoint _).symm_apply_apply u)
  · exact (congrArg (D.composite (withActive L' T) J' ν' hJ').leftColour
      ((ClarkMorrisonWalker.codePoint _).symm_apply_apply v)).symm

end Export
