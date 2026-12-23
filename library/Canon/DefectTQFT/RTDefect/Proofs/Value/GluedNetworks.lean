/-
Straight networks of two models glue to nearly prescribed networks of the glued model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.ModelUnionExists
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamFillExists
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionEnds
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionFigure
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionNearly
import Canon.DefectTQFT.RTDefect.Proofs.Value.ComposedPictures

/-!
# Straight networks glue

The pieces of the sheets of a glued model, filled with bubbles below a small depth, give on every
sheet a network which nearly follows the prescription, and their figures are the two straight
figures with the flip between them.

## Main results

* `FieldTheoryResults.RTDefect.gluesStraightNetworks`: straight networks glue.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {S S' S'' : BordismB.ExtendedSurface} {P : CircleModel θ S} {Q : CircleModel θ S'}
  {R : CircleModel θ S''} {V : BordismB S.surface S'.surface}
  {V' : BordismB S'.surface S''.surface} {X : BordismB S.surface S''.surface}
  {j₁ : V.carrier → X.carrier} {j₂ : V'.carrier → X.carrier}
  {M : WallModel k P Q V} {M' : WallModel k Q R V'} {N : WallModel k P R X}
  {σ₁ : Fin M.count → Fin N.count}
  {φ₁ : ∀ i, (M.sheet i).carrier → (N.sheet (σ₁ i)).carrier}
  {σ₂ : Fin M'.count → Fin N.count}
  {φ₂ : ∀ i, (M'.sheet i).carrier → (N.sheet (σ₂ i)).carrier}

/-- **Straight networks glue** to nearly prescribed networks of the glued model. -/
theorem gluesStraightNetworks (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (hglued : IsGluedModel M M' N (fun p => ⟨σ₁ p.1, φ₁ p.1 p.2⟩)
      (fun p => ⟨σ₂ p.1, φ₂ p.1 p.2⟩) j₁ j₂)
    (halg : (∀ a, N.algebra (σ₁ a) = M.algebra a) ∧ ∀ a, N.algebra (σ₂ a) = M'.algebra a)
    (hdiff : (∀ a x, (∀ l z, sigmaRim M (.inr l) (Manifold.halfLineMk 0, z) ≠ ⟨a, x⟩) →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₁ a) x) ∧
      ∀ a x, (∀ l z, sigmaRim M' (.inl l) (Manifold.halfLineMk 0, z) ≠ ⟨a, x⟩) →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₂ a) x) :
    GluesStraightNetworks j₁ j₂ M M' N := by
  intro G G' D₁ N₁ D₂ N₂ c₁ c₂ hF₁ hF₂ hP₁ hP₂ hs₁ hs₂
  obtain ⟨U, B, circle, side, hU⟩ :=
    exists_isModelUnion hgl hglued halg hdiff G G' hF₁ hF₂ hP₁ hP₂ hs₁ hs₂
  choose η₀ hroom using fun a => (B a).exists_isRoom
  obtain ⟨c, hc, hends⟩ := exists_isStraightAtEnds_flipPieces hgl hglued hs₁ hs₂
  obtain ⟨δ, hδ, hδc, hδa⟩ : ∃ δ > (0 : ℝ), δ ≤ c₂ ∧ ∀ a, δ ≤ η₀ a := by
    rcases isEmpty_or_nonempty (Fin N.count) with h | h
    · exact ⟨c₂, hs₂.pos, le_rfl, fun a => isEmptyElim a⟩
    · obtain ⟨a, ha⟩ := Finite.exists_min η₀
      exact ⟨min c₂ (η₀ a), lt_min hs₂.pos (hroom a).pos, min_le_left _ _,
        fun b => (min_le_right _ _).trans (ha b)⟩
  refine ⟨δ, hδ, fun η φ hη hηδ hφ hφ0 hφ1 hφd => ?_⟩
  have hprof : ∀ a, IsBandProfile (η₀ a) η φ := fun a =>
    ⟨hη, hηδ.trans_le (hδa a), hφ, hφ0, hφ1, hφd⟩
  set F : ∀ a, SeamFill (U a) := fun a => SeamBands.fill (hroom a) (hprof a)
  have hF : ∀ a, IsBubbleFill (F a) (B a) φ η := fun a =>
    SeamBands.isBubbleFill_fill (hroom a) (hprof a)
  have D : ∀ a, Double (N.sheet a) := fun a => (Double.nonempty (N.sheet a)).some
  obtain ⟨hfst, hsnd, hmarks⟩ := placedFigure_fill hgl hU hs₂ hη (hηδ.trans_le hδc)
    (fun a => hηδ.trans_le ((hδa a).trans (hroom a).le)) hφ hφd hφ0 hφ1 F hF D
  exact ⟨D, fun a => (F a).network, c, fun a => (F a).isNearlyFRS_network,
    hends η φ _ hfst hsnd, hfst, hsnd, hmarks⟩

end FieldTheoryResults.RTDefect

end
