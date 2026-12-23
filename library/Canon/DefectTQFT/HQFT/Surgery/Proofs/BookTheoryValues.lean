/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookPictureExists
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookTheory
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Balls

/-!
# The surgery theory from the values of the diagrams of open books

The balls of the moves are known, so the surgery theory exists as soon as the diagrams on the
screens of open books have the values of the pictures of their books.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_surgeryHQFT_of_bookValues`: the theory.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT DGGPR
open DefectTQFT DefectTQFT.GModular DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears WindowPlan IsBookPlan HasPlannedLines)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **The surgery theory from the values of the diagrams of open books.** -/
theorem exists_surgeryHQFT_of_bookValues {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X]
    {x : X} (φ : FundamentalGroup.Concat X x ≃* G) (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (D : k) (hD : IsNeutralRank S D)
    (hvalues : ∀ (c : ∀ g, (S.grading.component g).FullSubcategory),
      (∀ g, colourDim (k := k) c g ≠ 0) →
      ∀ (W : WeightedXCobordism X x) (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
        (d : ReshetikhinTuraev.Component w → G)
        (P : Presentation φ w t d (cobordismBordism W.toXCobordism).orientation
          W.toXCobordism.charMap)
        (hB : (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier = ∅)
        (ρ : PathDegree (cobordismBordism W.toXCobordism).carrier G)
        (hρ : P.IsRowLabelled ρ t d) (s : BookShears w)
        (plan : Fin (bookFlips w).length → WindowPlan),
        (∀ j, IsBookPlan w j (plan j) ∧ HasPlannedLines (s.forms j) (s.line j) (plan j)) →
        HasBookValues S hS c P hB hρ s plan) :
    ∃ E : ExtendedHQFT X x k, E.HasSurgeryInvariants S D φ ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M),
        Nonempty (W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        W.weight = 0 → (∀ p, W.toXCobordism.charMap p = x) →
        E.value W h₀ h₁ = D⁻¹) ∧
      ((∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
          neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) →
        ∃ H : HQFT.{0} X x 2 k, (ExtendedHQFT.ofHQFT H).IsIsomorphic E) := by
  refine exists_surgeryHQFT_of_pictures φ S hS D hD
    (fun c _ P hP σ g hg => MoveBall.hasMoveBall S c hS P hP σ g hg) ?_
  intro _ c hdim W n w t d P ht hB ρ hρ
  obtain ⟨s, plan, hplan, hchoice⟩ := Cell.exists_bookChoices w
  exact exists_bookPicture_of_values S hS D hD c hdim P ht hB hρ hplan hchoice
    (hvalues c hdim W n w t d P hB ρ hρ s plan hplan)

end FieldTheoryResults.SurgeryHQFT

end
