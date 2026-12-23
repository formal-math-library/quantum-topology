/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Assembly
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Existence
import Canon.DefectTQFT.HQFT.Surgery.Statements
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SurgeryTheory

/-!
# The proof that the surgery HQFT exists

A surgery theory with gluing anomaly exists, and every such theory has the closed values, the
value on the sphere and, without anomaly, the descent to an HQFT.

## Main results

* `DefectTQFT.exists_surgeryHQFT_proved`: the theory.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open FurtherTheory.GraphHQFT (isSurgeryExtendedHQFT_of_byInputs)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT

/-- **The surgery HQFT of a modular crossed category**, proved.

Route: every closed connected manifold with a map has surgery presentations
(`ShortProofs.SurgeryHQFT.nonempty_surgeryPresentation`); the modular neutral component has a
Reshetikhin–Turaev theory (`ShortProofs.SurgeryHQFT.exists_revNeutralTheory`); its two Gauss sums
multiply to the dimension (`DefectTQFT.GModular.sum_mul_sum_curl`); weights follow gluings by the
exchange identity of Maslov indices (`ShortProofs.SurgeryHQFT.weight_regroup`).
Departure: no calculus of Kirby moves on coloured crossed graphs.  The `G`-centre has an
anomaly-free surgery theory (`ShortProofs.SurgeryHQFT.exists_centreTheory`); the surgery theory of
the category is the family of linear maps from the theory of its reversed neutral component to
that of the centre which the fillings span
(`ShortProofs.SurgeryHQFT.exists_isSurgeryExtendedHQFT`).  The fillings name the arcs of a coloured
graph by the inputs of its coupons
(`FurtherTheory.GraphHQFT.isSurgeryExtendedHQFT_of_byInputs`). -/
theorem exists_surgeryHQFT_proved {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (D : k) (hD : IsNeutralRank S D) :
    ∃ E : ExtendedHQFT X x k, IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv E ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
        IsWeightedSurgeryInvariant S D T.fundamentalGroupEquiv
          W.toXCobordism.orientation.toOrientation W.toXCobordism.charMap W.weight
          (E.value W h₀ h₁)) ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M),
        Nonempty (W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        W.weight = 0 → (∀ p, W.toXCobordism.charMap p = x) →
        E.value W h₀ h₁ = D⁻¹) ∧
      ((∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
          neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) →
        ∃ H : HQFT.{0} X x 2 k,
          IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv (ExtendedHQFT.ofHQFT H) ∧
            (ExtendedHQFT.ofHQFT H).IsIsomorphic E) := by
  obtain ⟨E, hE, hvalue, hsphere, hdescent⟩ := ShortProofs.SurgeryHQFT.exists_surgeryHQFT_of_theory
    (ShortProofs.SurgeryHQFT.exists_isSurgeryExtendedHQFT x T S hS D hD)
  exact ⟨E, isSurgeryExtendedHQFT_of_byInputs hE, hvalue, hsphere, fun h =>
    (hdescent h).imp fun _ hH => hH.imp_left isSurgeryExtendedHQFT_of_byInputs⟩

end DefectTQFT

end
