/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Invariants
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Descent.Theory

/-!
# Consequences of being the surgery theory

Whatever theory with gluing anomaly is the surgery theory of a `G`-modular category and a rank has
the surgery invariants as closed values, the value `D⁻¹` on the 3-sphere, and is the theory of an
HQFT when both neutral Gauss sums are the rank.

## Main results

* `ShortProofs.SurgeryHQFT.exists_surgeryHQFT_of_theory`: all clauses from the theory.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : BraidedGCrossed k G C} {D : k}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **All clauses from the theory**: closed values, the sphere, and dropping the extension data
when there is no anomaly. -/
theorem exists_surgeryHQFT_of_theory
    (h : ∃ E : ExtendedHQFT X x k, IsSurgeryExtendedHQFT S D φ E) :
    ∃ E : ExtendedHQFT X x k, IsSurgeryExtendedHQFT S D φ E ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
        IsWeightedSurgeryInvariant S D φ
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
        ∃ H : HQFT.{0} X x 2 k, IsSurgeryExtendedHQFT S D φ (ExtendedHQFT.ofHQFT H) ∧
          (ExtendedHQFT.ofHQFT H).IsIsomorphic E) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, hE, hasSurgeryInvariants_of_isSurgeryExtendedHQFT hE,
    fun W h₀ h₁ ⟨e⟩ hw _ => value_eq_inv_rank_of_sphere hE W h₀ h₁ e hw,
    fun hgauss => exists_hqft_of_gaussSum_eq hE hgauss⟩

end ShortProofs.SurgeryHQFT

end
