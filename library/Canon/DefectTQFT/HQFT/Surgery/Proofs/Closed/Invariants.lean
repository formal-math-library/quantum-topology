/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Drawn
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Value
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Labels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Invariants
import Canon.Lemmas.DefectTQFT.GModular.Anomaly

/-!
# The surgery theory has the surgery invariants

On a closed connected manifold with a map and a weight `n` every surgery theory with gluing
anomaly has the value `(D / Δ₋) ^ n` times the surgery invariant, whatever labelled braid presents
the manifold; on the 3-sphere of weight zero it has the value `D⁻¹`.

## Main results

* `ShortProofs.SurgeryHQFT.hasSurgeryInvariants_of_isSurgeryExtendedHQFT`: the invariants.
* `ShortProofs.SurgeryHQFT.value_eq_inv_rank_of_sphere`: the sphere.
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

/-- The rank and the negative Gauss sum of a `G`-modular category are not zero. -/
theorem rank_ne_zero_and_neutralGaussSum_ne_zero (hS : S.IsGModular) (hD : IsNeutralRank S D)
    {n : ℕ} {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    D ≠ 0 ∧ neutralGaussSum S I hI.mem false ≠ 0 := by
  obtain ⟨hmul, hne⟩ := GModular.sum_mul_sum_curl hS hI
  refine ⟨fun h0 => hne ?_, fun h0 => hne ?_⟩
  · rw [← (isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD n I hI, h0, zero_pow two_ne_zero]
  · rw [← hmul, show (∑ i, PivotalCategoryB.scalarDim k (I i) *
        PivotalCategoryB.scalarTrace k (S.trivialBraiding (I i) (hI.mem i) (I i)).inv) =
      neutralGaussSum S I hI.mem false from rfl, h0, mul_zero]

variable {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}

/-- **A surgery theory with gluing anomaly has the surgery invariants.** -/
theorem hasSurgeryInvariants_of_isSurgeryExtendedHQFT (hE : IsSurgeryExtendedHQFT S D φ E) :
    E.HasSurgeryInvariants S D φ := by
  have hS := hE.2.1
  have hD := hE.2.2.1
  have := hE.1.1
  refine DefectTQFT.SurgeryHQFT.hasSurgeryInvariants_of_presentations φ hS hD E
    (fun W h₀ h₁ hc => exists_isXBraidSurgery φ W h₀ h₁ hc)
    fun W h₀ h₁ hc N R hR n w t d h => ?_
  obtain ⟨Q, hsig, hval⟩ :=
    exists_surgeryPresentation_ofCobordism (S := S) φ W.toXCobordism h₀ h₁ hc h
  obtain ⟨hD0, hΔ⟩ := rank_ne_zero_and_neutralGaussSum_ne_zero hS hD (hR 1)
  rw [value_eq_presentation hE W h₀ h₁ hc Q N R hR,
    show linkSignature Q = ReshetikhinTuraev.braidClosureValue.signature w from hsig,
    hval D N R fun a => (hR a).mem, xSurgeryValue]
  set σ' := ReshetikhinTuraev.braidClosureValue.signature w
  set m : ℤ := (Fintype.card (ReshetikhinTuraev.Component w) : ℤ)
  rw [show -σ' - m - 1 = -σ' + (-m - 1) by ring, zpow_add₀ hD0, zpow_sub₀ (div_ne_zero hD0 hΔ),
    zpow_neg, div_zpow D _ σ']
  field_simp

/-- **A surgery theory with gluing anomaly sends the 3-sphere of weight zero to `D⁻¹`**, with
every map. -/
theorem value_eq_inv_rank_of_sphere (hE : IsSurgeryExtendedHQFT S D φ E)
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (e : W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hw : W.weight = 0) : E.value W h₀ h₁ = D⁻¹ :=
  DefectTQFT.SurgeryHQFT.value_sphere φ hE.2.1 hE.2.2.1
    (hasSurgeryInvariants_of_isSurgeryExtendedHQFT hE) W h₀ h₁ e hw

end ShortProofs.SurgeryHQFT

end
