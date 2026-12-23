/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Assembly
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedSpanTop
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.ClosedPairs
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Family
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Nonzero.Connected
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.PresentationRefinement
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.RefinedClosed
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Spanning
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.SphereNonzero
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.SphereValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.System
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Nondegenerate
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Theory

/-!
# A surgery theory with gluing anomaly exists

The theory of the `G`-centre of a modular crossed category is read against the
Reshetikhin–Turaev theory of the reversed neutral component: fillings whose graphs carry a second,
neutral colouring have vectors in both, related linear maps form an intertwining family, and the
spaces of these maps are the surgery theory with gluing anomaly.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isSurgeryExtendedHQFT`: the theory exists.
-/

open CategoryTheory TensorCat DGGPR DefectTQFT
open DefectTQFT.GModular (neutralBraided isModular_neutral)
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w' v' v

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- **A surgery theory with gluing anomaly exists.** -/
theorem exists_isSurgeryExtendedHQFT {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (D : k) (hD : IsNeutralRank S D) :
    ∃ E : ExtendedHQFT X x k, IsSurgeryExtendedHQFT S D T.fundamentalGroupEquiv E := by
  classical
  have := hS.2.1
  have := hS.1.isIdempotentComplete
  have hX := T.isEilenbergMacLaneOne
  have : PathConnectedSpace X := hX.1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ : RigidCategory (RevNeutral S) := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ : PivotalCategoryB (RevNeutral S) :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ : @PivotalCategoryB (RevNeutral S) _ _ RigidCategory.toRightRigidCategory :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  have hmod := isModular_revNeutral hS
  have hdim := premodularDim_revNeutral hS hD
  have hθ : pivotalTwist (RevNeutral S) pivotalIso pivotalIso_naturality =
      RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality) :=
    pivotalTwist_revBraided (M := (S.grading.component 1).FullSubcategory)
      (isModular_neutral hS).1.2
  have : IsFusion k (RevNeutral S) := hmod.1.1
  have hsph : IsSpherical (S.grading.component 1).FullSubcategory :=
    (S.grading.component 1).isSpherical_fullSubcategory fun _ h => S.grading.rightDual_mem h
  have : @IsSpherical (RevNeutral S) _ _ RigidCategory.toRightRigidCategory _ :=
    ⟨fun f => hsph.leftTrace_eq_rightTrace f⟩
  have hD0 := neutralRank_ne_zero hS hD
  obtain ⟨Z, hfin'⟩ := exists_revNeutralTheory hS hD
  let hfin : ∀ U : DecoratedSurface (RevNeutral S), U.marks = ∅ → Module.Finite k (Z.obj U) :=
    fun U _ => hfin' U
  obtain ⟨H, -, hmodH, -, -, v, hvspan, hvglue, hvunion, hv⟩ := exists_centreTheory hS T hD
  have hsys := isDecoratedSystem_neutralVector_productVector hS Z.isGraphTQFT.1 hfin v hmodH
    hvspan hvglue hvunion hv
  have htop : ∀ M : ExtendedXSurface X x, bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤ :=
    bridgedSpan_eq_top hmod hdim Z hfin
  have hfst := span_fst_relatedPairs_eq_top Z hfin htop
    (fun R h hc ρ₀ => unitIso_bridgedVector_refinement_eq Z hfin hθ.symm hmod hdim R h hc ρ₀)
    hmod hdim hsys
  obtain ⟨Z₀, h₀, hc₀, -, A₀, hne₀⟩ :=
    exists_closed_unitIso_vector_ne_zero (φ := T.fundamentalGroupEquiv) hS hD
  obtain ⟨Φ, -, hK, hΦ, hne⟩ := hsys.exists_keepsFillings
    (fun g => ⟨_, _, hS.1.isRepresentativeSimples g⟩) hfst
    (fun P h hc Q N R hR => unitIso_eq_of_mem_relatedPairs hS hD Z hfin H v
      (fun P h hP => (hv P h hP).2) P h hc Q N R hR fun ρ =>
      exists_presentation_refinement hD0 (fun a => (hR a).mem)
        (fun _ h₁ hc₁ Q₁ Q₂ hQ₁ hQ₂ =>
          value_eq_of_components_zero hS T hD h₁ hc₁ Q₁ Q₂ hQ₁ hQ₂ hR) h Q ρ)
    ⟨Z₀, h₀, hc₀, _, mem_relatedPairs_self _ _ Z₀ A₀, hne₀ H v fun P h hP => (hv P h hP).2⟩
  refine (hK.isIntertwiningFamily_of_closed hX hS hΦ hne fun M n => ?_).exists_isSurgeryExtendedHQFT
    hX hS hD
  · have := nontrivial_space hmod hdim Z hfin M
    exact @capPair_ne_zero _ _ _ _ _ (rtExtended X x Z.isGraphTQFT.1 hfin) M n this

end ShortProofs.SurgeryHQFT

end
