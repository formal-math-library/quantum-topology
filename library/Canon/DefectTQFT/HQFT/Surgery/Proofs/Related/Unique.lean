/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Criterion
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.DefectTQFT.HQFT.Extended.VectorSystem
import Canon.Lemmas.DefectTQFT.HQFT.NeutralRank
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The surgery theory with gluing anomaly is unique

Two theories that are the surgery HQFT with gluing anomaly of the same category and rank have
isomorphic spaces, compatibly with all the structure: their vectors of extended fillings
correspond, since they have the same values on closed fillings and the elbows pair the spaces of a
surface and of its reverse without degeneracy.

## Main results

* `ShortProofs.SurgeryHQFT.neutralRank_ne_zero`: a neutral rank is not zero.
* `ShortProofs.SurgeryHQFT.unitIso_vector_eq`: the closed values of two surgery theories agree.
* `ShortProofs.SurgeryHQFT.isIsomorphic_of_isSurgeryExtendedHQFT`: uniqueness.
-/

open Set Topology AlgebraicTopology CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open FieldTheoryResults.HQFTUnique FieldTheoryResults.SurgeryHQFT DefectTQFT.GModular
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {D : k}

variable [IsAlgClosed k]

/-- The rank of the neutral component of a `G`-modular category is not zero. -/
theorem neutralRank_ne_zero (hS : S.IsGModular) (hD : IsNeutralRank S D) : D ≠ 0 := by
  have := S.grading.monoidalPreadditive
  have : MonoidalLinear k C := hS.1.linear
  obtain ⟨n, I, hI⟩ := hS.1.exists_simples 1
  intro h0
  refine (gaussSum_mul_gaussSum hS hI).2 ?_
  rw [← (isNeutralRank_iff_sum_sq hS.2.1 S D).1 hD n I hI, h0, zero_pow two_ne_zero]

variable (S φ) in
/-- The sphere of weight zero with the empty graph. -/
def sphereFilling : ExtendedFilling S φ where
  toFilling := emptyFilling S φ
  lagrangian := ⊥
  isLagrangian :=
    have : IsEmpty (toClosedSurface (emptyFilling S φ).surface).carrier :=
      inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  weight := 0

/-- The surgery formula does not vanish on the sphere. -/
theorem presentedValue_sphereFilling_ne_zero (hS : S.IsGModular) (hD : IsNeutralRank S D)
    (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i)) :
    (sphereFilling S φ).presentedValue (emptyPresentation S φ) D N R hR ≠ 0 := by
  have := S.grading.monoidalPreadditive
  have : MonoidalLinear k C := hS.1.linear
  have hσ : linkSignature (emptyPresentation S φ) = 0 := by
    have : IsEmpty (Fin (emptyPresentation S φ).components) := inferInstanceAs (IsEmpty (Fin 0))
    exact Matrix.signature_of_isEmpty _
  have hv : (emptyPresentation S φ).value D N R hR = D⁻¹ := by
    unfold SurgeryPresentation.value couponBraidTrace
    simp only [emptyPresentation]
    rw [show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num, zpow_neg_one]
    conv_rhs => rw [← mul_one D⁻¹]
    refine congrArg (D⁻¹ * ·) ((@Fintype.sum_subsingleton _ _ _ _
      ⟨fun _ _ => funext fun c => c.elim0⟩ _ (fun c => c.elim0)).trans ?_)
    refine (congrArg₂ (· * ·) Finset.prod_empty rfl).trans ((one_mul _).trans ?_)
    show PivotalCategoryB.scalarTrace k (𝟙 (𝟙_ C) ≫ eqToHom rfl ≫ 𝟙 (𝟙_ C)) = 1
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
    exact PivotalCategoryB.scalarDim_unit k hS.1.unit_end
  show (D / neutralGaussSum S (R 1) (hR 1) false) ^ (0 - linkSignature (emptyPresentation S φ)) *
    (emptyPresentation S φ).value D N R hR ≠ 0
  rw [hσ, hv, sub_zero, zpow_zero, one_mul]
  exact inv_ne_zero (neutralRank_ne_zero hS hD)

variable {E E' : ExtendedHQFT X x k}

/-- **Two surgery theories give the same scalar to every closed extended filling**, the scalars
being those of the vectors that the two definitions provide. -/
theorem unitIso_vector_eq (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (hD : IsNeutralRank S D)
    (v : ∀ P : ExtendedFilling S φ, E.space P.surface)
    (v' : ∀ P : ExtendedFilling S φ, E'.space P.surface)
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → Q.weight = P.weight + P'.weight →
      E.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (hunion' : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → Q.weight = P.weight + P'.weight →
      E'.tensorIso D₁ (v' Q) = v' P ⊗ₜ v' P')
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        E.unitIso P.surface h (v P) = P.presentedValue Q D N R fun a => (hR a).mem)
    (hclosed' : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
        E'.unitIso P.surface h (v' P) = P.presentedValue Q D N R fun a => (hR a).mem)
    (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M) :
    E.unitIso P.surface h (v P) = E'.unitIso P.surface h (v' P) := by
  have := hX.1
  obtain ⟨N, R, hR⟩ := hS.1.exists_representativeSet
  have hR' := fun a => hR.isRepresentativeSimples a
  have hconn : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      E.unitIso P.surface h (v P) = E'.unitIso P.surface h (v' P) := fun P h hc => by
    obtain ⟨Q⟩ := nonempty_surgeryPresentation P.toFilling h hc
    rw [hclosed P h hc Q N R hR', hclosed' P h hc Q N R hR']
  -- the value of a disjoint union
  have hmul : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j)
      (h : IsEmpty P.surface.toXManifold.M) (h' : IsEmpty P'.surface.toXManifold.M)
      (hQ : IsEmpty Q.surface.toXManifold.M),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → Q.weight = P.weight + P'.weight →
      E.unitIso Q.surface hQ (v Q) =
          E.unitIso P.surface h (v P) * E.unitIso P'.surface h' (v P') ∧
        E'.unitIso Q.surface hQ (v' Q) =
          E'.unitIso P.surface h (v' P) * E'.unitIso P'.surface h' (v' P') := by
    intro P P' Q D₀ D₁ F F' h h' hQ hi hj hc hw
    refine ⟨?_, ?_⟩
    · rw [← unitIso_tensorIso_symm E D₁ h h' hQ, ← hunion P P' Q D₀ D₁ F F' hi hj hc hw,
        LinearEquiv.symm_apply_apply]
    · rw [← unitIso_tensorIso_symm E' D₁ h h' hQ, ← hunion' P P' Q D₀ D₁ F F' hi hj hc hw,
        LinearEquiv.symm_apply_apply]
  suffices hval : ∀ c (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      Nat.card (ConnectedComponents P.toFilling.bare.W) = c →
      E.unitIso P.surface h (v P) = E'.unitIso P.surface h (v' P) from hval _ P h rfl
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro P h hc
  rcases isEmpty_or_nonempty P.toFilling.bare.W with hW | hW
  · -- without points: beside a sphere it becomes connected, and the sphere has a non-zero value
    let P₀ := sphereFilling S φ
    have h₀ : IsEmpty P₀.surface.toXManifold.M :=
      inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
    have hc₀ : ConnectedSpace P₀.toFilling.bare.W :=
      connectedSpace_sphereCobordism (PUnit.unit : PUnit.{1})
    obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl, hw⟩ := exists_extendedFilling_sum P P₀
    have hQ : IsEmpty Q.surface.toXManifold.M := ⟨fun m => by
      have hm : m ∈ range D₁.toDisjointUnion.i ∪ range D₁.toDisjointUnion.j :=
        D₁.toDisjointUnion.isCompl_range.sup_eq_top.ge trivial
      rcases hm with ⟨a, -⟩ | ⟨a, -⟩
      · exact h.elim a
      · exact h₀.elim a⟩
    have hcQ : ConnectedSpace Q.toFilling.bare.W := by
      refine connectedSpace_iff_univ.2 ?_
      have hu : range D₀.j = univ := eq_univ_of_forall fun w => by
        have hm : w ∈ range D₀.i ∪ range D₀.j := D₀.isCompl_range.sup_eq_top.ge trivial
        rcases hm with ⟨a, -⟩ | hm
        · exact hW.elim a
        · exact hm
      rw [← hu]
      exact isConnected_range D₀.isLocalDiffeomorph_j.contMDiff.continuous
    obtain ⟨e₁, e₂⟩ := hmul P P₀ Q D₀ D₁ F F' h h₀ hQ hi hj hcompl hw
    have e₀ := hclosed P₀ h₀ hc₀ (emptyPresentation S φ) N R hR'
    have hne : E.unitIso P₀.surface h₀ (v P₀) ≠ 0 := by
      rw [e₀]
      exact presentedValue_sphereFilling_ne_zero hS hD N R _
    refine mul_right_cancel₀ hne ?_
    rw [← e₁, hconn Q hQ hcQ, e₂, hconn P₀ h₀ hc₀]
  by_cases hc' : ConnectedSpace P.toFilling.bare.W
  · exact hconn P h hc'
  obtain ⟨p⟩ := hW
  have := finite_connectedComponents P.toFilling.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.toFilling.bare.W
  have hne : connectedComponent p ≠ univ := fun he =>
    hc' { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hne
  let V : TopologicalSpace.Opens P.toFilling.bare.W :=
    ⟨connectedComponent p, isOpen_connectedComponent⟩
  obtain ⟨P₁, P₂, D₀, D₁, F, F', h₁, h₂, hi, hj, hcompl, hrange, -, hw⟩ :=
    exists_extendedFilling_split P h V isClosed_connectedComponent P.weight
  have hopen : IsOpenEmbedding D₀.i := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_i.isLocalHomeomorph D₀.injective_i
  have hopen' : IsOpenEmbedding D₀.j := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_j.isLocalHomeomorph D₀.injective_j
  have hp : p ∉ range D₀.j := fun h' => disjoint_left.1 D₀.isCompl_range.disjoint
    ((Set.ext_iff.1 hrange p).2 mem_connectedComponent) h'
  obtain ⟨e₁, e₂⟩ := hmul P₁ P₂ P D₀ D₁ F F' h₁ h₂ h hi hj hcompl hw
  rw [e₁, e₂,
    ih _ (hc ▸ card_connectedComponents_piece_lt hopen (isCompact_range hopen.continuous).isClosed
      (fun h' => hq ((Set.ext_iff.1 hrange q).1 h'))) P₁ h₁ rfl,
    ih _ (hc ▸ card_connectedComponents_piece_lt hopen'
      (isCompact_range hopen'.continuous).isClosed hp) P₂ h₂ rfl]

/-- **The surgery HQFT with gluing anomaly is determined up to isomorphism by its definition.** -/
theorem isIsomorphic_of_isSurgeryExtendedHQFT (hE : IsSurgeryExtendedHQFT S D φ E)
    (hE' : IsSurgeryExtendedHQFT S D φ E') : E.IsIsomorphic E' := by
  obtain ⟨hX, hS, hD, v, hspan, hpush, hunion, hclosed⟩ := hE
  obtain ⟨-, -, -, v', hspan', hpush', hunion', hclosed'⟩ := hE'
  have h : IsVectorSystem ExtendedFilling.surface v v' :=
    { glue := fun P W f => by
        obtain ⟨Q, g, e, F, he, hb, hmap, hgl⟩ := exists_extendedFilling_glued P W f
        exact ⟨Q, e, hpush P W Q f g e F he hb hmap hgl, hpush' P W Q f g e F he hb hmap hgl⟩
      union := fun P P' => by
        obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl, hw⟩ := exists_extendedFilling_sum P P'
        exact ⟨Q, D₁, hunion P P' Q D₀ D₁ F F' hi hj hcompl hw,
          hunion' P P' Q D₀ D₁ F F' hi hj hcompl hw⟩
      closed := unitIso_vector_eq hX hS hD v v' hunion hunion' hclosed hclosed' }
  exact h.isIsomorphic hspan hspan'

end ShortProofs.SurgeryHQFT

end
