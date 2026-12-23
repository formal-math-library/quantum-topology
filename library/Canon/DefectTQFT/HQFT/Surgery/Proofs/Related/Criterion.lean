/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# One value on closed fillings from the connected ones

If vectors related to closed extended fillings split along closed pieces, then they have one value
as soon as those of connected fillings and of fillings without points do.

## Main results

* `ShortProofs.SurgeryHQFT.unitIso_eq_of_related`: one value on closed fillings, from connected
  ones.
-/

open Set Topology AlgebraicTopology CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open FieldTheoryResults.HQFTUnique FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}
  {R : ∀ P : ExtendedFilling S φ, E.space P.surface → Prop}

/-- The related vectors of a closed extended filling have one value, if those of closed connected
ones and of those without points do and related vectors split along closed pieces. -/
theorem unitIso_eq_of_related
    (hsplit : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      IsEmpty P.surface.toXManifold.M → IsEmpty P'.surface.toXManifold.M →
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → Q.weight = P.weight + P'.weight →
      ∀ y, R Q y → ∃ z z', R P z ∧ R P' z' ∧ E.tensorIso D₁ y = z ⊗ₜ z')
    (hempty : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      IsEmpty P.toFilling.bare.W →
      ∀ y y', R P y → R P y' → E.unitIso P.surface h y = E.unitIso P.surface h y')
    (hconnected : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ y y', R P y → R P y' → E.unitIso P.surface h y = E.unitIso P.surface h y')
    (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M) (y y' : E.space P.surface)
    (hy : R P y) (hy' : R P y') : E.unitIso P.surface h y = E.unitIso P.surface h y' := by
  suffices hval : ∀ c (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      Nat.card (ConnectedComponents P.toFilling.bare.W) = c → ∀ y y', R P y → R P y' →
      E.unitIso P.surface h y = E.unitIso P.surface h y' from hval _ P h rfl y y' hy hy'
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro P h hc y y' hy hy'
  rcases isEmpty_or_nonempty P.toFilling.bare.W with hW | hW
  · exact hempty P h hW y y' hy hy'
  by_cases hconn : ConnectedSpace P.toFilling.bare.W
  · exact hconnected P h hconn y y' hy hy'
  obtain ⟨p⟩ := hW
  have := finite_connectedComponents P.toFilling.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.toFilling.bare.W
  have hne : connectedComponent p ≠ univ := fun he =>
    hconn { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hne
  let V : TopologicalSpace.Opens P.toFilling.bare.W :=
    ⟨connectedComponent p, isOpen_connectedComponent⟩
  obtain ⟨Q₁, Q₂, D₀, D₁, F, F', h₁, h₂, hi, hj, hcompl, hrange, -, hw⟩ :=
    exists_extendedFilling_split P h V isClosed_connectedComponent P.weight
  have hopen : IsOpenEmbedding D₀.i := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_i.isLocalHomeomorph D₀.injective_i
  have hopen' : IsOpenEmbedding D₀.j := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_j.isLocalHomeomorph D₀.injective_j
  have hcl : IsClosed (range D₀.i) := (isCompact_range hopen.continuous).isClosed
  have hcl' : IsClosed (range D₀.j) := (isCompact_range hopen'.continuous).isClosed
  have hp : p ∉ range D₀.j := fun h' =>
    disjoint_left.1 D₀.isCompl_range.disjoint
      ((Set.ext_iff.1 hrange p).2 mem_connectedComponent) h'
  obtain ⟨a, b, ha, hb, hab⟩ := hsplit Q₁ Q₂ P D₀ D₁ F F' h₁ h₂ hi hj hcompl hw y hy
  obtain ⟨a', b', ha', hb', hab'⟩ := hsplit Q₁ Q₂ P D₀ D₁ F F' h₁ h₂ hi hj hcompl hw y' hy'
  have e₁ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen hcl
    (fun h' => hq ((Set.ext_iff.1 hrange q).1 h'))) Q₁ h₁ rfl a a' ha ha'
  have e₂ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen' hcl' hp) Q₂ h₂ rfl b b' hb hb'
  rw [← (E.tensorIso D₁).symm_apply_apply y, ← (E.tensorIso D₁).symm_apply_apply y', hab, hab',
    unitIso_tensorIso_symm E D₁ h₁ h₂ h, unitIso_tensorIso_symm E D₁ h₁ h₂ h, e₁, e₂]

end ShortProofs.SurgeryHQFT

end
