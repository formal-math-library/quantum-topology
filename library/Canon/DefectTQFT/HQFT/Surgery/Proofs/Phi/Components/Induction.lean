/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Components.Split
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Criterion

/-!
# Vectors of fillings span as soon as they span for connected ones

The Lagrangian subspace of a filling with several components need not be a direct sum over the
components.  So sets of vectors of the extended fillings that multiply under disjoint unions and
follow a change of the Lagrangian subspace and weight span for all extended fillings once they span
for those of connected manifolds and of the empty one.

## Main results

* `ShortProofs.SurgeryHQFT.span_eq_top_of_connected`: the reduction to connected manifolds.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}
  {s : ∀ P : ExtendedFilling S φ, Set (E.space P.surface)}

/-- **Vectors of fillings that follow unions and changes of the extension data span as soon as
they do for connected manifolds and for the empty one.** -/
theorem span_eq_top_of_connected
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → Q.weight = P.weight + P'.weight →
      ∀ y ∈ s P, ∀ y' ∈ s P', (E.tensorIso D₁).symm (y ⊗ₜ y') ∈ Submodule.span k (s Q))
    (hchange : ∀ P P' : ExtendedFilling S φ, P.toFilling = P'.toFilling →
      ∃ T : E.space P.surface →ₗ[k] E.space P'.surface, Function.Surjective T ∧
        ∀ y ∈ s P, T y ∈ Submodule.span k (s P'))
    (hconn : ∀ P : ExtendedFilling S φ, ConnectedSpace P.toFilling.bare.W →
      Submodule.span k (s P) = ⊤)
    (hempty : ∀ P : ExtendedFilling S φ, IsEmpty P.toFilling.bare.W →
      Submodule.span k (s P) = ⊤)
    (P : ExtendedFilling S φ) : Submodule.span k (s P) = ⊤ := by
  suffices h : ∀ c (P : ExtendedFilling S φ),
      Nat.card (ConnectedComponents P.toFilling.bare.W) = c → Submodule.span k (s P) = ⊤ from
    h _ P rfl
  intro c
  induction c using Nat.strong_induction_on with | _ c ih => ?_
  intro P hc
  rcases isEmpty_or_nonempty P.toFilling.bare.W with hW | hW
  · exact hempty P hW
  by_cases hconn' : ConnectedSpace P.toFilling.bare.W
  · exact hconn P hconn'
  obtain ⟨p⟩ := hW
  have := finite_connectedComponents P.toFilling.bare.toCobordism
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.toFilling.bare.W
  obtain ⟨q, hq⟩ : ∃ q, q ∉ connectedComponent p := (ne_univ_iff_exists_notMem _).1 fun he =>
    hconn' { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
  let V : TopologicalSpace.Opens P.toFilling.bare.W :=
    ⟨connectedComponent p, isOpen_connectedComponent⟩
  obtain ⟨P₁, P₂, P', hP, D₀, D₁, F, F', hi, hj, hcompl, hw, hn₁, hn₂⟩ :=
    exists_extended_split P.toFilling V isClosed_connectedComponent
  obtain ⟨T, hT, hTs⟩ := hchange P' P hP
  have hopen : IsOpenEmbedding D₀.i := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_i.isLocalHomeomorph D₀.injective_i
  have hopen' : IsOpenEmbedding D₀.j := IsLocalHomeomorph.isOpenEmbedding_of_injective
    D₀.isLocalDiffeomorph_j.isLocalHomeomorph D₀.injective_j
  obtain ⟨z₁⟩ := hn₁.2 ⟨p, mem_connectedComponent⟩
  obtain ⟨z₂⟩ := hn₂.2 ⟨q, hq⟩
  have hcard : Nat.card (ConnectedComponents P'.toFilling.bare.W) = c := by rw [hP]; exact hc
  have := finite_connectedComponents P'.toFilling.bare.toCobordism
  have h₁ := ih _ (hcard ▸ card_connectedComponents_piece_lt hopen
    (isCompact_range hopen.continuous).isClosed (b := D₀.j z₂) (fun h =>
      disjoint_left.1 D₀.isCompl_range.disjoint h (mem_range_self _))) P₁ rfl
  have h₂ := ih _ (hcard ▸ card_connectedComponents_piece_lt hopen'
    (isCompact_range hopen'.continuous).isClosed (b := D₀.i z₁) (fun h =>
      disjoint_left.1 D₀.isCompl_range.disjoint (mem_range_self _) h)) P₂ rfl
  have hspan : Submodule.span k (s P') = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    rw [← (E.tensorIso D₁).symm_apply_apply y]
    have ht : E.tensorIso D₁ y ∈ Submodule.map₂ (TensorProduct.mk k _ _)
        (Submodule.span k (s P₁)) (Submodule.span k (s P₂)) := by
      rw [h₁, h₂, TensorProduct.map₂_mk_top_top_eq_top]
      exact Submodule.mem_top
    rw [Submodule.map₂_span_span] at ht
    refine (Submodule.map_span_le (E.tensorIso D₁).symm.toLinearMap _ _).2 ?_
      (Submodule.mem_map_of_mem ht)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hunion P₁ P₂ P' D₀ D₁ F F' hi hj hcompl hw a ha b hb
  refine eq_top_iff.2 ?_
  rw [← LinearMap.range_eq_top.2 hT, LinearMap.range_eq_map, ← hspan, Submodule.map_span_le]
  exact hTs

end ShortProofs.SurgeryHQFT

end
