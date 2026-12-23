/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.Sphere
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopFilling

/-!
# Spanning on connected surfaces from positive genus

A connected X-surface is an X-surface over a model one with one base point.  On spheres related
vectors always span, so they span on every connected X-surface as soon as they do in positive
genus.

## Main results

* `FurtherProofs.HQFTComparison.span_rimRelated_of_forall_pos`: the reduction.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis
open scoped Manifold ContDiff

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S' : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

/-- **Related vectors span on connected X-surfaces as soon as they do in positive genus.** -/
theorem span_rimRelated_of_forall_pos (hγ : γ.IsGFusion k) {n : G → ℕ}
    {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    [Nonempty (Reps.ofFamily hγ n S hS).Label]
    (L : TransportLaws.{0} φ (Reps.ofFamily hγ n S hS))
    (U : UnionLaws.{0} φ (Reps.ofFamily hγ n S hS))
    {rim : ∀ P : Filling S' φ, GraphRim P (Reps.ofFamily hγ n S hS)} (hrim : IsNaturalRim rim)
    (hX : IsEilenbergMacLaneOneB G X) (M : XManifold.{0} X x 2) [ConnectedSpace M.M]
    (hpos : ∀ (g : ℕ) (e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (Model.surface g).carrier), 0 < g →
      M.orientation.IsPreserving (SphereCobordism.ofOrientation (Model.surface g).orientation) e →
      ∀ p ∈ M.basepoints, M.basepoints = {p} →
        Submodule.span k {y | ∃ (P : Filling S' φ) (z : (L.kernel U).theory.space P.surface)
          (f : P.surface.XHomeomorph M),
            RimRelated rim L U P z ∧ y = (L.kernel U).theory.act f z} = ⊤) :
    Submodule.span k {y | ∃ (P : Filling S' φ) (z : (L.kernel U).theory.space P.surface)
      (f : P.surface.XHomeomorph M),
        RimRelated rim L U P z ∧ y = (L.kernel U).theory.act f z} = ⊤ := by
  obtain ⟨g, e, he, p, hp, hM⟩ := exists_genus M
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact span_rimRelated_sphere hγ hS hD L U hrim hX M e he hp hM
  · exact hpos g e hg he p hp hM

end FurtherProofs.HQFTComparison

end
