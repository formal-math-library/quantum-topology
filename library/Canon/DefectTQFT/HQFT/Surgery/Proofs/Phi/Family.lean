/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Relation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Cap
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Composite
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingUnique
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.MapInvariance

/-!
# The intertwining family of a decorated system

Vectors of decorated fillings in two theories that follow gluings and disjoint unions along
corresponding decorations form a decorated system.  With the surgery values on closed connected
fillings the intertwiners of such a system form an intertwining family.

## Main results

* `ShortProofs.SurgeryHQFT.isDecoratedSystem_of_isCorresponding`: the decorated system.
* `ShortProofs.SurgeryHQFT.KeepsFillings.isIntertwiningFamily_of_closed`: intertwiners with the
  surgery values form an intertwining family.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {V H : ExtendedHQFT X x k}
  {b : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → V.space R.surface}
  {a : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → H.space R.surface}

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- **A decorated system from the laws along corresponding decorations.** -/
theorem isDecoratedSystem_of_isCorresponding [MonoidalPreadditive C]
    (hglue : ∀ (R : ExtendedFilling S φ) (W : WeightedXCobordism X x) (f : R.surface.Iso W.base₀)
      (Q : ExtendedFilling S φ) (e : W.base₁.Iso Q.surface)
      (g : XCobordism.Gluing R.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
        (R.attachIso W f).toXHomeomorph)
      (F : R.toFilling.GraphImage Q.toFilling g.j₀),
      (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) →
      Function.Bijective F.index →
      (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) →
      WeightedXCobordism.IsGluing R.bare W.forgetTarget Q.bare (R.attachIso W f) g →
      ∀ A A', GraphImage.IsCorresponding F A A' →
        b Q A' = V.act e (V.τ W (V.act f (b R A))) ∧ a Q A' = H.act e (H.τ W (H.act f (a R A))))
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (Set.range F.index) (Set.range F'.index) →
      Q.weight = P.weight + P'.weight →
      ∀ A A' A'', GraphImage.IsCorresponding F A A'' → GraphImage.IsCorresponding F' A' A'' →
        b Q A'' = (V.tensorIso D₁).symm (b P A ⊗ₜ b P' A') ∧
          a Q A'' = (H.tensorIso D₁).symm (a P A ⊗ₜ a P' A'))
    (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k
      {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M) (A : _), z = H.act e (a P A)} = ⊤) :
    IsDecoratedSystem b a where
  glue R W f Q e := by
    rintro ⟨g, F, he, hF, hmap, hw⟩ A
    obtain ⟨A', hA⟩ := exists_isCorresponding F hF.surjective A
    exact ⟨A', hglue R W f Q e g F he hF hmap hw A A' hA⟩
  union P P' Q D₀ D₁ F F' hi hj hc hw A A' := by
    obtain ⟨A'', hA, hA'⟩ := exists_isCorresponding_union F F' hc A A'
    exact ⟨A'', hunion P P' Q D₀ D₁ F F' hi hj hc hw A A' A'' hA hA'⟩
  split P P' Q D₀ D₁ F F' _ _ hi hj hc hw A'' := by
    obtain ⟨A, hA⟩ := exists_isCorresponding_restrict F A''
    obtain ⟨A', hA'⟩ := exists_isCorresponding_restrict F' A''
    exact ⟨A, A', hunion P P' Q D₀ D₁ F F' hi hj hc hw A A' A'' hA hA'⟩
  span_snd := hspan

variable {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface} {D : k}

/-- **Intertwiners with the surgery values form an intertwining family**, if the elbows of `V`
pair non-trivially. -/
theorem KeepsFillings.isIntertwiningFamily_of_closed (hK : KeepsFillings Φ)
    (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) (y : V.space P.surface),
        H.unitIso P.surface h (Φ P y) =
          P.presentedValue Q D N R (fun a => (hR a).mem) * V.unitIso P.surface h y)
    (hne : ∃ P : ExtendedFilling S φ, IsEmpty P.surface.toXManifold.M ∧ Φ P ≠ 0)
    (hV : ∀ (M : ExtendedXSurface X x) (n : ℤ), capPair V M n ≠ 0) :
    IsIntertwiningFamily V H D Φ :=
  have hinv := fun Z g h HZ hZ => hK.closedScalar_withMap hX hS hclosed Z g h HZ hZ
  have hwith := hK.conjIso_withMap hinv
  hK.isIntertwiningFamily (exists_glued_composite hwith)
    (fun W _ P f Z Z' a a' h h' => hK.closedScalar_glued_unique hinv W P f Z Z' a a' h h')
    (hK.exists_cap hinv) hV hclosed hne (exists_glue_homotopy hwith)

end ShortProofs.SurgeryHQFT

end
