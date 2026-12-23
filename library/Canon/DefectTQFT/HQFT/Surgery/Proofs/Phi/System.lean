/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Family
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralVectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.ProductSpan

/-!
# The decorated system of a modular crossed category

The vectors of decorated fillings in the theory of the reversed neutral component and in the
surgery theory of the `G`-centre form a decorated system: they follow gluings and disjoint unions
along corresponding decorations, and those in the theory of the centre span.

## Main results

* `ShortProofs.SurgeryHQFT.isDecoratedSystem_neutralVector_productVector`: the decorated system.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open TensorCat.Grading (Crossing)

noncomputable section

universe w' v' v u

namespace ShortProofs.SurgeryHQFT

attribute [local instance] neutralBraided

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} [RightRigidCategory (RevNeutral S)]
  {obj : DecoratedSurface (RevNeutral S) → ModuleCat.{v} k}
  {map : ∀ {S₁ T : DecoratedSurface (RevNeutral S)}, DecoratedCobordism S₁ T → (obj S₁ ⟶ obj T)}
  {μ : ∀ S₁ T : DecoratedSurface (RevNeutral S), obj S₁ ⊗ obj T ≅ obj (S₁.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **The vectors of decorated fillings form a decorated system**, for a theory on the reversed
neutral component and vectors with the laws and closed values of the surgery theory of the
centre. -/
theorem isDecoratedSystem_neutralVector_productVector (hS : S.IsGModular)
    (hZ : IsGraphFunctor obj map μ ε)
    (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (obj T))
    {H : HQFT.{0} X x 2 k} {D : k} (v : ∀ P : Filling (centreCrossed hS) φ, H.space P.surface)
    (hmod : letI := Grading.GCentre.rightRigid S.grading
      letI := Grading.GCentre.pivotal S.grading
      (centreCrossed hS).IsGModular)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling (centreCrossed hS) φ) (e : P.surface.XHomeomorph M),
        y = H.act e (v P)} = ⊤)
    (hglue : KeepsGluing H v) (hunion : KeepsUnion H v)
    (hclosed : letI := Grading.GCentre.rightRigid S.grading
      letI := Grading.GCentre.pivotal S.grading
      ∀ (P : Filling (centreCrossed hS) φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
        Nonempty (SurgeryPresentation P) ∧
          ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → S.grading.GCentre)
            (hR : ∀ a, (centreCrossed hS).grading.IsRepresentativeSimples k a (R a)),
            H.unitIso P.surface h (v P) = Q.value D N R fun a => (hR a).mem) :
    IsDecoratedSystem (neutralVector (X := X) (φ := φ) hZ hfin)
      (productVector hS.1.anchor (fun g A => Crossing.ofAnchor (hS.1.anchor g) A) v) :=
  isDecoratedSystem_of_isCorresponding
    (fun _ _ _ _ _ g F he hF hmap hg _ _ hA => ⟨neutralVector_glued hZ hfin he hF hg hA,
      productVector_glued hglue g F he hF hmap hA⟩)
    (fun _ _ _ D₀ D₁ F F' hi hj hc hw _ _ _ hA hA' =>
      ⟨neutralVector_union hZ hfin hi hj hc hw hA hA',
        (LinearEquiv.eq_symm_apply _).2 (productVector_union hunion D₀ D₁ F F' hi hj hc hA hA')⟩)
    (span_productVector_eq_top hS v hmod hspan hglue hunion hclosed)

end ShortProofs.SurgeryHQFT

end
