/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Exists
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.RevTrace

/-!
# The pairs of vectors of the decorated refinements of a filling

Given vectors in two theories for every filling with a neutral second colouring, a filling relates
the two vectors of every second colouring of every refinement of it.

## Main definitions

* `ShortProofs.SurgeryHQFT.relatedPairs`: the related pairs.
* `ShortProofs.SurgeryHQFT.IsDecoratedSystem`: the laws of the vectors of decorated fillings.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {V H : ExtendedHQFT X x k}
  (b : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → V.space R.surface)
  (a : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → H.space R.surface)

/-- The pairs of vectors of the second colourings of the refinements of a filling. -/
def relatedPairs (P : ExtendedFilling S φ) : Set (V.space P.surface × H.space P.surface) :=
  {r | ∃ (ρ : Refinement P.toFilling) (A : NeutralDecoration ρ.toFilling),
    r = (V.act ρ.surfaceIso (b ρ.toExtended A), H.act ρ.surfaceIso (a ρ.toExtended A))}

/-- The vectors of a decorated filling are related by it. -/
theorem mem_relatedPairs_self (P : ExtendedFilling S φ) (A : NeutralDecoration P.toFilling) :
    (b P A, a P A) ∈ relatedPairs b a P :=
  ⟨Refinement.refl P.toFilling, A, Prod.ext (act_eq_refl V _ (fun _ => rfl) _).symm
    (act_eq_refl H _ (fun _ => rfl) _).symm⟩

/-- The laws of the vectors of decorated fillings: they follow gluings and disjoint unions, those
of a disjoint union of closed fillings are products, and those in the second theory span. -/
structure IsDecoratedSystem : Prop where
  /-- The decoration of a filling gives one of every glued filling with the glued vectors. -/
  glue : ∀ R W f Q e, IsGlued R W f Q e → ∀ A, ∃ A',
    b Q A' = V.act e (V.τ W (V.act f (b R A))) ∧ a Q A' = H.act e (H.τ W (H.act f (a R A)))
  /-- Decorations of two fillings give one of their union with the products of the vectors. -/
  union : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (Set.range F.index) (Set.range F'.index) →
    Q.weight = P.weight + P'.weight →
    ∀ A A', ∃ A'', b Q A'' = (V.tensorIso D₁).symm (b P A ⊗ₜ b P' A') ∧
      a Q A'' = (H.tensorIso D₁).symm (a P A ⊗ₜ a P' A')
  /-- A decoration of a union of closed fillings gives the product of the vectors of two
  decorations of the parts. -/
  split : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    IsEmpty P.surface.toXManifold.M → IsEmpty P'.surface.toXManifold.M →
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (Set.range F.index) (Set.range F'.index) →
    Q.weight = P.weight + P'.weight →
    ∀ A'', ∃ A A', b Q A'' = (V.tensorIso D₁).symm (b P A ⊗ₜ b P' A') ∧
      a Q A'' = (H.tensorIso D₁).symm (a P A ⊗ₜ a P' A')
  /-- The vectors in the second theory span. -/
  span_snd : ∀ M : ExtendedXSurface X x, Submodule.span k
    {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M) (A : _), z = H.act e (a P A)} = ⊤

variable {b a}

/-- The second entries of related pairs span. -/
theorem IsDecoratedSystem.span_snd_relatedPairs (h : IsDecoratedSystem b a)
    (M : ExtendedXSurface X x) : Submodule.span k
    {z | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), ∃ r ∈ relatedPairs b a P,
      z = H.act e r.2} = ⊤ := by
  refine eq_top_iff.2 ((h.span_snd M).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨P, e, A, rfl⟩
  exact ⟨P, e, _, mem_relatedPairs_self b a P A, rfl⟩

end ShortProofs.SurgeryHQFT

end
