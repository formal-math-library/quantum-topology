/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.KTheory.TwistedPairing

/-!
# Morita equivalences of twistings

Bundles of algebras with the same twisted `K`-groups need not be isomorphic: the notion of
equivalence for them is Morita equivalence.  Two bundles of algebras of compact operators are Morita
equivalent when they become isomorphic after the tensor product with the compact operators of a
representation of the group.

## Main definitions

* `KTheory.CompactOperatorBundle.Stabilization σ ρ`: the bundle `ρ` is such a tensor product of `σ`.
* `KTheory.CompactOperatorBundle.MoritaEquivalence σ τ`: Morita equivalences.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]

/-- A **stabilisation** of an equivariant bundle `σ` of algebras of compact operators over `X`: an
identification of the bundle `ρ` with the tensor product of `σ` with the algebra of the compact
operators of a representation of the group
(`KTheory.CompactOperatorBundle.nonempty_stabilization_iff`). Multiplication with the class of that
representation is an isomorphism of the twisted K-groups of `σ` and `ρ`
(`KTheory.CompactOperatorBundle.Stabilization.equiv`).

See more: standard textbooks
Convention: the algebra is a twisting of the point; it is that of a representation when it has a twisted representation of dimension one, which is given together with its class. -/
structure Stabilization (σ : CompactOperatorBundle G X H₁ P₁) (ρ : CompactOperatorBundle G X H P) where
  /-- The Hilbert space of the representation. -/
  Space : Type
  /-- Its norm. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- Its inner product. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- It is complete. -/
  [completeSpace : CompleteSpace Space]
  /-- It is not zero. -/
  [nontrivial : Nontrivial Space]
  /-- The frames of the algebra of its compact operators. -/
  Frames : Type
  /-- Their topology. -/
  [topologicalSpace : TopologicalSpace Frames]
  /-- The action of the group on them. -/
  [mulAction : MulAction G Frames]
  /-- The algebra of the compact operators. -/
  point : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) Space Frames
  /-- A frame of it. -/
  frame : Frames
  /-- A twisted representation of dimension one. -/
  character : point.FrameExtension frame →* Matrix (Fin 1) (Fin 1) ℂ
  /-- Its class. -/
  unit : point.twistedK
  /-- It is the class. -/
  isRepresentationClass_unit : point.IsRepresentationClass frame character unit
  /-- The identification of the tensor product with `ρ`. -/
  pairing : Pairing σ point ρ EquivariantMap.fst

namespace Stabilization

variable {σ : CompactOperatorBundle G X H₁ P₁} {ρ : CompactOperatorBundle G X H P}
  (s : Stabilization σ ρ)

instance : NormedAddCommGroup s.Space := s.normedAddCommGroup

instance : InnerProductSpace ℂ s.Space := s.innerProductSpace

instance : CompleteSpace s.Space := s.completeSpace

instance : Nontrivial s.Space := s.nontrivial

instance : TopologicalSpace s.Frames := s.topologicalSpace

instance : MulAction G s.Frames := s.mulAction

end Stabilization

/-- A **Morita equivalence** of two equivariant bundles `σ` and `τ` of algebras of compact operators
over `X`, in the form of a stable isomorphism: the tensor products of `σ` and of `τ` with the algebra
of the compact operators of one representation of the group are identified with one bundle.  Over a
compact Hausdorff space `X` there is one exactly when the algebras of sections have an equivariant
Morita bimodule over `X`: `KTheory.CompactOperatorBundle.nonempty_moritaEquivalence_iff_bimodule`.

See more: teleman-five-lectures-tft p.10
Convention: for algebras of compact operators Morita equivalence is stable isomorphism; the equivalence is the pair of identifications, which fixes the isomorphism of `K`-groups. -/
structure MoritaEquivalence (σ : CompactOperatorBundle G X H₁ P₁)
    (τ : CompactOperatorBundle G X H₂ P₂) where
  /-- The fibre of the common stabilisation. -/
  Fibre : Type
  /-- Its norm. -/
  [normedAddCommGroup : NormedAddCommGroup Fibre]
  /-- Its inner product. -/
  [innerProductSpace : InnerProductSpace ℂ Fibre]
  /-- It is complete. -/
  [completeSpace : CompleteSpace Fibre]
  /-- It is not zero. -/
  [nontrivial : Nontrivial Fibre]
  /-- Its frames. -/
  Frames : Type
  /-- Their topology. -/
  [topologicalSpace : TopologicalSpace Frames]
  /-- The action of the group on them. -/
  [mulAction : MulAction G Frames]
  /-- The common stabilisation. -/
  stable : CompactOperatorBundle G X Fibre Frames
  /-- It is one of `σ`. -/
  left : Stabilization σ stable
  /-- It is the tensor product of `τ` with the same algebra. -/
  pairing : Pairing τ left.point stable EquivariantMap.fst

namespace MoritaEquivalence

variable {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  (e : MoritaEquivalence σ τ)

instance : NormedAddCommGroup e.Fibre := e.normedAddCommGroup

instance : InnerProductSpace ℂ e.Fibre := e.innerProductSpace

instance : CompleteSpace e.Fibre := e.completeSpace

instance : Nontrivial e.Fibre := e.nontrivial

instance : TopologicalSpace e.Frames := e.topologicalSpace

instance : MulAction G e.Frames := e.mulAction

end MoritaEquivalence

end KTheory.CompactOperatorBundle
