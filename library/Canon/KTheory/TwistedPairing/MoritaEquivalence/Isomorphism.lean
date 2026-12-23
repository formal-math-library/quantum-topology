/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence
import Canon.Lemmas.KTheory.ExteriorProduct
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting

/-!
# The isomorphism of twisted `K`-groups of a Morita equivalence

A bundle of algebras and its tensor product with the compact operators of a representation have the
same twisted `K`-groups.  So a Morita equivalence of two bundles gives an isomorphism of their groups.

## Main definitions

* `KTheory.CompactOperatorBundle.MoritaEquivalence.equiv`: this isomorphism.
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

/-- Multiplication by the class of the representation of dimension one is an isomorphism of the twisted
groups of a bundle and of its stabilisation. -/
def Stabilization.equiv {σ : CompactOperatorBundle G X H₁ P₁} {ρ : CompactOperatorBundle G X H P}
    (s : Stabilization σ ρ) : σ.twistedK ≃+ ρ.twistedK :=
  have hf : IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X).1 :=
    (Homeomorph.prodUnique X (WithTrivialAction G PUnit.{1})).isHomeomorph
  AddEquiv.ofBijective ((s.pairing.exteriorProduct hf).flip s.unit) <|
    (Function.bijective_iff_existsUnique _).2 fun z => by
      obtain ⟨x, hx, hu⟩ :=
        existsUnique_isProduct_character s.pairing s.isRepresentationClass_unit z
      have h := fun x => s.pairing.isProduct_exteriorProduct hf x s.unit
      refine ⟨x, Subtype.ext ((h x).unique hx), fun y hy => hu y ?_⟩
      rw [← hy]
      exact h y

namespace MoritaEquivalence

variable {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  (e : MoritaEquivalence σ τ)

/-- The common stabilisation as one of `τ`. -/
def right : Stabilization τ e.stable :=
  { e.left with pairing := e.pairing }

/-- **The isomorphism of twisted `K`-groups of a Morita equivalence** of `σ` and `τ`: a class `x` of `σ`
goes to the class `y` of `τ` for which the products of `x` and of `y` with the class of the
representation of dimension one agree in the common stabilisation:
`KTheory.CompactOperatorBundle.MoritaEquivalence.equiv_eq_iff`.

See more: standard textbooks -/
def equiv : σ.twistedK ≃+ τ.twistedK :=
  e.left.equiv.trans e.right.equiv.symm

end MoritaEquivalence

end KTheory.CompactOperatorBundle
