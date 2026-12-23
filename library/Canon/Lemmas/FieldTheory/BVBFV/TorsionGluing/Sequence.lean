/-
The exact sequence of a gluing in integral and in de Rham cohomology.
-/
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsion
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.RelativeCohomology.RealClass

/-!
# The sequence of a gluing

The torsions of the pieces multiply along the sequence
`⋯ → H^q(M₂, ∂₁M₂) → H^q(M, ∂₁M) → H^q(M₁, ∂₁M₁) → H^{q+1}(M₂, ∂₁M₂) → ⋯`
of integral cohomology, read in de Rham cohomology by periods.  `BVBFV.IsGluingSequence` collects
what the gluing of torsions uses about it.

## Main definitions

* `BVBFV.periodEquivA P q`: de Rham's isomorphism for `(M, ∂₁M)`.
* `BVBFV.IsGluingSequence G a b δ aR bR δR`: the maps are the sequence of the gluing.
-/

open scoped Manifold ContDiff
open Manifold Manifold.DeRhamPeriods AlgebraicTopology Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- De Rham's isomorphism for the pair of a polarised manifold and its `A`-part. -/
abbrev periodEquivA (P : PolarisedManifold n) (q : ℕ) :
    P.cohomologyA q ≃ₗ[ℝ] relativeCohomology ℝ P.M ℝ (P.incl '' P.aPart) q :=
  (isBoundaryEmbedding_incl P).deRhamEquiv P.isClopen_aPart q

variable {P₁ P₂ P : PolarisedManifold n}

/-- The maps `a, b, δ` of integral cohomology and `aR, bR, δR` of de Rham cohomology form the
exact sequences of the gluing, correspond by periods, and the real ones are extension from the
second piece, restriction to the first one and, up to sign, the pairing on the seam. -/
structure IsGluingSequence (G : BoundaryGluing P₁ P₂ P)
    (a : ∀ q, relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) q →ₗ[ℤ]
      relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q)
    (b : ∀ q, relativeCohomology ℤ P.M ℤ (P.incl '' P.aPart) q →ₗ[ℤ]
      relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q)
    (δ : ∀ q, relativeCohomology ℤ P₁.M ℤ (P₁.incl '' P₁.aPart) q →ₗ[ℤ]
      relativeCohomology ℤ P₂.M ℤ (P₂.incl '' P₂.aPart) (q + 1))
    (aR : ∀ q, P₂.cohomologyA q →ₗ[ℝ] P.cohomologyA q)
    (bR : ∀ q, P.cohomologyA q →ₗ[ℝ] P₁.cohomologyA q)
    (δR : ∀ q, P₁.cohomologyA q →ₗ[ℝ] P₂.cohomologyA (q + 1)) : Prop where
  /-- The integral sequence starts with an injection. -/
  injective : Injective (a 0)
  /-- It is exact at the glued manifold. -/
  exact_glued : ∀ q, LinearMap.range (a q) = LinearMap.ker (b q)
  /-- It is exact at the first piece. -/
  exact_fst : ∀ q, LinearMap.range (b q) = LinearMap.ker (δ q)
  /-- It is exact at the second piece. -/
  exact_snd : ∀ q, LinearMap.range (δ q) = LinearMap.ker (a (q + 1))
  /-- The real sequence starts with an injection. -/
  injective_real : Injective (aR 0)
  /-- The real sequence is exact at the glued manifold. -/
  exact_glued_real : ∀ q, LinearMap.range (aR q) = LinearMap.ker (bR q)
  /-- The real sequence is exact at the first piece. -/
  exact_fst_real : ∀ q, LinearMap.range (bR q) = LinearMap.ker (δR q)
  /-- The real sequence is exact at the second piece. -/
  exact_snd_real : ∀ q, LinearMap.range (δR q) = LinearMap.ker (aR (q + 1))
  /-- The first maps correspond by periods. -/
  realClass_extension : ∀ q x, realClass P.M (P.incl '' P.aPart) q (a q x) = periodEquivA P q
    (aR q ((periodEquivA P₂ q).symm (realClass P₂.M (P₂.incl '' P₂.aPart) q x)))
  /-- The second maps correspond by periods. -/
  realClass_restriction : ∀ q x, realClass P₁.M (P₁.incl '' P₁.aPart) q (b q x) =
    periodEquivA P₁ q (bR q ((periodEquivA P q).symm (realClass P.M (P.incl '' P.aPart) q x)))
  /-- The connecting maps correspond by periods. -/
  realClass_connecting : ∀ q x, realClass P₂.M (P₂.incl '' P₂.aPart) (q + 1) (δ q x) =
    periodEquivA P₂ (q + 1)
      (δR q ((periodEquivA P₁ q).symm (realClass P₁.M (P₁.incl '' P₁.aPart) q x)))
  /-- The first map is the adjoint of restriction to the second piece. -/
  adjoint : ∀ p q, q + p = n + 1 → ∀ (β : P.closedB q) (β₂ : P₂.closedB q),
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
    ∀ y, classPairing P p q (P.classB q β) (aR p y) = classPairing P₂ p q (P₂.classB q β₂) y
  /-- The second map is restriction to the first piece. -/
  restriction : ∀ p (α : P.closedA p) (α₁ : P₁.closedA p),
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
    bR p (P.classA p α) = P₁.classA p α₁
  /-- The connecting map is, up to sign, the pairing on the seam. -/
  connecting : ∀ p q, q + (p + 1) = n + 1 → ∃ c : ℝ, |c| = 1 ∧
    ∀ y x, classPairing P₂ (p + 1) q y (δR p x) = c * G.classSeamPairing p q y x

end BVBFV
