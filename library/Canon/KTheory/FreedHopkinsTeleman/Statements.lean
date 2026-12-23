/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PontryaginProduct
import Canon.KTheory.ConjugationTwisting.PushforwardFromOne
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lie.CompactForm.Differential
import Canon.FurtherNotions.LevelTwisting
import Mathlib.RepresentationTheory.Irreducible

/-!
# The theorem of Freed, Hopkins and Teleman

The Verlinde ring of a compact, simply connected group at a level is its twisted equivariant
`K`-theory in the degree of its dimension, with the Pontryagin product.
-/

noncomputable section

open Supplements Module LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

/-- **The theorem of Freed, Hopkins and Teleman.**  Let `G` be a compact, simply connected group
of unitary matrices, with complexified Lie algebra the semisimple `L`, acting on itself by
conjugation; it has simple factors with Cartan data `C j`, for a Cartan subalgebra whose coroots,
times `2 π i`, lie in the Lie algebra of `G`, a maximal torus.  For levels `k j ≥ 0` of the factors let
`τ` be a twisting of `G` that is transgressed from the level `k j + h_j^∨`, with an isomorphism `μ`
of its exterior square with its pull-back along the multiplication; one exists, and so do spinors `S`
of `𝔤 × ℝ^d` and of the matrices, `d = dim G`.  Then the Pontryagin
product of two classes in `K^τ_G(G)` in degree `d` (which is degree `-d`, by periodicity) is
defined and unique, and some isomorphism of the Verlinde ring at the level `k` with this group
takes products to Pontryagin products and the class of each weight `x` of level at most `k` to
the push-forward, along the inclusion of the identity, of the irreducible representation of `G`
of highest weight `x`, the space of lowest energy of the positive energy representation; that
push-forward is the only class that satisfies its definition.  A representation of `G` has highest
weight `x` when its differential `ρ`, a representation of `L`, has.

Catalogue: qt-thm-freed-hopkins-teleman-theorem
First proved or stated (we believe): Freed, Hopkins, Teleman (2011), Loop groups and twisted K-theory III.
See more: freed-remarks-chern-simons p.21
Convention: level-`k` positive energy classes are labelled by lowest energy spaces, so their ring is `Verlinde.productRing`; any twisting of the level, isomorphism over multiplication, sign of spinors; every compact Lie group is isomorphic to a unitary matrix group; degree `d` is `-d` by periodicity. -/
theorem exists_ringEquiv_twistedKDegree {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) :
    (∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (r : ℕ) (N : Fin r → ℕ)
      (C : ∀ j, CartanDatum (Fin (N j))) (e : (Σ j, Fin (N j)) ≃ ↥b.support),
      IsFactorDecomposition H b C e ∧ ∀ x, (2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot (e x : H.root) : H) ∈
          Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) ∧
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
      (b : (rootSystem H).Base) (r : ℕ) (N : Fin r → ℕ) (C : ∀ j, CartanDatum (Fin (N j)))
      (e : (Σ j, Fin (N j)) ≃ ↥b.support),
      IsFactorDecomposition H b C e →
      (∀ x, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H) ∈
        Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) →
    ∀ k : Fin r → ℕ,
      Nonempty (SpinOrientation G (finrank ℂ L)) ∧
      (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
        (τ : CompactOperatorBundle G (Conjugation G) K P),
        IsTransgressedTwisting φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) ∧
          Nonempty (MultiplicationIso τ)) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
        (P : Type) [TopologicalSpace P] [MulAction G P]
        (τ : CompactOperatorBundle G (Conjugation G) K P),
        IsTransgressedTwisting φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) →
      ∀ (μ : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L)),
        (∀ u v : τ.TwistedKDegree (finrank ℂ L), ∃! w, IsPontryaginProduct τ μ S u v w) ∧
        ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree (finrank ℂ L),
          (∀ u v, IsPontryaginProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
          ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
            (V : G →* Matrix (Fin m) (Fin m) ℂ)
            (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
            (lam : Dual ℂ H),
            (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
            (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
              (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) →
              V' h = V g) →
            Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp V') →
            ∀ ρ : L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
            FurtherTheory.IsDifferentialRepresentation
              (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ V' ρ →
            IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) lam →
            ∀ y, IsPushforwardFromOne μ S V y ↔ y = Φ (Verlinde.levelClass C k x) :=
  sorry

end KTheory.ConjugationTwisting
