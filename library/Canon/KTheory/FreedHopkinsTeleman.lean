/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.LoopMonodromy
import Canon.Lie.CompactForm
import Canon.RootSystem.Highest
import Canon.Verlinde.Product

/-!
# Levels of twistings of a group acting on itself by conjugation

The Cartan data of the simple factors of a compact, simply connected group with a maximal torus,
and the level of a twisting for conjugation: the monodromy of the twisting along the coroot loops
of the torus, one multiple of the basic form for each factor.

## Main definitions

* `KTheory.ConjugationTwisting.IsFactorDecomposition`: the Cartan data of the simple factors.
* `KTheory.ConjugationTwisting.HasLevel`: the level of a twisting.
* `Verlinde.levelClass`: the classes of the irreducible representations of level `k`.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  (φ : L →ₗ[ℂ] Matrix n n ℂ) (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L]

/-- The family `C` of Cartan data and the numbering `e` of the simple roots of the base `b` give
the **simple factors** of the semisimple Lie algebra `L` for the Cartan subalgebra `H`, so of a
simply connected group with this Lie algebra and maximal torus: each datum is of finite type and
indecomposable, its Cartan matrix is that of its simple roots, and roots of different data are
orthogonal.

See more: standard textbooks
Convention: the simple factors of a simply connected group are given by those of its root system, with `a i j = ⟨α_j, α_i^∨⟩`. -/
structure IsFactorDecomposition {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    (b : (rootSystem H).Base) (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support) :
    Prop where
  /-- Each datum is of finite type. -/
  isFiniteType : ∀ j, (C j).IsFiniteType
  /-- Each datum is indecomposable. -/
  isIndecomposable : ∀ j, (C j).IsIndecomposable
  /-- The Cartan matrices are those of the simple roots. -/
  pairing_eq : ∀ (j : J) (i i' : I j),
    (rootSystem H).pairing (e ⟨j, i'⟩ : H.root) (e ⟨j, i⟩ : H.root) = ((C j).cartan i i' : ℂ)
  /-- Roots of different factors are orthogonal. -/
  pairing_eq_zero : ∀ (j j' : J) (i : I j) (i' : I j'), j ≠ j' →
    (rootSystem H).pairing (e ⟨j', i'⟩ : H.root) (e ⟨j, i⟩ : H.root) = 0

variable {b : (rootSystem H).Base} {J : Type*} [Fintype J] {I : J → Type*}
  [∀ j, Fintype (I j)] {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]

open Classical in
/-- A twisting `τ` of a compact, simply connected group `G` acting on itself by conjugation has
**level `k`**, one integer for each simple factor: its class in `H³_G(G;ℤ) = ℤ^r` is `k`, for the
generators that give the basic forms on the Lie algebra.  This class is read on the maximal torus,
which determines it.  Along the loop of the simple coroot `α_x^∨` the monodromy of `τ` is the
character of the torus that the basic forms times the levels pair with this coroot,
`α_y^∨ ↦ k_j (α_x^∨, α_y^∨)` for `α_y` in the factor `j`.  In the basic form the coroot of the
highest root `θ` has square length `2`, so that
`(α_x^∨, α_y^∨) = ⟨α_y, α_x^∨⟩ (θ, θ) / (2 d_y)`.

See more: teleman-five-lectures-tft p.11
See more: freed-remarks-chern-simons p.21
See more: fht-consistent-orientation-moduli p.17
Convention: `k` is the class of `τ` in `H³_G(G;ℤ) = ℤ^r`, onto which the levels in `H⁴(BG;ℤ) = ℤ^r` are transgressed; `G` being simply connected, its restriction to the maximal torus determines it, and there it is the form whose pairing with a coroot is the monodromy of `τ` along the loop of that coroot; positive levels have positive monodromy, for the basic form. -/
structure HasLevel (C : ∀ j, CartanDatum (I j)) (e : (Σ j, I j) ≃ ↥b.support)
    (τ : CompactOperatorBundle G (Conjugation G) K P) (k : J → ℤ) : Prop where
  /-- The group `G` is compact and simply connected, with the complexified Lie algebra `L`. -/
  isCompactForm : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ
  /-- The Cartan data are those of its simple factors. -/
  isFactorDecomposition : IsFactorDecomposition H b C e
  /-- The monodromies along the simple coroots of the maximal torus are those of the level. -/
  exists_torus : ∃ a : ((Σ j, I j) → ℝ) → G,
    (∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))) ∧
    ∀ x, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single x s))) fun y =>
      k y.1 * (rootSystem H).pairingIn ℤ (e y : H.root) (e x : H.root) *
        (C y.1).rootNorm (C y.1).highestRoot / (2 * (C y.1).d y.2)

end KTheory.ConjugationTwisting

namespace Verlinde

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (C : ∀ j, CartanDatum (I j)) (k : J → ℕ)

/-- The **class `[V_x]` of a weight** `x` in the Verlinde ring at the level `k`, for a tuple `x`
of dominant weights with `x j` of level at most `k j`: the basis element of the irreducible
representation of positive energy that `x` indexes.

See more: standard textbooks
Convention: irreducibles of level `k` are indexed by these weights, and the class of `x` is the function `σ ↦ ∏ j, χ_{x j} (t_{σ j})` of `Verlinde.productRing`; a datum not of finite type and indecomposable, outside the domain meant, gets the default values of that ring's exponentials. -/
def levelClass (x : ∀ j, {x // x ∈ levelWeights (C j) (k j)}) : productRing C k :=
  ⟨productClass C k fun j => (x j).1, Subring.subset_closure ⟨_, fun j => (x j).2, rfl⟩⟩

end Verlinde
