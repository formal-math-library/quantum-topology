import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.VectorBundle.Basic

/-!
# The naturality axiom for Stiefel–Whitney classes

The Stiefel–Whitney classes attach to every real vector bundle `ξ` classes `w_i(ξ)` in the
singular cohomology `H^i(B(ξ); ℤ/2)` of its base.  Their naturality axiom is a condition on such
a family of classes: it is compatible with bundle maps.

## Main definitions

* `Bundle.ModTwoClassFamily`: the families of classes `w_i(ξ)` in `H^i(B(ξ); ℤ/2)`, one for every
  `i ≥ 0` and every real vector bundle `ξ`.
* `Bundle.ModTwoClassFamily.IsNatural`: the naturality axiom `w_i(ξ) = f^* w_i(η)` for every
  continuous map `f` covered by a bundle map from `ξ` to `η`.
-/

open AlgebraicTopology

namespace Bundle

/-- A family of mod 2 cohomology classes of real vector bundles: a class `w i F E` in the singular
cohomology group `H^i(B; ℤ/2)` for every `i ≥ 0` and every real vector bundle over a topological
space `B`, with fibres `E b` and model fibre the finite-dimensional real normed space `F`. -/
def ModTwoClassFamily : Type 1 :=
  ∀ (i : ℕ) {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E], singularCohomologyB (ZMod 2) B (ZMod 2) i

/-- The **naturality axiom for Stiefel–Whitney classes**, as a condition on a family `w` of mod 2
cohomology classes of real vector bundles.  Let `ξ` and `η` be real vector bundles with bases `B₁`
and `B₂`, and let `f : B₁ → B₂` be a continuous map covered by a bundle map from `ξ` to `η`: a
continuous map `g` of the total spaces that sends the fibre of `ξ` over each point `b` by a linear
isomorphism onto the fibre of `η` over `f b`.  Then `w_i(ξ) = f^* w_i(η)` in `H^i(B₁; ℤ/2)` for
every `i`, where `f^*` is the homomorphism induced by `f` on singular cohomology with
coefficients in `ℤ/2`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.324.
See more: Randal-Williams, Characteristic classes and K-theory, Theorem 2.4.1 (i)–(ii); Wikipedia, Chern
class; May, A Concise Course in Algebraic Topology
See more: fnop-foundations-four-manifolds p.54
Convention: a real vector bundle is one of Mathlib, with fibres `E b` over a base `B` and a finite-dimensional model fibre `F`; the axiom is stated as a predicate on an arbitrary family of classes. -/
def ModTwoClassFamily.IsNatural (w : ModTwoClassFamily) : Prop :=
  ∀ (i : ℕ) {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂] (F₁ F₂ : Type)
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂] (E₁ : B₁ → Type) (E₂ : B₂ → Type)
    [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (TotalSpace F₂ E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    (f : C(B₁, B₂)) (g : TotalSpace F₁ E₁ → TotalSpace F₂ E₂),
    Continuous g →
    (∀ b : B₁, ∃ L : E₁ b ≃ₗ[ℝ] E₂ (f b), ∀ v : E₁ b, g ⟨b, v⟩ = ⟨f b, L v⟩) →
    w i F₁ E₁ = singularCohomologyB.map (ZMod 2) (ZMod 2) i f (w i F₂ E₂)

end Bundle
