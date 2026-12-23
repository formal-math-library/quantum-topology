/-
The Stiefel–Whitney classes of a real vector bundle, by the Thom isomorphism and the Steenrod
squares, and the total Stiefel–Whitney class.
-/
import Canon.AlgebraicTopology.CohomologySeries
import Canon.AlgebraicTopology.SteenrodSquare
import Canon.AlgebraicTopology.ThomIsomorphism

/-!
# The total Stiefel–Whitney class of a real vector bundle

Let `E` be a real `n`-plane bundle over `B`, with deleted space `E₀`, fundamental cohomology
class `u` in `H^n(E, E₀; ℤ/2)` and Thom isomorphism `φ x = π^* x ∪ u`.  The Stiefel–Whitney class
`w_i` of the bundle is the class of `H^i(B; ℤ/2)` with `φ (w_i) = Sq^i u` (Thom), and the total
Stiefel–Whitney class is the formal cohomology series `1 + w_1 + w_2 + ⋯ + w_n`.

The theorem of Thom, that the bundle has exactly one fundamental cohomology class and that `φ` is
bijective, is not proved here, so the classes are given as relations between the bundle and a
cohomology class, or a formal cohomology series.  The relation of the total class requires the
model fibre of the bundle to have dimension `n`.

## Main definitions

* `Bundle.IsStiefelWhitneyClass`: a class is the Stiefel–Whitney class `w_i` of a real vector
  bundle.
* `Bundle.IsTotalStiefelWhitneyClass`: a series of the ring `H^∞(B; ℤ/2)` is the total
  Stiefel–Whitney class.
-/

universe u v

open AlgebraicTopology

namespace Bundle

variable {B : Type u} [TopologicalSpace B]

/-- The class `x` of `H^i(B; ℤ/2)` is the **Stiefel–Whitney class** `w_i(ξ)` of a real `n`-plane
bundle `ξ` with total space `E` over `B`, by Thom's formula `w_i(ξ) = φ⁻¹ (Sq^i (φ 1))`: the
bundle has a fundamental cohomology class `u` in `H^n(E, E₀; ℤ/2)`, which is the only one, and
`x` is the class with `φ x = Sq^i u`, which is the only one, where `φ x = π^* x ∪ u` is the Thom
isomorphism `H^i(B; ℤ/2) → H^(i+n)(E, E₀; ℤ/2)` and `Sq^i` is the Steenrod square.  The class with
`φ y = Sq^i u` is a class `y` of the cohomology of `B` relative to the empty set, and `x` is `y`
read in `H^i(B; ℤ/2)`. -/
def IsStiefelWhitneyClass (n : ℕ) (F : Type v) (E : B → Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (i : ℕ) (x : singularCohomologyB (ZMod 2) B (ZMod 2) i) : Prop :=
  ∃ (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n)
    (y : relativeCohomology (ZMod 2) B (ZMod 2) ∅ i),
    IsModTwoFundamentalClass n F E u ∧ (∀ v, IsModTwoFundamentalClass n F E v → v = u) ∧
    modTwoCupMap F E u i y = steenrodSq i (deletedSpace F E) (Nat.add_comm n i) u ∧
    (∀ z, modTwoCupMap F E u i z = steenrodSq i (deletedSpace F E) (Nat.add_comm n i) u →
      z = y) ∧
    relativeCohomology.forget (ZMod 2) B (ZMod 2) ∅ i y = x

/-- The formal cohomology series `w` of the ring `H^∞(B; ℤ/2)` is the **total Stiefel–Whitney
class** `w(ξ) = 1 + w_1(ξ) + w_2(ξ) + ⋯ + w_n(ξ)` of a real `n`-plane bundle `ξ` with total space
`E` over a topological space `B`: the model fibre `F` of the bundle is a real vector space of
finite dimension `n`, the bundle has, for every `i ≥ 0`, a Stiefel–Whitney class
`w_i(ξ) = c i` in `H^i(B; ℤ/2)`, and `w` is the sum, in the ring of the formal cohomology series,
of the unit and of the classes `w_1(ξ)`, …, `w_n(ξ)`, each a series with a single term.  Here
`w_i(ξ)` is the class with `π^* w_i(ξ) ∪ u = Sq^i u`, for the fundamental cohomology class `u` of
the bundle and the Steenrod square `Sq^i`.  The class `w_0(ξ)` is the unit and the classes
`w_i(ξ)` with `i > n` are zero, so that the term of degree `i` of `w` is `w_i(ξ)` for every
`i ≥ 0`, and at most one series is the total Stiefel–Whitney class of a bundle.  That every
`n`-plane bundle has one is part of the theorem of Thom, which is not part of this definition.
The bundle is a vector bundle of Mathlib, and it is an `n`-plane bundle when its model fibre has
dimension `n`.

See more: fnop-foundations-four-manifolds p.54
Convention: a relation between the bundle and an element `w` of the ring `H^∞(B; ℤ/2)` of entries p.2773, as Thom's theorem is not proved here; `w_i` is Thom's `φ⁻¹ Sq^i φ(1)`: the only `x` with `π^* x ∪ u = Sq^i u`, `u` the only fundamental class; the relation requires `dim F = n`. -/
def IsTotalStiefelWhitneyClass (n : ℕ) (F : Type v) (E : B → Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (w : CohomologySeries B) : Prop :=
  FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n ∧
    ∃ c : ∀ i : ℕ, singularCohomologyB (ZMod 2) B (ZMod 2) i,
      (∀ i : ℕ, IsStiefelWhitneyClass n F E i (c i)) ∧
        w = 1 + ∑ i ∈ Finset.Icc 1 n, CohomologySeries.single i (c i)

end Bundle
