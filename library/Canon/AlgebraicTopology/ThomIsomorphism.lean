/-
The Thom isomorphism of a real vector bundle in singular cohomology with coefficients `ℤ/2`.
-/
import Canon.AlgebraicTopology.RelativeCupProduct
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.RelativeCohomology.LineBundle

/-!
# The Thom isomorphism with coefficients `ℤ/2`

Let `E` be a real `n`-plane bundle over `B`, with projection `π`, and let `E₀` be its deleted
space, the set of the nonzero vectors.  A class of `H^n(E, E₀; ℤ/2)` is a fundamental cohomology
class of the bundle if it restricts, on every fibre pair `(E_b, E_b ∖ 0)`, to the class other
than zero.  By a theorem of Thom the bundle has exactly one such class `u`, and the Thom
isomorphism is the map `x ↦ π^* x ∪ u` from `H^k(B; ℤ/2)` to `H^(k+n)(E, E₀; ℤ/2)`.

The theorem of Thom is not proved here, so the Thom isomorphism is given as a relation between
the bundle and a linear map `φ`: the model fibre of the bundle has dimension `n`, the bundle has
a fundamental cohomology class `u`, which is the only one, and `φ` is the map `x ↦ π^* x ∪ u`.

The deleted space, the inclusions of the fibres and the projection as a continuous map are in
`Canon.Lemmas.RelativeCohomology.LineBundle`.

## Main definitions

* `Bundle.IsModTwoFundamentalClass`: the classes that are not zero on any fibre pair.
* `Bundle.modTwoCupMap`: the map `x ↦ π^* x ∪ u`, for a class `u` of `H^n(E, E₀; ℤ/2)`.
* `Bundle.IsModTwoThomMap`: a linear map is the Thom isomorphism of the bundle.
-/

universe u v

open AlgebraicTopology

namespace Bundle

variable {B : Type u} [TopologicalSpace B]

/-- A class `u` of `H^n(E, E₀; ℤ/2)` is a **fundamental cohomology class** of the real vector
bundle `E` if its restriction to the fibre pair `(E_b, E_b ∖ 0)` is not zero, for every point `b`
of the base. -/
def IsModTwoFundamentalClass (n : ℕ) (F : Type v) (E : B → Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E]
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n) : Prop :=
  ∀ b : B, (relativeCohomology.map (ZMod 2) (ZMod 2) n (fiberInclusion F E b)
    (mapsTo_fiberInclusion F E b) u :
      relativeCohomology (ZMod 2) (E b) (ZMod 2) ({0}ᶜ : Set (E b)) n) ≠ 0

/-- The linear map `x ↦ π^* x ∪ u` from `H^k(B; ℤ/2)` to `H^(k+n)(E, E₀; ℤ/2)`, for a class `u`
of `H^n(E, E₀; ℤ/2)` of a real vector bundle `E` over `B`: the pull-back of `x` along the
projection `π : E → B` followed by the relative cup product
`H^k(E) × H^n(E, E₀) → H^(k+n)(E, E₀)` with `u`. -/
noncomputable def modTwoCupMap (F : Type v) (E : B → Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] {n : ℕ}
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n) (k : ℕ) :
    relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n) :=
  relativeCohomology.map (ZMod 2) (ZMod 2) (k + n) (ContinuousMap.id _)
      (mapsTo_id_union_right ∅ (deletedSpace F E)) ∘ₗ
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (isOpen_preimage_val_empty_union_left _)
      (isOpen_preimage_val_empty_union_right _)).flip u ∘ₗ
    relativeCohomology.map (ZMod 2) (ZMod 2) k (projection F E) (Set.mapsTo_empty _ _)

/-- The linear map `φ : H^k(B; ℤ/2) → H^(k+n)(E, E₀; ℤ/2)` is the **Thom isomorphism** of the
real `n`-plane bundle `E` over `B`, in singular cohomology with coefficients `ℤ/2`: the model
fibre `F` of the bundle is a real vector space of finite dimension `n`, the bundle has a
fundamental cohomology class `u`, a class of `H^n(E, E₀)` whose restriction to every fibre pair
`(E_b, E_b ∖ 0)` is the class other than zero, this `u` is the only such class, and
`φ x = π^* x ∪ u` for every `x`, the pull-back of `x` along the projection `π : E → B` followed
by the cup product with `u`.  Here `E₀` is the deleted space of the bundle, the set of the
nonzero vectors of `E`, and the cup product is the relative cup product
`H^k(E) × H^n(E, E₀) → H^(k+n)(E, E₀)`.

At most one map `φ` is the Thom isomorphism of a bundle.  That every `n`-plane bundle has
exactly one fundamental cohomology class, so that there is such a map, and that this map is
bijective are the theorems of Thom; they are not part of this definition.  The bundle is a
vector bundle of Mathlib, and it is an `n`-plane bundle when its model fibre has dimension `n`.

See more: standard textbooks
Convention: a relation between the bundle and `φ`, as the existence and uniqueness of the fundamental class (Thom) are not proved here; `n`-plane bundle: a Mathlib vector bundle whose model fibre `F` has finite dimension `n`, as the relation requires; "the nonzero element" is read as "not zero". -/
def IsModTwoThomMap (n : ℕ) (F : Type v) (E : B → Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    [VectorBundle ℝ F E] (k : ℕ)
    (φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) (k + n)) : Prop :=
  FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n ∧
    ∃ u, IsModTwoFundamentalClass n F E u ∧ (∀ v, IsModTwoFundamentalClass n F E v → v = u) ∧
      φ = modTwoCupMap F E u k

end Bundle
