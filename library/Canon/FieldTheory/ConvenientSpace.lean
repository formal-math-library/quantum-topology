/-
Convenient vector spaces given by a family of linear functionals.
-/
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convenient vector spaces

A locally convex space is convenient when each of its Mackey Cauchy sequences converges.  Its
smooth curves, and so the differentiable vector space that it gives, depend only on its bounded
sets, which are those bounded under every continuous functional.  The predicates here are written
for a subspace of a module with a separating family of linear functionals.

## Main definitions

* `IsScalarlyBounded`: sets bounded under each functional of a family.
* `IsConvenientOn`: convenient vector spaces.
* `IsScalarlyBoundedMap`: linear maps that send bounded sets to bounded sets.
-/

open Filter Topology

universe u v w

variable {V : Type u} {ι : Type v} {W : Type w} {κ : Type*}

/-- The functionals `φ i` are all bounded on the set `B`: it is **bounded** for the bornology
that they define.

See more: standard notion (Kriegl and Michor, The convenient setting of global analysis, 2.11: scalarly bounded sets) -/
def IsScalarlyBounded (φ : ι → V → ℝ) (B : Set V) : Prop :=
  ∀ i, ∃ C : ℝ, ∀ x ∈ B, |φ i x| ≤ C

/-- `S ⊆ V` with the family of functionals `φ` is a **convenient vector space**: a real subspace
on which every `φ i` is linear, on which the family separates points, and which is Mackey
complete, that is every sequence whose differences `x j - x k` lie in `t j k • B`, for `t → 0`
and `B` bounded under the family, converges in `S` under every `φ i`.

See more: standard notion (Kriegl and Michor, The convenient setting of global analysis, 2.2 and 2.14)
Convention: the locally convex topology is the weak one of the family, which has the bounded sets of every topology with that dual, so the same smooth curves and the same differentiable vector space. -/
structure IsConvenientOn [AddCommGroup V] [Module ℝ V] (φ : ι → V → ℝ) (S : Set V) : Prop where
  /-- Zero lies in the space. -/
  zero_mem : 0 ∈ S
  /-- Closed under sums. -/
  add_mem : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S
  /-- Closed under scalars. -/
  smul_mem : ∀ (c : ℝ), ∀ x ∈ S, c • x ∈ S
  /-- The functionals are additive. -/
  map_add : ∀ i, ∀ x ∈ S, ∀ y ∈ S, φ i (x + y) = φ i x + φ i y
  /-- The functionals commute with scalars. -/
  map_smul : ∀ i (c : ℝ), ∀ x ∈ S, φ i (c • x) = c * φ i x
  /-- The functionals separate points. -/
  eq_zero : ∀ x ∈ S, (∀ i, φ i x = 0) → x = 0
  /-- Mackey Cauchy sequences converge. -/
  exists_tendsto : ∀ (x : ℕ → V) (t : ℕ → ℕ → ℝ) (B : Set V), (∀ j, x j ∈ S) → B ⊆ S →
    IsScalarlyBounded φ B → Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0) →
      (∀ j k, ∃ b ∈ B, x j - x k = t j k • b) →
        ∃ a ∈ S, ∀ i, Tendsto (fun j => φ i (x j)) atTop (𝓝 (φ i a))

/-- `f` sends the sets in `S` that are bounded under `φ` to sets bounded under `ψ`: the bornological
condition by which Kriegl and Michor characterise the smooth linear maps.

See more: standard notion (Kriegl and Michor, The convenient setting of global analysis, 2.11) -/
def IsScalarlyBoundedMap (φ : ι → V → ℝ) (ψ : κ → W → ℝ) (S : Set V) (f : V → W) : Prop :=
  ∀ B ⊆ S, IsScalarlyBounded φ B → IsScalarlyBounded ψ (f '' B)
