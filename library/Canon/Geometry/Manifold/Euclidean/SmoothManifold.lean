/-
Smooth manifolds as subsets of a product of copies of the real line.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Topology.Homeomorph.Defs

/-!
# Smooth manifolds in a product of lines

A subset `M` of the space `ℝ^A` of all real functions on an index set `A`, with the product
topology, is a smooth manifold of dimension `n` when it is covered by local parametrizations:
smooth maps from open subsets of `ℝⁿ` onto open subsets of `M` that are homeomorphisms and whose
partial derivatives are linearly independent at every point.

## Main definitions

* `Set.IsSmoothManifold M n`: the subset `M` of `ℝ^A` is a smooth manifold of dimension `n`.

The tests compare it with `CoordinateSpace.IsSmoothManifold`, which packs a local parametrization
into a structure, and treat the circle, a half-line, a cusp and the union of the two axes of the
plane.
-/

open scoped ContDiff

/-- A subset `M` of the product space `ℝ^A` of all functions `A → ℝ`, with the subspace topology,
is a *smooth manifold of dimension* `n`, for an integer `n > 0`, if every point `x` of `M` has a
local parametrization `(U, V, h)`: an open subset `U` of `ℝⁿ`, an open subset `V` of `M` that
contains `x`, and a map `h` on `U` such that

* each coordinate function `u ↦ h u a`, for `a` in `A`, is smooth on `U`;
* `h` is a homeomorphism from `U` onto `V`;
* at every point `u` of `U` the partial derivatives `∂h/∂u₁ (u)`, …, `∂h/∂uₙ (u)`, which are
  vectors of `ℝ^A`, are linearly independent; that is, the matrix of partial derivatives has
  rank `n`.

The map `h` is a function on all of `ℝⁿ` of which only the values on `U` matter, and the
homeomorphism is a map `e` from `U` to `V` with `e u = h u`.

See more: milne-intro-shimura-varieties p.5 -/
def Set.IsSmoothManifold {A : Type*} (M : Set (A → ℝ)) (n : ℕ) : Prop :=
  0 < n ∧ ∀ x : M, ∃ (U : Set (Fin n → ℝ)) (V : Set M) (h : (Fin n → ℝ) → A → ℝ),
    IsOpen U ∧ IsOpen V ∧ x ∈ V ∧
    (∀ a : A, ContDiffOn ℝ ∞ (fun u => h u a) U) ∧
    (∃ e : U ≃ₜ V, ∀ u : U, ((e u : M) : A → ℝ) = h u) ∧
    ∀ u ∈ U, LinearIndependent ℝ fun j : Fin n => fun a : A =>
      fderiv ℝ (fun w => h w a) u (Pi.single j 1)
