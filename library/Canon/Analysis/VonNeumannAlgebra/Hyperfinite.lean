import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Algebra.Star.NonUnitalSubalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Hyperfinite von Neumann algebras

A von Neumann algebra `M` of operators on a complex Hilbert space `H` is hyperfinite when some
increasing sequence of finite-dimensional `*`-algebras of operators on `H` has a union whose
closure in the weak operator topology is `M`.

## Main definition

* `VonNeumannAlgebra.IsHyperfinite M`: the predicate, for `M : VonNeumannAlgebra H`.

The algebras of the sequence are `NonUnitalStarSubalgebra`s: nothing asks them to contain the
identity operator of `H`. The weak operator topology lives on Mathlib's copy `H →WOT[ℂ] H` of
the bounded operators, so both sides are transported there by `ContinuousLinearMapWOT.ofCLM`.
The tests compare this predicate with `VonNeumannAlgebra.IsHyperfiniteB`, which asks for unital
algebras.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra `M` on the complex Hilbert space `H` is *hyperfinite* when there is a
sequence `A 0 ≤ A 1 ≤ A 2 ≤ ⋯` of finite-dimensional subspaces of the bounded operators on `H`,
each closed under products and adjoints, such that `M` is the closure of `⋃ n, A n` for the weak
operator topology.

Convention: the sequence is indexed by `ℕ` and increasing means `A m ≤ A n` for `m ≤ n`, equality allowed.

See more: standard textbooks -/
def IsHyperfinite (M : VonNeumannAlgebra H) : Prop :=
  ∃ A : ℕ → NonUnitalStarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧
    (∀ n, FiniteDimensional ℂ (A n)) ∧
    ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)))

end VonNeumannAlgebra
