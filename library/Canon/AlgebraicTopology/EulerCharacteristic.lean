import Canon.AlgebraicTopology.BettiNumber
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Euler characteristic of a topological space

The Euler characteristic `χ(X)` of a topological space `X` is the alternating sum of its Betti
numbers, the ranks of its singular homology groups with integer coefficients.

## Main definition

* `AlgebraicTopology.eulerCharacteristic X`: the integer `χ(X) = ∑ₙ (-1)ⁿ bₙ(X)`.
-/

universe u

namespace AlgebraicTopology

/-- The **Euler characteristic** `χ(X)` of a topological space `X`: the alternating sum
`∑ₙ (-1)ⁿ bₙ(X) = b₀(X) - b₁(X) + b₂(X) - ⋯` of the ranks `bₙ(X) = rank Hₙ(X; ℤ)` of the
homology groups of `X`, its Betti numbers, where `Hₙ` is singular homology with integer
coefficients.  The rank of `Hₙ(X; ℤ)` is the dimension of `Hₙ(X; ℤ) ⊗ ℚ`, so this is also the
alternating sum of the dimensions of the rational homology groups.

See more: standard textbooks
See more: bar-natan-tangles-cobordisms p.2
Convention: alternating sum of the integral ranks, as in both passages; a field gives the same in characteristic 0, and in any on finite CW complexes; singular homology; defaults: an infinite rank counts 0 (`Cardinal.toNat`), and χ(X) = 0 when infinitely many Betti numbers are non-zero. -/
noncomputable def eulerCharacteristic (X : Type u) [TopologicalSpace X] : ℤ :=
  ∑ᶠ n : ℕ, (-1) ^ n * ((bettiNumber n X).toNat : ℤ)

end AlgebraicTopology
