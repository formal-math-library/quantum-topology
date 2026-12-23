/-
The grading of the tensor powers of the algebra attached to an unmarked circle.
-/
import Canon.KhovanovRozansky.CohomologyRing
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The grading of the tensor powers of `A = ℚ[X]/(Xⁿ)`

Khovanov and Rozansky shift the grading of the algebra `A = ℚ[X]/(Xⁿ)` down by `n - 1`, so that
`Xⁱ` has degree `2 i + 1 - n`: the degrees `0, 2, …, 2 n - 2` of the cohomology of the projective
space become `1 - n, 3 - n, …, n - 1`.  A tensor product of graded spaces is graded by the sum of
the degrees.

## Main definitions

* `KhovanovRozansky.CohomologyRing.tensorPowerHomogeneousSubmodule n k j`: the part of degree
  `j` of the `k`-th tensor power of `A`.
-/

open scoped TensorProduct

namespace KhovanovRozansky

namespace CohomologyRing

open Polynomial

/-- The part of degree `j` of the `k`-th tensor power of the graded algebra `A = ℚ[X]/(Xⁿ)`: the
span of the tensors `x₁ ⊗ ⋯ ⊗ x_k` of homogeneous elements whose degrees add up to `j`.  The
algebra is graded as in the source, with the grading of the cohomology of the projective space
shifted down by `n - 1`: an element of the part `(CohomologyRing n).2.1.1 d` of degree `d` counts
with the degree `d - (n - 1)`, so that `Xⁱ` has degree `2 i + 1 - n`, and a tensor of homogeneous
elements has the sum of their degrees.  For `k = 1` these are the homogeneous parts of `A`
itself, shifted.

See more: khovanov-rozansky-matrix-factorizations-i p.46
Convention: the source grades `A`; a tensor power is graded, as usual, by the sum of the degrees of its factors, and `k = 1` gives the grading of `A` back. -/
noncomputable def tensorPowerHomogeneousSubmodule (n k : ℕ) (j : ℤ) :
    Submodule ℚ (⨂[ℚ]^k (AdjoinRoot (X ^ n : ℚ[X]))) :=
  Submodule.span ℚ {t | ∃ (d : Fin k → ℤ) (x : Fin k → AdjoinRoot (X ^ n : ℚ[X])),
    (∀ i, x i ∈ (CohomologyRing n).2.1.1 (d i)) ∧ ∑ i, (d i - (n - 1)) = j ∧
    t = PiTensorProduct.tprod ℚ x}

end CohomologyRing

end KhovanovRozansky
