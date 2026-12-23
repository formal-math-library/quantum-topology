import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Casimir element of `U(gl_2)`

The Lie algebra `gl_2` is the Lie algebra of complex `2 × 2` matrices, with the commutator as
bracket (`LieRing.ofAssociativeRing`).  Its subalgebra `sl_2` of matrices of trace zero has the basis

`X₀ = [[0, i], [-i, 0]]`, `X₊ = (1/2) [[1, -i], [-i, -1]]`, `X₋ = (1/2) [[1, i], [i, -1]]`,

with `[X₀, X₊] = 2 X₊`, `[X₀, X₋] = -2 X₋` and `[X₊, X₋] = X₀`.  The Casimir element is the
element `(1/4) X₀ X₀ + (1/2) X₊ X₋ + (1/2) X₋ X₊` of the universal enveloping algebra of `gl_2`.

## Main definitions

* `LieAlgebra.GLTwo.casimir`: the Casimir element of `U(gl_2)`.
-/

namespace LieAlgebra

namespace GLTwo

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix `X₀ = [[0, i], [-i, 0]]` of `sl_2`. -/
def xZero : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; -Complex.I, 0]

/-- The matrix `X₊ = (1/2) [[1, -i], [-i, -1]]` of `sl_2`. -/
noncomputable def xPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1, -Complex.I; -Complex.I, -1]

/-- The matrix `X₋ = (1/2) [[1, i], [i, -1]]` of `sl_2`. -/
noncomputable def xMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1, Complex.I; Complex.I, -1]

/-- The Casimir element `C = (1/4) X₀ X₀ + (1/2) X₊ X₋ + (1/2) X₋ X₊` of the universal enveloping
algebra `U(gl_2)` of the Lie algebra `gl_2` of complex `2 × 2` matrices.  Here
`X₀ = [[0, i], [-i, 0]]`, `X₊ = (1/2) [[1, -i], [-i, -1]]` and `X₋ = (1/2) [[1, i], [i, -1]]`
are matrices of trace zero, written row by row, and the products are taken in `U(gl_2)`, where
a matrix stands for its image under the canonical map from `gl_2`.

See more: standard textbooks -/
noncomputable def casimir : UniversalEnvelopingAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  (1 / 4 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ xZero * UniversalEnvelopingAlgebra.ι ℂ xZero) +
    (1 / 2 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ xPlus * UniversalEnvelopingAlgebra.ι ℂ xMinus) +
    (1 / 2 : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ xMinus * UniversalEnvelopingAlgebra.ι ℂ xPlus)

end GLTwo

end LieAlgebra
