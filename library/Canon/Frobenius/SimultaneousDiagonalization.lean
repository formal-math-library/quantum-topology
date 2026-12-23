import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Simultaneous diagonalization of the structure-constant matrices

Let `H` be a finite-dimensional commutative complex algebra with a basis `φ` and a metric `g`.
The structure constants `c i j k` are the coordinates of the products `φ i * φ j`, and the
matrices `C j` with entries `c i j k` commute. A simultaneous diagonalization of them is an
invertible matrix `S` with `S * Sᵀ` the matrix of the metric, together with the eigenvalues.

## Main definitions

* `Module.Basis.SimultaneousDiagonalization φ g`: the simultaneous diagonalizations of the
  structure-constant matrices of the basis `φ` that are orthogonal for the metric `g`.
-/

namespace Module.Basis

open Matrix

/-- A simultaneous diagonalization of the structure-constant matrices of a finite-dimensional
commutative complex algebra `H` with basis `φ` and metric `g`: an invertible matrix `S` such that
`S * Sᵀ` is the matrix of `g` in the basis `φ`, and complex numbers `eigenvalue n j` such that
the structure constant `c i j k`, the coordinate of `φ i * φ j` at `φ k`, is the sum over `n` of
`S i n * eigenvalue n j * S⁻¹ n k`.

See more: moore-segal-dbranes-ktheory-2d-tft p.25
See more: rowell-wang-math-tqc p.13
See more: rowell-stong-wang-classification-mtc p.6
Convention: `eigenvalue n j` is the eigenvalue `λ_j^(n)`: for fixed `n`, the function
`eigenvalue n` is a character of `H`. The metric is any bilinear form on `H`; a metric with a
simultaneous diagonalization is symmetric, nondegenerate and invariant under multiplication. -/
structure SimultaneousDiagonalization {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing H] [Algebra ℂ H] (φ : Module.Basis ι ℂ H) (g : LinearMap.BilinForm ℂ H) where
  /-- The diagonalizing matrix. -/
  S : Matrix ι ι ℂ
  /-- The eigenvalues. -/
  eigenvalue : ι → ι → ℂ
  /-- The diagonalizing matrix is invertible. -/
  isUnit_det : IsUnit S.det
  /-- The diagonalizing matrix is orthogonal for the metric. -/
  mul_transpose : S * Sᵀ = LinearMap.BilinForm.toMatrix φ g
  /-- The structure-constant matrices are conjugated to diagonal matrices. -/
  repr_mul : ∀ i j k, φ.repr (φ i * φ j) k = ∑ n, S i n * eigenvalue n j * S⁻¹ n k

end Module.Basis
