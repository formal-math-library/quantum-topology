/-
Neumann–Zagier data and the perturbative series attached to them.
-/
import Canon.KnotResurgence.GluingRows
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Neumann–Zagier data and their perturbative series

An ideally triangulated one-cusped 3-manifold with a solution `z` of its gluing equations gives an
enhanced Neumann–Zagier datum `(z, A, B, f)`.  Dimofte and Garoufalidis attach to it a one-loop
invariant and a formal power series, defined by formal Gaussian integration.  The relation between
a datum and a given triangulation and loop is in `Canon.KnotResurgence.TriangulationDatum`.

## Main definitions

* `NeumannZagierDatum ι`: the enhanced datum, with tetrahedra indexed by `ι`.
* `NeumannZagierDatum.oneLoop`: the one-loop invariant `τ`.
* `NeumannZagierDatum.perturbativeSeries`: the series `A(ħ) = 1 + A₁ ħ + A₂ ħ² + ⋯`.
-/

noncomputable section

open Finset
open scoped Nat

namespace Complex

/-- The polylogarithm `Li₋ₙ(x)` of non-positive integral order as a rational function: the sum
over `k ≤ n` of `k! S(n + 1, k + 1) (x / (1 - x))^(k + 1)`, where `S` is the Stirling number of
the second kind.  Inside the unit disc it is the sum of `mⁿ xᵐ` over `m ≥ 1`. -/
def negPolylog (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1),
    (k ! : ℂ) * (Nat.stirlingSecond (n + 1) (k + 1) : ℂ) * (x / (1 - x)) ^ (k + 1)

end Complex

namespace MvPolynomial

variable {ι : Type*} [Fintype ι] {R : Type*} [Field R]

/-- The formal Gaussian average of a polynomial for the covariance `P`: the sum over `j` of
`(Lʲ p)(0) / (2ʲ j!)`, where `L = ∑ Pₐᵦ ∂ₐ ∂ᵦ`.  Only `2 j ≤ deg p` contributes. -/
def gaussianAverage (P : Matrix ι ι R) (p : MvPolynomial ι R) : R :=
  ∑ j ∈ range (p.totalDegree + 1),
    constantCoeff ((fun q => ∑ a, ∑ b, C (P a b) * pderiv a (pderiv b q))^[j] p) /
      ((2 : R) ^ j * (j ! : R))

end MvPolynomial

/-- An **enhanced Neumann–Zagier datum** `(z, A, B, f)` of an ideal triangulation, with tetrahedra
indexed by `ι`.  By `NeumannZagierDatum.exists_iff` the data are exactly the tuples made of the
matrices of a one-cusped oriented ideal triangulation with a peripheral simple closed curve, shapes
other than `0` and `1` that solve the gluing equations of all its edges and the equation of the
curve, and a combinatorial flattening along the curve.  The matrices `A`, `B` and the vector `ν`
(`η` in Dimofte–Garoufalidis) are read off from some one-cusped oriented ideal triangulation, a quad
type for each tetrahedron, an omitted edge and a peripheral simple closed curve; `z` solves its
gluing equations `∏ⱼ zⱼ^(A i j) (1 - 1/zⱼ)^(B i j) = (-1)^(ν i)`; the combinatorial flattening is a
pair of integer vectors with `A f + B f'' = ν`.  That a given triangulation and curve yield a given
datum is `TuraevViro.GluedTetrahedra.IsNeumannZagierDatum`.

Convention: the datum is the tuple, its triangulation and choices existential, tied to a given one by `IsNeumannZagierDatum`; `ν` is `η`, `f' = 1 - f - f''`; `z` is any non-degenerate solution, as in DG §4, so regularity is not asked; symplecticity is a theorem; the curve need not be a meridian. 

The symplectic property of `(A B)`, a theorem of Neumann and Zagier, is no part of the datum but
proved: `A` and `B` are the upper half of a symplectic matrix
(`TuraevViro.IsAttachedToTriangulation.exists_fromBlocks_mem_symplecticGroup`), so `A Bᵀ` is
symmetric (`NeumannZagierDatum.mul_transpose_eq`) and the rows of `(A B)` are independent
(`NeumannZagierDatum.full_rank`).

See more: dimofte-garoufalidis-quantum-content-gluing p.4 ; dimofte-garoufalidis-quantum-content-gluing p.11 ; ggm-resurgent-structure-quantum p.5
See more: dimofte-garoufalidis-quantum-content-gluing p.10 -/
structure NeumannZagierDatum (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The exponents of the shapes `z`. -/
  A : Matrix ι ι ℤ
  /-- The exponents of `z'' = 1 - 1/z`. -/
  B : Matrix ι ι ℤ
  /-- The right-hand sides `η`, in units of `π i`. -/
  ν : ι → ℤ
  /-- The shapes. -/
  z : ι → ℂ
  /-- The flattening at the edges with parameter `z`. -/
  f : ι → ℤ
  /-- The flattening at the edges with parameter `z''`. -/
  f'' : ι → ℤ
  /-- The matrices are those of a one-cusped ideal triangulation, an edge and a peripheral
  simple closed curve. -/
  attached : TuraevViro.IsAttachedToTriangulation A B ν
  /-- No shape is degenerate. -/
  z_ne : ∀ i, z i ≠ 0 ∧ z i ≠ 1
  /-- The shapes solve the equations. -/
  equation : ∀ i, (∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : ℂ) ^ ν i
  /-- The flattening condition. -/
  flattening : A.mulVec f + B.mulVec f'' = ν

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The **one-loop invariant** `τ` of an enhanced Neumann–Zagier datum:
`det (A diag z'' + B diag z⁻¹) ∏ⱼ zⱼ^(f''ⱼ) (z''ⱼ)^(-fⱼ) / 2`, with `z'' = 1 - 1/z`.
Garoufalidis, Gu and Mariño normalise their series by square roots of `1 / δ` for `δ = 2 τ`.  If `B`
is invertible, it comes from formal Gaussian integration: the product of `2 τ` and an exponential is
`± det B` times the determinant of the Hessian at the critical point
(`NeumannZagierDatum.exp_mul_oneLoop`).  At the shapes of the complete hyperbolic structure it is
the adjoint torsion of the manifold at the peripheral curve of the datum, up to sign
(`NeumannZagierDatum.isAdjointTorsion_iff_oneLoop`); so the omitted edge, the order of the equations
and the flattening do not matter (`NeumannZagierDatum.oneLoop_eq_or_eq_neg`), nor do the quad types
(`Supplements.NeumannZagierDatum.oneLoop_withQuadTypes`).

See more: dimofte-garoufalidis-quantum-content-gluing p.4
Convention: the source's invariant is defined up to sign only; this is the representative with the sign `+`.  For the figure-eight knot it is `± √-3 / 2`. -/
def oneLoop : ℂ :=
  (D.A.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => 1 - 1 / D.z j) +
      D.B.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => (D.z j)⁻¹)).det *
    (∏ j, D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) / 2

/-- The quadratic form `B⁻¹ A` of a Neumann–Zagier datum. -/
def quadraticMatrix : Matrix ι ι ℂ :=
  (D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ)

/-- The covariance of the formal Gaussian integral: the inverse of
`-B⁻¹ A + diag (1 / (1 - z))`. -/
def propagator : Matrix ι ι ℂ :=
  (-D.quadraticMatrix + Matrix.diagonal (fun j => 1 / (1 - D.z j)))⁻¹

/-- The exponent of the formal Gaussian integral as a series in `t = ħ^(1/2)` over the polynomials
in the integration variables `x`.  Its coefficient of `tᵐ`, for `m ≥ 1`, is the sum of
`Bₙ (-xᵢ)ᵏ / (n! k!) Li_(2-n-k)(1/zᵢ)` over the tetrahedra `i` and the `n`, `k` with
`2 n + k = m + 2`, with `B₁ = 1/2`, increased by `-(B⁻¹ν) · x / 2` for `m = 1` and by
`fᵀ B⁻¹ A f / 8` for `m = 2`. -/
def exponentSeries : PowerSeries (MvPolynomial ι ℂ) :=
  PowerSeries.mk fun m => if m = 0 then 0 else
    (∑ i, ∑ n ∈ range ((m + 2) / 2 + 1),
      MvPolynomial.C ((bernoulli' n : ℂ) / ((n ! : ℂ) * ((m + 2 - 2 * n) ! : ℂ)) *
          Complex.negPolylog (n + (m + 2 - 2 * n) - 2) (1 / D.z i)) *
        (-MvPolynomial.X i) ^ (m + 2 - 2 * n)) +
    (if m = 1 then ∑ i, MvPolynomial.C
        (-(((D.B.map (Int.cast : ℤ → ℂ))⁻¹).mulVec fun j => (D.ν j : ℂ)) i / 2) *
          MvPolynomial.X i else 0) +
    (if m = 2 then MvPolynomial.C
        ((∑ i, ∑ j, (D.f i : ℂ) * D.quadraticMatrix i j * (D.f j : ℂ)) / 8) else 0)

/-- The **perturbative series** `1 + A₁ ħ + A₂ ħ² + ⋯ = exp (∑ Sₙ ħ^(n-1))` of
Dimofte–Garoufalidis: the formal Gaussian average of the exponential of the exponent series, for
the covariance `(-B⁻¹ A + diag (1/(1 - z)))⁻¹`.  It is the quotient of the integrals of
`exp (-½ xᵀHx) f(x)` and `exp (-½ xᵀHx)` over each real subspace on which the real part of `xᵀHx` is
positive definite, and the odd powers of `ħ^(1/2)` average to zero
(`NeumannZagierDatum.coeff_perturbativeSeries_eq_average`).  It does not depend on the order of the
rows (`Supplements.NeumannZagierDatum.perturbativeSeries_permuteRows`).

See more: dimofte-garoufalidis-quantum-content-gluing p.6
Convention: in the source's variable `ħ`.  The source's domain is `det B ≠ 0` and `τ ≠ 0`, where the covariance exists; outside it the inverse of a singular matrix is read as `0`, and users assume `det B ≠ 0`. -/
def perturbativeSeries : PowerSeries ℂ :=
  PowerSeries.mk fun k => MvPolynomial.gaussianAverage D.propagator
    (PowerSeries.coeff (2 * k) ((PowerSeries.exp ℚ).subst D.exponentSeries))

end NeumannZagierDatum

end
