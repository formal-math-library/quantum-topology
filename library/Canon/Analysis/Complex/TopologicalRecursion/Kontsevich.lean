import Canon.Probability.RandomMatrix.ExternalField.TopologicalRecursion
import Canon.Published3.Algebra.FormalGaussianIntegral
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Kontsevich integral

The Kontsevich integral is the integral of `e^{-N Tr(M³/3 - M Λ̂)}` over Hermitian `N × N` matrices
`M`, with the external field `Λ̂ = Λ² + t₁`, `t₁ = (1/N) Tr Λ⁻¹`. As an integral over all Hermitian
matrices it diverges, because `Tr M³` is not bounded below. What is meant is the formal integral,
the expansion around the saddle point `M = Λ`: a power series whose coefficients are Gaussian
integrals.

## Main definitions

* `ComplementaryLemmas.CubicMatrixModel`: the formal matrix model with cubic potential in an external
  field, with its partition function and its expectations.
* `RandomMatrix.kontsevichModel`: the Kontsevich integral.
* `RandomMatrix.kontsevichClassicalCurve`, `RandomMatrix.kontsevichParametrization`: its classical
  spectral curve.
-/

noncomputable section

open Polynomial Finset
open scoped Kronecker

namespace ComplementaryLemmas

open RandomMatrix

/-- The formal matrix model `∫ dM e^{-(N/T) Tr(M³/3 - M (Λ² + T t))}` over Hermitian `N × N`
matrices, expanded around the saddle point `M = Λ`. Its data are the Hermitian matrix `Λ` and the
real number `t`; at `T = 1` the external field is `Λ² + t`.

For `M = Λ + √T A` the exponent is a constant plus `-N Tr(Λ A²) - √T N Tr(A³/3 - t A)`, so the
integral is a power series in `T` whose coefficients are Gaussian integrals (`formalIntegral`). This
needs the quadratic form `Tr(Λ A²)` to be non-degenerate: no two eigenvalues of `Λ`, equal or not,
add up to zero. -/
structure CubicMatrixModel (N : ℕ) where
  /-- The saddle point `Λ`. -/
  saddle : Matrix (Fin N) (Fin N) ℂ
  /-- `Λ` is Hermitian. -/
  saddle_isHermitian : saddle.IsHermitian
  /-- The quadratic form `Tr(Λ A²)` is non-degenerate. -/
  nondegenerate : ∀ A : Matrix (Fin N) (Fin N) ℂ, saddle * A + A * saddle = 0 → A = 0
  /-- The number `t`. -/
  shift : ℝ

namespace CubicMatrixModel

variable {N : ℕ} (m : CubicMatrixModel N)

/-- The external field `Λ² + t`. -/
def source : Matrix (Fin N) (Fin N) ℂ :=
  m.saddle ^ 2 + (m.shift : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)

/-- `(S(y) - S(Λ̂))/(y - Λ̂)` for the minimal polynomial `S` of the external field `Λ̂`. -/
def sourceQuotient (y : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  divDiff (minpoly ℂ m.source) m.source y

/-- The propagator `⟨A_ab A_cd⟩` of the Gaussian integral with weight `e^{-N Tr(Λ A²)}`: the entry
at `(a, b)`, `(d, c)` of `1/N` times the inverse of the map `A ↦ Λ A + A Λ`. -/
def propagator : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (N : ℂ)⁻¹ • (m.saddle ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) +
    (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ m.saddle.transpose)⁻¹.submatrix id Prod.swap

/-- The interaction `-N Tr(A³/3 - t A)`, a polynomial in the entries of `A`. -/
def interaction : MvPolynomial (Fin N × Fin N) ℂ :=
  (-N : ℂ) • ((3⁻¹ : ℂ) • Matrix.mvPolynomialX (Fin N) (Fin N) ℂ ^ 3 -
    (m.shift : ℂ) • Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).trace

/-- The formal integral of an observable `f`, a power series in the entries of `M - Λ = √T A`,
divided by the Gaussian part `∫ e^{-N Tr(Λ A²)}` of the integral and by the value of the integrand
at `M = Λ`. It is the Gaussian average of `f e^{-√T N Tr(A³/3 - t A)}`, a power series in `T`: the
coefficient of `T ^ k` is the sum, over `l`, of the averages of the part of degree `2 k - l` of `f`
with `l` factors `-N Tr(A³/3 - t A)`, divided by `l!`. -/
def formalIntegral (f : MvPowerSeries (Fin N × Fin N) ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∑ l ∈ range (2 * k + 1), (l.factorial : ℂ)⁻¹ *
    Published3.formalGaussianIntegral m.propagator (m.interaction ^ l *
      MvPolynomial.homogeneousComponent (2 * k - l) (f.truncTotal (2 * k + 1)))

/-- The partition function, divided by its Gaussian part and by the value of the integrand at the
saddle point. -/
def partitionFunction : PowerSeries ℂ := m.formalIntegral 1

/-- The expectation `⟨f⟩` of an observable `f`, a power series in the entries of `M - Λ`. -/
def expectation (f : MvPowerSeries (Fin N × Fin N) ℂ) : PowerSeries ℂ :=
  m.formalIntegral f * m.partitionFunction⁻¹

end CubicMatrixModel

end ComplementaryLemmas

namespace RandomMatrix

variable {N : ℕ}

/-- The number `t₁ = (1/N) Tr Λ⁻¹`, which is real for a Hermitian matrix `Λ`. -/
def kontsevichShift (Λ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ((N : ℂ)⁻¹ * (Λ⁻¹).trace).re

/-- The Kontsevich integral `∫ dM e^{-N Tr(M³/3 - M (Λ² + t₁))}`, `t₁ = (1/N) Tr Λ⁻¹`, of a
Hermitian matrix `Λ`: the formal integral, expanded around the saddle point `M = Λ`. Its terms are
ordered by the powers of `T`; the coefficient of `T ^ k` has degree `-3 k` in `Λ`.
See more: eynard-orantin-topological-recursion, §10.4, Eq. (10-70). -/
def kontsevichModel (Λ : Matrix (Fin N) (Fin N) ℂ) (hΛ : Λ.IsHermitian)
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, Λ * A + A * Λ = 0 → A = 0) :
    ComplementaryLemmas.CubicMatrixModel N where
  saddle := Λ
  saddle_isHermitian := hΛ
  nondegenerate := h
  shift := kontsevichShift Λ

/-- The function `E(x, y) = (x² - y) S(y) - x (1/N) Tr (S(y) - S(Λ̂))/(y - Λ̂) - S₂(y)`, with `S`
the minimal polynomial of the external field `Λ̂` and `S₂` of lower degree than `S`.
See more: eynard-orantin-topological-recursion, §10.4, Eq. (10-71). -/
def kontsevichSpectralPolynomial (Λ : Matrix (Fin N) (Fin N) ℂ) (hΛ : Λ.IsHermitian)
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, Λ * A + A * Λ = 0 → A = 0)
    (S₂ : degreeLT ℂ (minpoly ℂ (kontsevichModel Λ hΛ h).source).natDegree) (x y : ℂ) : ℂ :=
  (x ^ 2 - y) * (minpoly ℂ (kontsevichModel Λ hΛ h).source).eval y -
    x * ((N : ℂ)⁻¹ * ((kontsevichModel Λ hΛ h).sourceQuotient y).trace) - (S₂ : ℂ[X]).eval y

/-- The classical spectral curve `E(x, y) = 0` of the Kontsevich integral.
See more: eynard-orantin-topological-recursion, §10.4, Eq. (10-71). -/
def kontsevichClassicalCurve (Λ : Matrix (Fin N) (Fin N) ℂ) (hΛ : Λ.IsHermitian)
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, Λ * A + A * Λ = 0 → A = 0)
    (S₂ : degreeLT ℂ (minpoly ℂ (kontsevichModel Λ hΛ h).source).natDegree) : Set (ℂ × ℂ) :=
  {p | kontsevichSpectralPolynomial Λ hΛ h S₂ p.1 p.2 = 0}

/-- The rational parametrisation of the curve, `x(z) = z + (1/2N) Tr 1/((z - Λ) Λ)` and
`y(z) = z² + t₁`.
See more: eynard-orantin-topological-recursion, §10.4, Eq. (10-72). -/
def kontsevichParametrization (Λ : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ℂ × ℂ :=
  (z + (2 * N : ℂ)⁻¹ * ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - Λ)⁻¹ * Λ⁻¹).trace,
    z ^ 2 + kontsevichShift Λ)

end RandomMatrix
