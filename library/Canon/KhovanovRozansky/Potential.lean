import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The polynomials of the Khovanov–Rozansky factorizations

The factorizations that Khovanov and Rozansky attach to the arcs, the wide edges and the crossings
of a marked diagram are written with a few polynomials in the variables at the marks: the quotient
`π` of an arc, the polynomial `g` that expresses a power sum of two variables through their sum
and product, and the two quotients `u₁`, `u₂` of a wide edge.  From these the matrices of the two
resolutions of a crossing and of the maps `χ₀`, `χ₁` between them are built.

Everything here is a polynomial expression with integer coefficients in its arguments, so it is
defined for elements of an arbitrary commutative ring and commutes with ring homomorphisms; the
factorizations use it for variables of a polynomial ring over `ℚ`.

## Main definitions

* `KhovanovRozansky.arcPoly`: `π(x, y) = (xⁿ⁺¹ - yⁿ⁺¹) / (x - y)`.
* `KhovanovRozansky.powerSumPoly`: `g`, with `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`.
* `KhovanovRozansky.wideEdgeU₁`, `KhovanovRozansky.wideEdgeU₂`: the quotients `u₁`, `u₂`.
* `KhovanovRozansky.resolutionZeroMatrices`, `KhovanovRozansky.resolutionOneMatrices`: the
  matrices of the two resolutions of a crossing.
* `KhovanovRozansky.chiZeroMatrices`, `KhovanovRozansky.chiOneMatrices`: the matrices of the
  maps `χ₀` and `χ₁`.
-/

namespace KhovanovRozansky

variable {A : Type*} [CommRing A]

/-- The polynomial `π(x, y) = ∑_{k=0}^{n} xᵏ yⁿ⁻ᵏ`, the quotient of `xⁿ⁺¹ - yⁿ⁺¹` by `x - y`.
For an arc of a marked diagram bounded by the marks `i` and `j` it is taken at the variables
`xᵢ`, `xⱼ` and written `π_{ij}`. -/
def arcPoly (n : ℕ) (x y : A) : A :=
  ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)

/-- The polynomial `g` in two variables that writes the power sum `xⁿ⁺¹ + yⁿ⁺¹` through the sum and
the product of `x` and `y`: `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`.  It is the Dickson polynomial of the
first kind of degree `n + 1` with parameter `s₂`, taken at `s₁`. -/
noncomputable def powerSumPoly (n : ℕ) (s₁ s₂ : A) : A :=
  (Polynomial.dickson 1 s₂ (n + 1)).eval s₁

/-- The polynomial `u₁(x₁, x₂, x₃, x₄)` of a wide edge: the quotient of
`g(x₁ + x₂, x₁ x₂) - g(x₃ + x₄, x₁ x₂)` by `x₁ + x₂ - x₃ - x₄`.  The quotient is formed for the
polynomial `g(T, x₁ x₂)` in one variable `T`, as the polynomial expression in the two places
`x₁ + x₂` and `x₃ + x₄` that Mathlib calls `Polynomial.evalSubFactor`. -/
noncomputable def wideEdgeU₁ (n : ℕ) (x₁ x₂ x₃ x₄ : A) : A :=
  (Polynomial.evalSubFactor (powerSumPoly n Polynomial.X (Polynomial.C (x₁ * x₂)))
    (x₁ + x₂) (x₃ + x₄)).val

/-- The polynomial `u₂(x₁, x₂, x₃, x₄)` of a wide edge: the quotient of
`g(x₃ + x₄, x₁ x₂) - g(x₃ + x₄, x₃ x₄)` by `x₁ x₂ - x₃ x₄`.  The quotient is formed for the
polynomial `g(x₃ + x₄, T)` in one variable `T`, at the two places `x₁ x₂` and `x₃ x₄`. -/
noncomputable def wideEdgeU₂ (n : ℕ) (x₁ x₂ x₃ x₄ : A) : A :=
  (Polynomial.evalSubFactor (powerSumPoly n (Polynomial.C (x₃ + x₄)) Polynomial.X)
    (x₁ * x₂) (x₃ * x₄)).val

/-- The quotient of `u₁ + x₁ u₂ - π(x₂, x₃)` by `x₁ - x₄` that enters the maps `χ₀` and `χ₁`.  The
numerator is a polynomial in `x₁` that vanishes at `x₁ = x₄`, and the quotient is formed for this
polynomial, at the two places `x₁` and `x₄`. -/
noncomputable def crossingQuot (n : ℕ) (x₁ x₂ x₃ x₄ : A) : A :=
  (Polynomial.evalSubFactor
    (wideEdgeU₁ n Polynomial.X (Polynomial.C x₂) (Polynomial.C x₃) (Polynomial.C x₄)
      + Polynomial.X
        * wideEdgeU₂ n Polynomial.X (Polynomial.C x₂) (Polynomial.C x₃) (Polynomial.C x₄)
      - Polynomial.C (arcPoly n x₂ x₃)) x₁ x₄).val

/-- The pair of matrices `(P₀, P₁)` of the factorization of the oriented resolution `Γ⁰` of a
crossing with marks `x₁`, `x₂` on the outgoing and `x₃`, `x₄` on the incoming strands: the tensor
product of the factorizations of the arcs from `x₄` to `x₁` and from `x₃` to `x₂`, written in the
basis `1, ab` of the even part and `a, b` of the odd part, where `a` and `b` label the two arcs.
The first matrix maps the even part to the odd part, the second maps back. -/
def resolutionZeroMatrices (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A :=
  (!![arcPoly n x₁ x₄, x₂ - x₃; arcPoly n x₂ x₃, x₄ - x₁],
    !![x₁ - x₄, x₂ - x₃; arcPoly n x₂ x₃, -arcPoly n x₁ x₄])

/-- The pair of matrices `(Q₁, Q₂)` of the factorization of the resolution `Γ¹` of a crossing, the
one with a wide edge, with marks `x₁`, `x₂` on the outgoing and `x₃`, `x₄` on the incoming edges.
The first matrix maps the even part to the odd part, the second maps back. -/
noncomputable def resolutionOneMatrices (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A :=
  (!![wideEdgeU₁ n x₁ x₂ x₃ x₄, x₁ * x₂ - x₃ * x₄; wideEdgeU₂ n x₁ x₂ x₃ x₄, x₃ + x₄ - x₁ - x₂],
    !![x₁ + x₂ - x₃ - x₄, x₁ * x₂ - x₃ * x₄; wideEdgeU₂ n x₁ x₂ x₃ x₄, -wideEdgeU₁ n x₁ x₂ x₃ x₄])

/-- The pair of matrices `(U₀, U₁)` of the map `χ₀` from the factorization of `Γ⁰` to that of `Γ¹`,
for an integer parameter `μ`: the first matrix acts on the even parts and the second on the odd
parts. -/
noncomputable def chiZeroMatrices (n : ℕ) (μ : ℤ) (x₁ x₂ x₃ x₄ : A) :
    Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A :=
  (!![x₄ - x₂ + μ * (x₁ + x₂ - x₃ - x₄), 0;
      (μ - 1) * wideEdgeU₂ n x₁ x₂ x₃ x₄ + crossingQuot n x₁ x₂ x₃ x₄, 1],
    !![x₄ + μ * (x₁ - x₄), μ * (x₂ - x₃) - x₂; -1, 1])

/-- The pair of matrices `(V₀, V₁)` of the map `χ₁` from the factorization of `Γ¹` to that of `Γ⁰`,
for an integer parameter `l`: the first matrix acts on the even parts and the second on the odd
parts. -/
noncomputable def chiOneMatrices (n : ℕ) (l : ℤ) (x₁ x₂ x₃ x₄ : A) :
    Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A :=
  (!![1, 0;
      l * wideEdgeU₂ n x₁ x₂ x₃ x₄ - crossingQuot n x₁ x₂ x₃ x₄,
      l * (x₃ + x₄ - x₁ - x₂) + x₁ - x₃],
    !![1, x₃ + l * (x₂ - x₃); 1, x₁ + l * (x₄ - x₁)])

end KhovanovRozansky
