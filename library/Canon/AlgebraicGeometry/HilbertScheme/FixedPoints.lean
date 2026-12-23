/-
Euler characteristics on the Hilbert scheme of points of the plane by localisation.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Torus fixed points of the Hilbert scheme of the plane

The fixed points of `(ℂ*)²` on the Hilbert scheme of `d` points of `ℂ²` are the monomial ideals of
the diagrams with `d` boxes; localised equivariant K-theory has their classes as a basis.

## Main definitions

* `HilbertScheme.exteriorEulerSeries q t`: the generating polynomial of the Euler characteristics
  of a localised class tensored with the exterior powers of the tautological bundle.
-/

noncomputable section

namespace HilbertScheme

open Polynomial

/-- For a class `c = ∑ c_μ [I_μ]` in the localised equivariant K-theory of the Hilbert schemes of
points of the plane, in the basis of the skyscraper classes of the fixed points, the polynomial
`∑ (-a)^i χ(c ⊗ Λ^i V^∨)`, `V` the tautological bundle.  The fixed point `I_μ` is the monomial
ideal whose quotient has the basis `x^j y^i` for the boxes `(i, j)` of `μ`, so the fibre of `V^∨`
there has the characters `q^j t^i` and the skyscraper class contributes `∏ (1 - a q^j t^i)`.

See more: gorsky-negut-refined-knot-invariants p.15
See more: gorsky-negut-refined-knot-invariants p.14
See more: gorsky-negut-refined-knot-invariants p.16
Convention: q and t are the characters of the axes of points, so the weights of the boxes are q^j t^i; with u = a this is the functional (Λ(u) | ·) of the source, in which the norms g_μ = (I_μ, I_μ) cancel against the 1/g_μ in Λ(u). -/
def exteriorEulerSeries {K : Type*} [CommRing K] (q t : K) :
    (YoungDiagram →₀ K) →ₗ[K] K[X] :=
  Finsupp.linearCombination K fun μ => ∏ b ∈ μ.cells, (1 - C (q ^ b.2 * t ^ b.1) * X)

end HilbertScheme

end
