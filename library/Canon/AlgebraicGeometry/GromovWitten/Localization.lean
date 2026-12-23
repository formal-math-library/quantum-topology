/-
Vertex and edge contributions in torus localisation.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Torus localisation on a threefold: vertices and edges

A fixed stable map to a toric threefold contracts components to fixed points and covers invariant
lines totally ramified over their two ends. Virtual localisation gives to a contracted component
an integral over a moduli space of curves and to a covering a ratio of products of weights.

## Main definitions

* `GromovWitten.vertexContribution`: the factor of a contracted component.
* `GromovWitten.markedVertexContribution`: that factor times the weights of the nodes and the
  degrees of the covers, with marked points.
* `GromovWitten.edgeContribution`: the factor of a covered line.
-/

noncomputable section

namespace GromovWitten

open Finset

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The **vertex contribution** of a component of genus `g` contracted to a fixed point with
tangent weights `w`, with `m` nodes.  The `j`-th node lies on a cover of degree `ν_j` of a line that
has the weight `u_j` at the point, `flag j = (u_j, ν_j)`; for a cover of the `i`-th axis `u_j` is
`w_i`.  It is the integral `∫ ∏ᵢ Λ^∨(wᵢ) wᵢ^(m-1) / ∏ⱼ (u_j (u_j - ν_j ψ_j))` over the moduli of
curves, each inverse expanded in powers of `ψ_j`.  The integrals `hodgeIntegral` of the monomials
are computed by recursions; that the sum is this integral over the space of stable curves is proved
in `FurtherNotions.VertexIntegral.vertexContribution_eq_integral_of_stable`.  A point that is no
component contributes `1 / ν ^ 2` at the end of one line and `w₀ w₁ w₂ / (u u' (u ν' + u' ν))` where
two lines meet.

See more: lllz-mathematical-theory-topological p.60
See more: lllz-mathematical-theory-topological p.50
See more: lllz-mathematical-theory-topological p.49
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
See more: lllz-mathematical-theory-topological p.54
See more: lllz-mathematical-theory-topological p.10
See more: faber-pandharipande-hodge-integrals-gromov p.10
See more: lllz-mathematical-theory-topological p.12
Convention: LLLZ's I_(g,μ) of one component, without edge, sign or automorphism factor; u_j any weight, as for a disc on no axis; (0,1), (0,2) as on p.49, m = 0 as it stands; ν_j ≥ 1, u_j ≠ 0 meant, x/0 = 0; integrals by recursions, proved to be those; B_v is this times the ν_j, GP's vertex times the u_j ν_j. -/
def vertexContribution (g : ℕ) (w : Fin 3 → K) {m : ℕ} (flag : Fin m → K × ℕ) : K :=
  if g = 0 ∧ m = 1 then ∏ j, (((flag j).2 : K) ^ 2)⁻¹
  else if g = 0 ∧ m = 2 then
    (∏ i, w i) * (∏ j, ((flag j).1 ^ 2)⁻¹) / ∑ j, ((flag j).2 : K) / (flag j).1
  else (∏ i, w i) ^ ((m : ℤ) - 1) * ∑ k : Fin m → Fin (3 * g + m + 1),
    (∏ j, ((flag j).2 : K) ^ (k j : ℕ) / (flag j).1 ^ ((k j : ℕ) + 2)) *
      hodgeIntegral g (Finset.univ.val.map fun j => (k j : ℕ))
        (∏ i, dualHodgePolynomial g (w i))

/-- The vertex contribution times the `u_j ν_j`, which depends on the flags only through
`z_j = u_j / ν_j`, with marked points besides the nodes, `a` the exponents of their cotangent
classes: for a stable component the integral
`(w₀ w₁ w₂)^(m-1) ∫ ∏ᵢ Λ^∨(wᵢ) ∏ ψ^a / ∏ⱼ (z_j - ψ_j)`.  A point that is no component, at the end of
one line and carrying one marked point, gives `(-z) ^ a`, the cotangent line of the cover there
having weight `-z`. -/
def markedVertexContribution (g : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) (a : Multiset ℕ) :
    K :=
  if a = 0 then (∏ j, z j) * vertexContribution g w fun j => (z j, 1)
  else if g = 0 ∧ m = 1 ∧ a.card = 1 then ∏ j, (-z j) ^ a.sum
  else (∏ i, w i) ^ ((m : ℤ) - 1) * ∑ k : Fin m → Fin (3 * g + m + a.card),
    (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
      hodgeIntegral g ((Finset.univ.val.map fun j => (k j : ℕ)) + a)
        (∏ i, dualHodgePolynomial g (w i))

/-- The Euler class of `H¹` over that of `H⁰` for the pull back of degree `l * d` of a line bundle
of degree `l` along the degree-`d` cover of a line with tangent weight `t`, the weight of the
bundle being `a` at that end. -/
def lineBundleFactor (t a : K) (l : ℤ) (d : ℕ) : K :=
  if 0 ≤ l then (∏ j ∈ range (l.toNat * d + 1), (a - (j : K) * t / (d : K)))⁻¹
  else ∏ j ∈ Icc 1 ((-l).toNat * d - 1), (a + (j : K) * t / (d : K))

/-- The **edge contribution** of the degree-`d` cover, totally ramified over the fixed points, of
an invariant line in a threefold, with tangent weight `t` at one end and normal summands of
degrees `l₁` and `l₂` with weights `a₁` and `a₂` there:
`1 / d` for the automorphisms, times the Euler classes of the moving parts of `H¹` over `H⁰` of the
pull back of the tangent bundle, whose tangent summand gives
`(-1)^d d^(2d) / ((d!)^2 t^(2d))`.

See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: the weight of one degree-d component, that is of a one-part marking without the power of u; 1/d is included and the degrees are any integers; meant for d ≥ 1 and weights making no factor vanish, elsewhere x/0 = 0. -/
def edgeContribution (t a₁ a₂ : K) (l₁ l₂ : ℤ) (d : ℕ) : K :=
  (d : K)⁻¹ * ((-1) ^ d * (d : K) ^ (2 * d) / ((d.factorial : K) ^ 2 * t ^ (2 * d))) *
    lineBundleFactor t a₁ l₁ d * lineBundleFactor t a₂ l₂ d

end GromovWitten
