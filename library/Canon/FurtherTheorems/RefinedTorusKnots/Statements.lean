/-
Refined Chern–Simons invariants of torus knots and the double affine Hecke algebra.
-/
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.FurtherTheorems.RefinedTorusKnots
import Mathlib.RepresentationTheory.Basic

/-!
# Refined Chern–Simons invariants and the double affine Hecke algebra

At the roots of unity of refined Chern–Simons theory the elements of torus knots in the spherical
double affine Hecke algebra act on the space of the torus as the knot operators.

## Main statements

* `FurtherTheorems.RefinedTorusKnots.torusKnotElement_eq_knotOperator`: the elements act as the knot
  operators, and the two invariants of torus knots agree.
-/

noncomputable section

open DAHA.TypeA FurtherNotions.RefinedTorusKnots

namespace FurtherTheorems.RefinedTorusKnots

/-- **The refined Chern–Simons invariants of torus knots are those of the double affine Hecke
algebra.**  Let `q = r²` be a primitive root of unity of order `k + β N`, where `N = n + 1`, let
`t = q^β`, and let `m` and `l` be coprime.  The space of the torus has a basis of Macdonald
polynomials.  Each such basis contains those of the diagrams inscribed in the `k × N` rectangle, and
consists of them for `β = 1`.  In it `SL(2, ℤ)` acts on the space by the matrices `S` and `T`, up to
scalars, and for each diagram `μ` in the rectangle:

* the element `H = P_(m,l)` of the spherical algebra that the Macdonald polynomial of `μ` gives acts
  on the space as the knot operator `W = W_(m,l)`;
* the refined Chern–Simons invariant `⟨1| S W |1⟩` is equal to `ε_N(H · 1)`, and this is the value
  of the DAHA-superpolynomial of `μ` and `T(m, l)` at these `q` and `t`.

So it is in the normalisation `c = 0`, with the centred `ρ` that `S` and `T` have.  For the factor
`t^(c/2)` of the `Y_j`, and so for the source's `t^((N-1)/2)`, the element acts as
`t^(c l |μ| / 2) W` and the value of the superpolynomial is `t^(c (m + l) |μ| / 2)` times the
invariant.

The Macdonald polynomial, the elements, `W` and the superpolynomials exist and are unique.

The root `r` of `q` is compatible: diagrams with one spectral point have the same eigenvalue of `T`.
Every `q` has such a root unless `N` and `k` are even and `β` is odd.  For other roots the claim
fails as we read it, since `T⁻¹ W T = τ₋(W)` fails.

Catalogue: qt-thm-w-part-refined-cs-torus-knots-1
Convention: we assume that `r` is compatible, `r^((k + β N)(k + β)) = 1`, else the claim fails as we read it (`refinedT_incompatible`). The rectangle gives a basis for `β = 1` only (`isEmpty_basis_rectangle`). `S`, `T` have the centred `ρ`, so the invariants agree for `c = 0`, for the source's `c = N - 1` up to a power of `t`. -/
theorem torusKnotElement_eq_knotOperator {n k β : ℕ} {r v : ℂˣ} (hL : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) {m l : ℤ} (hml : IsCoprime m l) :
    (∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v)),
      IsTorusBasis k r v B P b) ∧
    ∀ (B : Finset YoungDiagram) (P : B → Laurent ℂ n) (b : Module.Basis B ℂ (TorusSpace n r v))
      (hb : IsTorusBasis k r v B P b),
      (∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ k → μ ∈ B) ∧
      (β = 1 → ∀ μ ∈ B, μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k) ∧
      (∃ (ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℤ) (TorusSpace n r v)) (c d : ℂˣ),
        ρ ModularGroup.S⁻¹ = c.val • refinedS hL hb ∧ ρ ModularGroup.T = d.val • refinedT hL hb) ∧
      ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 ≤ k →
        ∃ (Q : Laurent ℂ n) (H : ℤ → Algebra n (r ^ 2) v) (W : Module.End ℂ (TorusSpace n r v))
          (hW : IsKnotOperator hL hb μ m l W) (x : ℤ → FractionRing (MvPolynomial (Fin 2) ℚ)),
          (∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q) ∧
          (∀ c H', IsTorusKnotElement r v Q m l H' c ↔ H' = H c) ∧
          (∀ W', IsKnotOperator hL hb μ m l W' ↔ W' = W) ∧
          (∀ c y, IsDAHASuperpolynomial n μ m l y c ↔ y = x c) ∧
          (∀ c, ActsOnTorusSpace (H c) ((v ^ (c * l * μ.card)).val • W)) ∧
          vacuumExpectation hW = evaluation n (r ^ 2) v (H 0) ∧
          ∀ c, MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] (x c)
            ((v ^ (c * (m + l) * μ.card)).val * vacuumExpectation hW) :=
  sorry

end FurtherTheorems.RefinedTorusKnots
