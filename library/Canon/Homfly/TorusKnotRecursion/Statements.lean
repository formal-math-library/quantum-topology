/-
Topological recursion and the coloured invariants of torus knots: the statement.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Canon.Homfly.TorusKnotCurve
import Canon.Homfly.TorusKnotExpansion
import Canon.Homfly.TorusKnotFraction
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve
import Mathlib.Analysis.Analytic.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Topological recursion for torus knots

The statement that the invariants of Eynard and Orantin of the curve of Brini, Eynard and Mariño
give the connected coloured invariants of a torus knot.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion FurtherNotions.TopologicalRecursion
open scoped Topology

/-- The connected coloured invariants of the torus knot `T(P, Q)` in framing `P Q` are given by
topological recursion.  Here `λ = l²`, and the coefficients of the series in the coupling are
functions of `l`.  On the curve `1 - U - V + λ U V = 0`, with `U = s` and `V = (1 - s) / (1 - λ s)`,
the functions `X = λ^((P-Q)/2) U^P V^(-Q)` and `Y = U^c V^d` make the projective line the spectral
curve of `x = log X` and `y = log Y`.  The numbers `A_w` of
`log Z = ∑_h (1/h!) ∑_w A_w p_(w₁) ⋯ p_(w_h)` are the amplitudes `connectedCorrelator W w` divided
by `w₁ ⋯ w_h`.

* A correlator of `h` parts has only the powers `2g - 2 + h` of the coupling, `g ≥ 0`.
* For `λ ≠ 1` and `λ ≠ ((P-Q)/(P+Q))²` the spectral curve exists, `x` has two ramification points,
  both simple, and for `2g - 2 + h > 0` the monomials of the integrals `F_(g,h)` with positive
  exponents divisible by `P` give the `A_w`, up to a sign of `(g, h)` alone; equally so does the
  sum over the `P`-th roots of unity.  The coordinate `ξ` is any with `X = ξ^P` at `s = 0`.
* The terms `(0, 1)` and `(0, 2)` are read off from `dy` and from the bidifferential, each up
  to its sign.
* The correlators determine every invariant, which is one element of `ℚ(q^(1/2), λ^(1/2))`,
  regular at rank `2`, the specialisation `λ = q²` of the coloured Jones polynomials.

Catalogue: qt-thm-w-topological-recursion-computes-coloured-homfly-p
First proved or stated (we believe): Brini, Eynard, Mariño (2011), Torus knots and mirror symmetry; Borot, Eynard, Orantin (2013), Abstract loop equations, topological recursion and applications.
See more: bem-torus-knots-mirror p.10
See more: bem-torus-knots-mirror p.13
Convention: generic `λ` is read as `λ ≠ 1` and non-zero discriminant of the quadratic for the ramification points, `(P+Q)² λ ≠ (P-Q)²`; `F_(g;w)` may involve the square root `l` of `λ`, as does `X`. -/
theorem torusKnot_topologicalRecursion :
    ∃ sgn : ℕ → ℕ → ℤˣ, ∀ P Q : ℕ, 0 < P → 0 < Q → P.Coprime Q →
      (∀ (l : ℂˣ) (h : ℕ), 0 < h → ∀ (w : Fin h → ℕ+) (n : ℤ),
        (connectedCorrelator (colouredTorusKnot P Q l) w).coeff n ≠ 0 →
          ∃ g : ℕ, n = 2 * (g : ℤ) - 2 + h) ∧
      (∀ c d : ℤ, (P : ℤ) * d + (Q : ℤ) * c = 1 → ∀ l : ℂˣ, (l : ℂ) ^ 2 ≠ 1 →
        ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 ≠ (P - Q) ^ 2 →
        let V : ℂ → ℂ := fun s => (1 - s) / (1 - (l : ℂ) ^ 2 * s)
        let X : ℂ → ℂ := fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))
        let Y : ℂ → ℂ := fun s => s ^ c * V s ^ d
        (∀ u v : ℂ, 1 - u - v + (l : ℂ) ^ 2 * u * v = 0 ↔ (l : ℂ) ^ 2 * u ≠ 1 ∧ v = V u) ∧
        (∃ S : GenusZeroCurve, S.X = X ∧ S.Y = Y) ∧ (∃ s, IsLocalCoordinate P Q l s) ∧
        ∀ S : GenusZeroCurve, S.X = X → S.Y = Y →
          S.ramification.card = 2 ∧
          ∀ s, IsLocalCoordinate P Q l s →
            let W := colouredTorusKnot P Q l
            (∀ᶠ z in 𝓝 0, X (s z) = z ^ P) ∧
            (∃ a : ℕ → ℂ,
              (∀ᶠ z in 𝓝[≠] 0, HasSum (fun k => a k * z ^ k)
                (S.dy (s z) * deriv s z - c / z)) ∧
              ∀ w : ℕ+, (connectedCorrelator W ![w]).coeff (-1) =
                ((sgn 0 1 : ℤ) : ℂ) * (a (P * w - 1) / (w : ℂ))) ∧
            (∃ b : (Fin 2 → ℕ) → ℂ,
              (∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 →
                HasSum (fun e => b e * ∏ i, ξ i ^ e i)
                  (S.form 0 2 (fun i => s (ξ i)) * ∏ i, deriv s (ξ i) -
                    1 / (ξ 0 - ξ 1) ^ 2)) ∧
              ∀ w : Fin 2 → ℕ+, (connectedCorrelator W w).coeff 0 =
                ((sgn 0 2 : ℤ) : ℂ) * b (fun i => P * w i - 1)) ∧
            ∀ g h : ℕ, 0 < h → 2 < 2 * g + h →
              let F := potential (S.form g h)
              let A : (Fin h → ℕ+) → ℂ := fun w =>
                (connectedCorrelator W w).coeff (2 * (g : ℤ) - 2 + h) / ∏ i, (w i : ℂ)
              (∃ cf : (Fin h → ℕ) → ℂ,
                (∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
                  HasSum (fun e => cf e * ∏ i, ξ i ^ e i) (F fun i => s (ξ i))) ∧
                ∀ w : Fin h → ℕ+,
                  (P : ℂ) ^ h * cf (fun i => P * w i) = ((sgn g h : ℤ) : ℂ) * A w) ∧
              ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
                HasSum (fun w => ((sgn g h : ℤ) : ℂ) * A w * ∏ i, ξ i ^ (P * (w i : ℕ)))
                  (∑ ζ ∈ Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset P (1 : ℂ),
                    F fun i => s (ζ i * ξ i))) ∧
      (∀ (l : ℂˣ) (W' : YoungDiagram → LaurentSeries ℂ), W' ⊥ = 1 →
        (∀ (h : ℕ) (w : Fin h → ℕ+), 0 < h →
          connectedCorrelator W' w = connectedCorrelator (colouredTorusKnot P Q l) w) →
        W' = colouredTorusKnot P Q l) ∧
      ∀ R : YoungDiagram, ∃ f : AQField,
        IsExpansionFamily f (fun l => colouredTorusKnot P Q l R) ∧ IsRegularAtRank 2 f ∧
          ∀ f', IsExpansionFamily f' (fun l => colouredTorusKnot P Q l R) → f' = f := by
  sorry

end Homfly.TorusKnot
