/-
The invariant τ of closures of positive braids: statement.
-/
import Canon.Braid.Closure
import Canon.Braid.Torus
import Canon.Knot.FourBallGenus
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.KnotFloer.GridTau

/-!
# The invariant `τ` of positive braid closures

## Main statements

* `GridConcordance.isGridTau_closure_positiveBraid`
-/

namespace GridConcordance

open scoped Manifold
open Metric

/-- **`τ` of closures of positive braids.**  A knot that is the closure, oriented along the
strands, of a product of `c` standard generators on `n` strands has
`τ = g₄ = g = (c - n + 1) / 2`.  In particular, for coprime positive `p` and `q` the torus knot
`T(p, q)` is the closure of the braid `(σ₁ ⋯ σ_{p-1}) ^ q`, twice its unique `τ` is
`(p - 1) (q - 1)`, and when `p = 1` or `q = 1` it is the unknot and `τ = 0`.

Catalogue: qt-thm-w-step-tau-of-positive-braid-closures

Convention: `τ` is `KnotFloer.IsGridTau`, the same least level read on grid diagrams as Theorem 3.3 of Manolescu–Ozsváth–Sarkar allows; closures are formed in `ℝ³` and carried to the sphere by `Knot.Link.toSphere`. -/
theorem isGridTau_closure_positiveBraid :
    (∀ (n : ℕ) (w : List (Fin (n - 1)))
        (k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        Braid.IsClosure (w.map Braid.BraidGroup.σ).prod k → K.IsotopicB k.toSphere →
          ∃ g : ℕ, 2 * (g : ℤ) = w.length - n + 1 ∧ KnotFloer.IsGridTau K g ∧
            (∀ m : ℤ, KnotFloer.IsGridTau K m → m = g) ∧
            Knot.fourBallGenus K = g ∧ Knot.genus K = g) ∧
      ∀ (p q : ℕ), 0 < p → 0 < q → ∀ h : Int.gcd (p : ℤ) (q : ℤ) = 1,
        (∃ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            Braid.IsClosure (Braid.torusBraid p q) k ∧
              (Knot.torusKnot p q h).IsotopicB k.toSphere) ∧
          (∃! m : ℤ, KnotFloer.IsGridTau (Knot.torusKnot p q h) m) ∧
          (∀ m : ℤ, KnotFloer.IsGridTau (Knot.torusKnot p q h) m →
            2 * m = ((p : ℤ) - 1) * ((q : ℤ) - 1)) ∧
          (p = 1 ∨ q = 1 → (Knot.torusKnot p q h).IsotopicB Knot.unknot.toSphere ∧
            KnotFloer.IsGridTau (Knot.torusKnot p q h) 0) :=
  sorry

end GridConcordance
