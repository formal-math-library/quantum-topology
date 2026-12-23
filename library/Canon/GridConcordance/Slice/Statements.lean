/-
The invariant τ of slice knots: statement.
-/
import Canon.Knot.Concordance
import Canon.Knot.FourBallGenus
import Canon.Knot.SliceKnot
import Canon.Knot.SphereConnectedSum
import Canon.Knot.SphereMirror
import Canon.KnotFloer.GridTau

/-!
# The invariant `τ` of slice knots

## Main statements

* `GridConcordance.isGridTau_zero_of_isSlice_and_eq_of_concordant`
-/

namespace GridConcordance

open scoped Manifold
open Metric

/-- **Slice knots have `τ = 0`.**  Every oriented knot has one value of `τ`; `τ` adds under
connected sums and `τ(-K) = -τ(K)`; `|τ|` is at most the smooth four-ball genus; a slice knot has
`τ = 0` and no other value; and if `K₀` and `K₁` are smoothly concordant then they have a
difference `K₀ # -K₁`, every such difference is slice, and `τ(K₀) = τ(K₁)`.

Catalogue: qt-thm-w-step-tau-vanishes-on-slice-knots

Convention: `τ` is `KnotFloer.IsGridTau`, the same least level read on grid diagrams as Theorem 3.3 of Manolescu–Ozsváth–Sarkar allows; `-K` is the mirror image with the opposite orientation. -/
theorem isGridTau_zero_of_isSlice_and_eq_of_concordant :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃! m : ℤ, KnotFloer.IsGridTau K m) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
          ∀ K (a b : ℤ), Knot.IsSphereConnectedSum K₁ K₂ K → KnotFloer.IsGridTau K₁ a →
            KnotFloer.IsGridTau K₂ b → KnotFloer.IsGridTau K (a + b)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        KnotFloer.IsGridTau K m → KnotFloer.IsGridTau K.sphereMirror.reverse (-m)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        KnotFloer.IsGridTau K m → |m| ≤ (Knot.fourBallGenus K : ℤ)) ∧
      (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, Knot.IsSlice K →
        KnotFloer.IsGridTau K 0 ∧ ∀ m : ℤ, KnotFloer.IsGridTau K m → m = 0) ∧
      ∀ K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Knot.Concordant K₀ K₁ →
          (∃ K, Knot.IsSphereConnectedSum K₀ K₁.sphereMirror.reverse K) ∧
            (∀ K, Knot.IsSphereConnectedSum K₀ K₁.sphereMirror.reverse K → Knot.IsSlice K) ∧
            (∃ m : ℤ, KnotFloer.IsGridTau K₀ m ∧ KnotFloer.IsGridTau K₁ m) ∧
            ∀ m₀ m₁ : ℤ, KnotFloer.IsGridTau K₀ m₀ → KnotFloer.IsGridTau K₁ m₁ → m₀ = m₁ :=
  sorry

end GridConcordance
