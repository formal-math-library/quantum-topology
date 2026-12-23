/-
Level functions of graphs, and tubes with tunnels whose coordinates agree near the ends.
-/
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm

/-!
# Tubes with aligned tunnels

A knot with attached arcs is the zero set of functions which have no critical points near it.  They
are easily written down if the charts of the tunnels and the collar coordinates of the tube around
the knot agree near the ends of the tunnels.

## Main definitions

* `Checks.Tunnels.IsLevelFunction X ε r`: the function `r ≥ 0` has the zero set `X`, is smooth off
  `X` and has no critical points with values in `(0, ε]`.
* `Checks.Tunnels.IsAligned T φ a`: the tunnels `φ` end at the points `a` of the tube `T`, and the
  coordinates agree there.
* `Checks.Tunnels.alignedArc T φ a i`: the arc of the `i`-th tunnel, from knot to knot.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3 Manifold3.TunnelFilling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The continuous function `r ≥ 0` vanishes exactly on `X`, is smooth off `X`, and has no critical
points with values in `(0, ε]`. -/
structure IsLevelFunction (X : Set M) (ε : ℝ) (r : M → ℝ) : Prop where
  pos : 0 < ε
  continuous : Continuous r
  nonneg : ∀ x, 0 ≤ r x
  eq_zero_iff : ∀ x, r x = 0 ↔ x ∈ X
  contMDiffAt : ∀ x ∉ X, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ r x
  mfderiv_ne_zero : ∀ x ∉ X, r x ≤ ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x ≠ 0

variable {K : Knot.Link (𝓡 3) M 1} {t : ℕ}

/-- The charts `φ` of tunnels over the tube `T` are aligned with it: the end `b` of the `i`-th
tunnel is the point of the boundary torus with collar coordinates `a (i, b)`, and near this point
collar coordinates of the tube are end coordinates of the tunnel. -/
structure IsAligned (T : Knot.Tube K) (φ : Fin t → EuclideanSpace ℝ (Fin 3) → M)
    (a : Fin t × Bool → EuclideanSpace ℝ (Fin 3)) : Prop where
  isTunnelCharts : IsTunnelCharts T.closedTube φ
  apply_two : ∀ k, a k 2 = 0
  eventually_eq : ∀ k, ∀ᶠ u in 𝓝 0, T 0 (collarPoint (a k + u)) = φ k.1 (endMap k.2 u)

/-- The arc of the `i`-th tunnel: the segment `|z| ≤ 1` of its axis and the two radii of meridian
discs of the tube at its ends. -/
def alignedArc (T : Knot.Tube K) (φ : Fin t → EuclideanSpace ℝ (Fin 3) → M)
    (a : Fin t × Bool → EuclideanSpace ℝ (Fin 3)) (i : Fin t) : Set M :=
  φ i '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} ∪ ⋃ b : Bool,
    (fun s : ℝ => T 0 (a (i, b) 0, s * Complex.exp (a (i, b) 1 * Complex.I))) '' Icc 0 1

end Checks.Tunnels

end
