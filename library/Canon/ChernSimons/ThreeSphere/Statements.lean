import Canon.ChernSimons.ThreeSphere
import Canon.ChernSimons.UnitaryMatrixModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The genus expansion of `U(N)` Chern–Simons theory on the three-sphere
-/

open scoped Real
open Filter Asymptotics

noncomputable section

namespace ChernSimons

/-- The partition function `Z_N(gₛ)` is positive at every coupling `gₛ > 0`, and its continuation
to the coupling `2πi / (k + N)` of level `k` is a unit complex number times the partition
function of level `k`, `unitaryPartitionFunctionS3 N k`, whose modulus is `S₀₀`. At fixed 't Hooft coupling `t = N gₛ`
its logarithm, less `(1/12) log gₛ`, has an asymptotic expansion in the powers `gₛ ^ (2g - 2)`
with coefficients `F g t` that depend on `g` and `t` alone, up to an error of order `N ^ (-2G)`
after genus `G`, and these coefficient functions on `(0, ∞)` are unique.

Catalogue: qt-thm-w-t-hooft-genus-expansion-of-the-u-n-chernsimons-f

First proved or stated (we believe): Periwal (1993), Topological closed-string interpretation of Chern-Simons theory; Gopakumar, Vafa (1998), M-theory and topological strings I [appendix]; Gopakumar, Vafa (1998), On the gauge theory/geometry correspondence.
See more: gopakumar-vafa-gauge-theory-geometry p.8
Convention: `U(N)` with `log Z` at a real coupling `gₛ = t / N`, where the page has `SU(N)`, `F = -log Z` and an imaginary coupling; the term `(1/12) log gₛ` of genus one is set aside; only the existence and uniqueness of the coefficient functions are claimed, none of their closed forms. -/
theorem tHooftGenusExpansion :
    (∀ (N : ℕ) (gs : ℝ), 1 ≤ N → 0 < gs →
      0 < unitaryThreeSpherePartition N gs ∧
        (unitaryThreeSpherePartition N gs : ℂ) = unitaryThreeSphereContinuation N gs) ∧
    (∀ N k : ℕ, 1 ≤ N → ∃ u : ℂ, ‖u‖ = 1 ∧
      unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * (unitaryPartitionFunctionS3 N k : ℂ)) ∧
    ∃! F : ℕ → Set.Ioi (0 : ℝ) → ℝ, ∀ (t : Set.Ioi (0 : ℝ)) (G : ℕ),
      (fun N : ℕ =>
        Real.log (unitaryThreeSpherePartition N ((t : ℝ) / N))
          - (1 / 12 : ℝ) * Real.log ((t : ℝ) / N)
          - ∑ g ∈ Finset.range (G + 1), ((t : ℝ) / N) ^ (2 * (g : ℤ) - 2) * F g t)
        =O[atTop] (fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹) :=
  sorry

end ChernSimons
