/-
Sequences of thick curves in the plane of two complex variables and their limits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.Analysis.Analytic.Basic

/-!
# Limits of thick curves as zeros of holomorphic functions

If the almost complex structure is the standard one, a sequence of thick curves of bounded mass has
a subsequence that tends near each point to the zeros of a holomorphic function, with
multiplicities.

## Main definition

* `EmbeddedContact.TendstoZeros W Z τ f`: this kind of convergence.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact

/-- On the open set `W` the sets `Z n` with the two-forms `τ n` tend to the zeros of the holomorphic
function `f`: the sets leave each compact set without zeros, and the integrals over a disc tend to
the number of times that `f` turns round the origin on its boundary. -/
structure TendstoZeros (W : Set (ℂ × ℂ)) (Z : ℕ → Set (ℂ × ℂ))
    (τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (f : ℂ × ℂ → ℂ) : Prop where
  analyticOnNhd : AnalyticOnNhd ℂ f W
  frequently_ne (p : ℂ × ℂ) (hp : p ∈ W) : ∃ᶠ q in 𝓝 p, f q ≠ 0
  eventually_notMem (K : Set (ℂ × ℂ)) : IsCompact K → K ⊆ W → (∀ p ∈ K, f p ≠ 0) →
    ∀ᶠ n in atTop, ∀ p ∈ K, p ∉ Z n
  eventually_eq (D : ℂ → ℂ × ℂ) (m : ℤ) : ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) W →
    Ends.HasWinding (fun t => f (D (exp (2 * π * t * I)))) 1 m →
      ∀ᶠ n in atTop, ∫ z in ball 0 1, τ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m

end EmbeddedContact
