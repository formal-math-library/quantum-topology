/-
The Sard–Smale theorem.
-/
import Canon.FloerAnalysis.BanachSubmanifold
import Canon.Geometry.Manifold.RegularValueOn
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.GDelta.Basic

/-!
# The Sard–Smale theorem

For a `C^r` Fredholm map of index `n` between separable Banach spaces, with `r ≥ 1` and `r > n`,
the regular values contain a dense `G_δ`, and their preimages are `C^r` submanifolds of
dimension `n`.
-/

open Set Module
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [TopologicalSpace.SeparableSpace Y]

/-- **Sard–Smale theorem.** Let `U` be an open subset of a separable real Banach space `X` and
`f` a map to a separable real Banach space `Y` which is `C^r` on `U`, with derivative at every
point of `U` Fredholm of index `n`, where `r ≥ 1` and `r > n`.  Then the regular values of `f` on
`U` contain a dense countable intersection of open sets, and the preimage in `U` of a regular
value is a `C^r` submanifold of dimension `n`, and is empty if `n < 0`.

Catalogue: qt-thm-w-step-floer-sard-smale -/
theorem sard_smale {U : Set X} (hU : IsOpen U) {f : X → Y} {r : ℕ∞} {n : ℤ}
    (hf : ContDiffOn ℝ r f U) (hr : 1 ≤ r) (hrn : (n.toNat : ℕ∞) < r)
    (hfred : ∀ x ∈ U, (fderiv ℝ f x).IsFredholm ∧ (fderiv ℝ f x).toLinearMap.index = n) :
    (∃ G : Set Y, IsGδ G ∧ Dense G ∧
        ∀ y ∈ G, Manifold.IsRegularValueOn 𝓘(ℝ, X) 𝓘(ℝ, Y) f y U) ∧
      ∀ y : Y, Manifold.IsRegularValueOn 𝓘(ℝ, X) 𝓘(ℝ, Y) f y U →
        (∀ m : ℕ, (m : ℤ) = n → IsBanachSubmanifold r (EuclideanSpace ℝ (Fin m))
          (U ∩ f ⁻¹' {y})) ∧
        (n < 0 → U ∩ f ⁻¹' {y} = ∅) :=
  sorry

end FloerAnalysis
