/-
A copy in the lowest universe of a compact Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Mathlib.Topology.Instances.Shrink

/-!
# Compact Riemann surfaces are small

A compact Riemann surface is second countable and Hausdorff, so it has at most as many points as
there are sets of natural numbers: it is biholomorphic to a Riemann surface whose type of points
lives in the lowest universe.

## Main results

* `FloerAnalysis.INV.exists_smallSurface`.
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace FloerAnalysis.INV

/-- A second countable `T₀` space is small in the lowest universe. -/
theorem small_of_secondCountable (S : Type*) [TopologicalSpace S] [T0Space S]
    [SecondCountableTopology S] : Small.{0} S := by
  obtain ⟨b, hc, -, hb⟩ := exists_countable_basis S
  have : Countable b := hc.to_subtype
  refine small_of_injective (f := fun x (i : b) => x ∈ (i : Set S)) fun x y h => ?_
  refine inseparable_iff_eq.1 (hb.inseparable_iff.2 fun U hU => ?_)
  exact iff_of_eq (congrFun h ⟨U, hU⟩)

/-- A compact Riemann surface is biholomorphic to one in the lowest universe. -/
theorem exists_smallSurface (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : ChartedSpace ℂ S₀) (_ : RiemannSurface S₀),
      Nonempty (S₀ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have := small_of_secondCountable S
  let e : Shrink.{0} S ≃ₜ S := (Shrink.homeomorph S).symm
  let _ := e.chartedSpacePullback (H := ℂ)
  have := e.isManifold_pullback 𝓘(ℂ) ω
  have : T2Space (Shrink.{0} S) := e.symm.t2Space
  exact ⟨Shrink.{0} S, inferInstance, e.chartedSpacePullback,
    { toIsManifold := inferInstance, toT2Space := inferInstance },
    ⟨e.diffeomorphPullback 𝓘(ℂ) ∞⟩⟩

end FloerAnalysis.INV
