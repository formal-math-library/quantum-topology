/-
Maps of the plane with a left inverse are immersions.
-/
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Immersions by a left inverse

A map whose composite with a second one is a local diffeomorphism has an injective differential.

## Main results

* `FloerAnalysis.INV.injective_mfderiv_of_comp_isLocalDiffeomorphAt`: the differential.
-/

open Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.INV

/-- A map into a surface with a left inverse that makes it a local diffeomorphism of the plane is
an immersion. -/
theorem injective_mfderiv_of_comp_isLocalDiffeomorphAt {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    {f : ℂ → X} {F : X → Y} {h : ℂ → Y} {z : ℂ} (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) F (f z))
    (hh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ h z) (he : F ∘ f =ᶠ[𝓝 z] h) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) := by
  have h1 := (hh.bijective_mfderiv (by simp)).1
  rw [← he.mfderiv_eq, mfderiv_comp z hF hf] at h1
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) F (f z)) h1

end FloerAnalysis.INV
