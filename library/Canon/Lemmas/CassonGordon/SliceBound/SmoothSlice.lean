/-
Smoothly slice knots of the three-sphere are topologically slice.
-/
import Canon.Knot.SliceKnot
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.TopManifold.SliceKnot

/-!
# Smoothly slice knots are topologically slice

## Main results

* `Knot.IsSlice.isTopologicallySliceKnot`.
-/

open scoped Manifold
open Metric

namespace Knot

/-- A slice knot is topologically slice: since every knot has slice surfaces, it bounds one of
genus zero, and such a surface is a flat disc. -/
theorem IsSlice.isTopologicallySliceKnot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsSlice K) :
    TopManifold.IsTopologicallySliceKnot K.carrier := by
  obtain ⟨S, g, hS⟩ := exists_isSliceSurface (K := K)
  obtain ⟨S₀, hS₀⟩ := Nat.sInf_mem
    (s := {g | ∃ S, IsSlice.IsSurface K S g}) ⟨g, S, hS⟩
  rw [show sInf {g | ∃ S, IsSlice.IsSurface K S g} = 0 from h] at hS₀
  exact IsSliceSurface.isTopologicallySlice hS₀

end Knot
