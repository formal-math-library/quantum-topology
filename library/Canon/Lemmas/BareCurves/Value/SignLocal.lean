/-
The sign of a holomorphic curve depends on the almost complex structure near the curve only.
-/
import Canon.Lemmas.BareCurves.Linear.Sign

/-!
# The almost complex structure near a curve

## Main result

* `BareCurves.HasSignFor.congr`: almost complex structures that agree near a curve give it the same
  sign.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {J J₁ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- The sign of a curve depends on the almost complex structure near the curve only. -/
theorem HasSignFor.congr {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [BorderedRiemannSurface S] {u : S → X} {σ : ℤˣ} (h : HasSignFor J i closes u σ)
    (hJ : ∀ᶠ x in 𝓝ˢ (range u), J₁ x = J x) : HasSignFor J₁ i closes u σ := by
  have h1 (p : S) : structureAt J (u p) = structureAt J₁ (u p) :=
    (hJ.self_of_nhdsSet _ (mem_range_self p)).symm
  have h2 : linearisedEquation J u = linearisedEquation J₁ u := by
    funext w p
    have h3 : structureInChart J (u p) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) (u p) (u p))]
        structureInChart J₁ (u p) := by
      have h4 := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) (u p)).eventually
        ((extChartAt_to_inv (I := 𝓘(ℝ, E)) (u p)).symm ▸
          hJ.filter_mono (nhds_le_nhdsSet (mem_range_self p)))
      filter_upwards [h4] with y hy
      simp only [structureInChart, structureAt, hy]
    rw [linearisedEquation, linearisedEquation, h3.fderiv_eq, h1]
  have h3 : normalOperator J u = normalOperator J₁ u := by
    funext I r w p
    rw [normalOperator, normalOperator, h2]
  simpa only [HasSignFor, IsNormalRotation, IsAdapted, normalForms, h1, h3] using h

end BareCurves
