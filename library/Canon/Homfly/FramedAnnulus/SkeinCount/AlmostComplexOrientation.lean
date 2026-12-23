/-
The orientation of an almost complex manifold.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.AlmostComplexOrientation

/-!
# The orientation of an almost complex manifold

## Main definition

* `SkeinCount.almostComplexOrientation`: the orientation of a manifold by its almost complex
  structure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

open AlmostComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The **orientation of an almost complex manifold**: at every point a basis of the tangent space
of the form `v₀, Jv₀, v₁, Jv₁, …` is positive.  All these bases have one orientation
(`SkeinCount.AlmostComplex.frame_orientation_eq`).

See more: standard textbooks
Convention: the basis is ordered pair by pair, as for `Manifold.IsComplexOrientation`. -/
def almostComplexOrientation (hJ : IsAlmostComplexStructure J) :
    Manifold.Orientation 𝓘(ℝ, E) X where
  toFun x := (exists_frame hJ x).choose.orientation
  locally_const x₀ := by
    filter_upwards [eventually_orientation_eq hJ x₀ _ (exists_frame hJ x₀).choose_spec] with x
      ⟨A, b, hA, hb, h⟩
    exact ⟨A, hA, (congrArg _ (frame_orientation_eq hJ (exists_frame hJ x).choose_spec hb)).trans h⟩

end SkeinCount
