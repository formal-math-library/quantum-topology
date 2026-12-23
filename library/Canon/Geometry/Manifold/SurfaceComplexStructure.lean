import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complex structures on surfaces

A complex structure on a smooth surface, in tensor form: a smooth field `J` of endomorphisms of
the tangent spaces with `J ∘ J = -1`.

## Main definitions

* `Surface.ComplexStructure E M`: the complex structures on a surface `M` modelled on `E`.
-/

open Bundle
open scoped Manifold ContDiff

namespace Surface

/-- A complex structure on a surface `M`, that is, on a smooth real manifold of dimension two: a
field `J` giving at each point `p` a real-linear endomorphism `J p` of the tangent space `T_p M`,
smooth as a section of the endomorphism bundle of the tangent bundle, with `J p ∘ J p = -id` at
every point. No integrability condition is imposed.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.5.
See more: Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690,
§2.1; Theorem 2.6; Nicolaescu, Lectures on the Geometry of Manifolds, Definition 12.2.7
Convention: `M` is a `C^∞` manifold without boundary modelled on any real normed space `E` of dimension two (`ℂ`, `ℝ × ℝ`, …); it is not asked to be Hausdorff or second countable. -/
@[ext]
structure ComplexStructure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] where
  /-- The endomorphism `J p` of the tangent space at `p`. -/
  J : ∀ p : M, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p
  /-- `J` is a smooth section of the endomorphism bundle of the tangent bundle. -/
  contMDiff_J : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun p =>
    TotalSpace.mk' (E := fun p : M => TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p)
      (E →L[ℝ] E) p (J p)
  /-- `J p ∘ J p = -id` at every point `p`. -/
  J_comp_J : ∀ p, (J p).comp (J p) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) p)

end Surface
