import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Extension
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Normal
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.PuncturedPL
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SaddleDiscard
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SphereBase
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StripFlip

/-!
# Polyhedra homeomorphic off their cone points

Two finite three-dimensional polyhedra with cone points over surfaces, which are manifolds and
homeomorphic off these points, are piecewise-linearly homeomorphic, cone points going to cone
points.

* `Canon.Ends.exists_bijOn_of_homeomorph`: the piecewise-affine bijection.
-/

open Set Geometry

namespace Canon.Ends

open TriangleSurface

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  [FiniteDimensional ℝ E] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [LinearOrder F]
  [FiniteDimensional ℝ F]

/-- The conclusion on levels holds in every star. -/
theorem starConclusion (K₀ : SimplicialComplex ℝ E) (v : E) : StarConclusion K₀ v :=
  fun hK₀ _ _ h hconn ↦
    (conclusion_of_levelSurface hK₀ (normalCase K₀ v) (sphereBase K₀ v) (hasStep K₀ v)
      (saddleDiscard K₀ v) h hconn).1 trivial

/-- Polyhedra homeomorphic off their cone points are piecewise-linearly homeomorphic. -/
theorem exists_bijOn_of_homeomorph {X : SimplicialComplex ℝ E} {V : Finset E}
    {X' : SimplicialComplex ℝ F} {V' : Finset F}
    (h : HasConeStars X V) (h' : HasConeStars X' V')
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(X.space \ (V : Set E))]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(X'.space \ (V' : Set F))]
    (e : ↥(X.space \ (V : Set E)) ≃ₜ ↥(X'.space \ (V' : Set F))) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g X.space X'.space ∧ g '' (V : Set E) = V' := by
  obtain ⟨f, f', hbij, hinv, hf, hf'⟩ := exists_piecewiseAffine_bijection_off h.finite
    h.vertex_mem h'.finite h'.vertex_mem e
  exact IsPuncturedBijection.exists_extension ⟨h, h', hbij, hinv, hf, hf'⟩
    (fun _ _ ↦ starConclusion _ _) fun _ _ ↦ starConclusion _ _

end Canon.Ends
