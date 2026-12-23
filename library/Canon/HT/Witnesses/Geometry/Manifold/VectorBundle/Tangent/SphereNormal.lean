import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Geometry.Manifold.VectorBundle.Tangent.Widening.ExampleSphereNormalLine

namespace TangentSphereNormalModels

open Manifold Metric
open scoped Manifold

theorem euclideanNormalBundle_sphere_two_line :
    ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1,
      normalSpace (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
            EuclideanSpace ℝ (Fin (2 + 1))) v =
        ℝ ∙ (v : EuclideanSpace ℝ (Fin (2 + 1))) ∧
      Module.finrank ℝ (EuclideanNormalBundle (𝓡 2) (2 + 1)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
            EuclideanSpace ℝ (Fin (2 + 1))) v) = 1 ∧
      (v : EuclideanSpace ℝ (Fin (2 + 1))) ≠ 0 :=
  fun v => ⟨SphereNormalLine.normalSpace_eq_span 2 v,
    SphereNormalLine.finrank_euclideanNormalBundle 2 v, ne_zero_of_mem_unit_sphere v⟩

theorem euclideanNormalBundle_sphere_line :
    ∀ (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) v =
        ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))) ∧
      Module.finrank ℝ (EuclideanNormalBundle (𝓡 n) (n + 1)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) v) = 1 ∧
      (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
  fun n v => ⟨SphereNormalLine.normalSpace_eq_span n v,
    SphereNormalLine.finrank_euclideanNormalBundle n v, ne_zero_of_mem_unit_sphere v⟩

end TangentSphereNormalModels
