import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped Manifold ContDiff

namespace SmoothTorus

/-- The model with corners of the torus `S¹ × S¹` as a smooth surface: the product of the model
`𝓡 1` of the circle with itself, on the plane `ℝ¹ × ℝ¹`.

See more: standard textbooks -/
noncomputable abbrev model : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
  (𝓡 1).prod (𝓡 1)

end SmoothTorus

namespace SmoothAnnulus

/-- The model with corners of the annulus `S¹ × [a, b]` as a smooth surface with boundary: the
product of the model `𝓡 1` of the circle and the model `𝓡∂ 1` of the closed interval.
See more: none of its own, as for `SmoothTorus.model`. The notions that it serves: the annulus
`S¹ × [0, 1]` of Turaev's §4.6, and the surface `𝔸 = S¹ × [-1, 1]` of `Canon.Skein.Stated.Gluing`.
Catalogue: qt-aux-torus-and-annulus-as-smooth-surfaces. -/
noncomputable abbrev model : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :=
  (𝓡 1).prod (𝓡∂ 1)

end SmoothAnnulus

/-- The model vector space `ℝ¹ × ℝ¹` of the torus and of the annulus has dimension `2`.
See more: none (infrastructure, linear algebra).
Catalogue: qt-aux-torus-and-annulus-as-smooth-surfaces. -/
instance fact_finrank_circleSurface :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp only [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceAdd]⟩
