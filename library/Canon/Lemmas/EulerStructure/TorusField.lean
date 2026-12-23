/-
The coordinate vector fields of the flat torus are relative vector fields.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.Manifold.TorusFrame

/-!
# The coordinate vector fields of the flat torus

Every field of the coordinate frame of the flat torus `ℝᵈ / ℤᵈ` is continuous and has no zeros,
so it is a relative vector field of this closed manifold.
-/

open scoped Manifold

namespace SmoothEulerStructure

open Manifold.FlatTorus

/-- The `i`-th coordinate vector field of the flat torus is a relative vector field. -/
theorem isRelativeVectorField_torusFrame {d : ℕ} (i : Fin d) :
    IsRelativeVectorField (𝓡 d) (torusFrame i) :=
  ⟨(contMDiff_torusFrame i).continuous, fun _ =>
    (by simp : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ≠ 0),
    fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (Set.notMem_empty x)⟩

end SmoothEulerStructure
