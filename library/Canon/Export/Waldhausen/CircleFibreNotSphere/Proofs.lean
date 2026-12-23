/-
A connected fibre of an essential map to the circle is no sphere: proof.
-/
import Canon.Export.Waldhausen.CircleFibreNotSphere.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.CircleFibre

/-!
# Connected fibres of essential maps to the circle: proof
-/

open Metric

namespace Export

/-- A two-sided fibre of an essential map from an irreducible 3-manifold to the circle is no
sphere, and a map is essential exactly when it has no lift to the line.

Route: `nullhomotopic_iff_exists_angle` (homotopy lifting through the exponential covering) and
`isEmpty_homeomorph_sphere_of_isTwoSided_fibre`: the sphere has an open collar by
`Manifold3.IsTwoSided.toOther`, bounds a ball by irreducibility, and the angle over the ball and
the angle outside it glue along the sphere.  Departure from the other part of the library's
`Canon.Sutured.IsCircleSheet.isEmpty_homeomorph_sphere`, which shows that the manifold would be a
ball: the gluing needs neither smoothness, compactness nor a boundary-free manifold, and
connectedness of the fibre is used only through its being the sphere. -/
theorem isEmpty_homeomorph_sphere_proved {M : Type} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (f : C(M, Circle)) :
    ((¬ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x) ↔ ¬ f.Nullhomotopic) ∧
      (TopManifold.IsProperSubmanifold 3 2 (f ⁻¹' {1}) → Manifold3.IsTwoSided (f ⁻¹' {1}) →
        (¬ ∃ v : C(M, ℝ), ∀ x, Circle.exp (v x) = f x) → IsConnected (f ⁻¹' {1}) →
          IsEmpty ((f ⁻¹' {1} : Set M) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨(not_congr (nullhomotopic_iff_exists_angle f)).symm, fun _ h hl _ =>
    isEmpty_homeomorph_sphere_of_isTwoSided_fibre hM hirr f hl h⟩

end Export
