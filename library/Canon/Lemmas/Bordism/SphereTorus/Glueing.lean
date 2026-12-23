/-
The sphere glued at its two poles is the torus.
-/
import Canon.Bordism.MarkedGlueing
import Canon.Lemmas.Bordism.SphereTorus.MarkedSphere

/-!
# The sphere glued at its two poles is the torus

The torus `ℝ² / ℤ²`, with the collapse of the circle `t = 0` onto the north pole, carries
glueing data for the sphere marked at its two poles and the glueing map at the poles; its
Lagrangian subgroup, spanned by the first winding class, is the induced one.  Further marked
points are carried along: those of the torus are the points which the collapse sends to the
further marked points of the sphere, with corresponding rays.

* `BordismB.SphereTorus.torusGlueing`: the glueing data on the torus.
* `BordismB.SphereTorus.isGlueing_markedPoleSphere`: the torus is the glueing of the sphere.
-/

open scoped Manifold ContDiff
open Manifold AlgebraicTopology

noncomputable section

namespace BordismB.SphereTorus

open MarkedSurface

variable (φ : ℝ) (X : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
  (Y : Finset (FlatTorus 2)) (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2)))

/-- **Glueing data on the torus**: the torus, with the circle `t = 0` for seam and the collapse
onto the sphere, carries glueing data for the sphere marked at its two poles and the glueing
map at the poles, when the ray at the south pole is the first coordinate direction, the marked
points of the torus are the points off the seam over the further marked points of the sphere,
and the differential of the collapse carries the rays of the torus to those of the sphere. -/
def torusGlueing (hφ : planeRay φ = planeRay 0)
    (hY : ∀ y, y ∈ Y ↔ y ∉ Set.range seam ∧ collapse y ∈ X)
    (hr : ∀ y ∈ Y, Module.Ray.map (collapseFrame y) (r' y) = r (collapse y)) :
    (markedPoleSphere φ X r).Glueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusWith Y r') where
  isGlueingMap := (isGlueingMap_poleGlueingMap_iff φ X r).2 hφ
  seam := seam
  collapse := collapse
  injective_seam := injective_seam
  collapse_seam := collapse_seam
  bijOn_collapse := bijOn_collapse_compl_range_seam
  contMDiffOn_collapse := contMDiffOn_collapse_compl_range_seam
  preservesAt_collapse _ hy := preservesAt_collapse_of_notMem_range_seam hy
  exists_polar := exists_polar_collapse
  continuous_pinch := continuous_pinchMap_collapse
  mem_points_iff y :=
    ⟨fun hy => ⟨((hY y).1 hy).1, (mem_points_markedPoleSphere φ X r).2 (Or.inr ((hY y).1 hy).2)⟩,
      fun hy => (hY y).2 ⟨hy.1, ((mem_points_markedPoleSphere φ X r).1 hy.2).resolve_left
        (collapse_notMem_poles hy.1)⟩⟩
  ray_eq y x hyx :=
    ⟨collapseFrame y.1, collapseFrame_apply ((hY y.1).1 y.2).1, by
      have hx : x.1 ∉ poles := by
        rw [← hyx]
        exact collapse_notMem_poles ((hY y.1).1 y.2).1
      rw [ray_markedPoleSphere_of_notMem_poles φ X r x hx, ← hyx]
      exact hr y.1 y.2⟩
  lagrangian_eq := (map_comap_pinch_eq_span _ (fun _ => rfl) _).symm

/-- **The sphere glued at its two poles is the torus**: the torus with the Lagrangian subgroup
spanned by the first winding class is the glueing of the sphere marked at its two poles with
respect to the glueing map at the poles, under the conditions on the marked points and rays of
`BordismB.SphereTorus.torusGlueing`. -/
theorem isGlueing_markedPoleSphere (hφ : planeRay φ = planeRay 0)
    (hY : ∀ y, y ∈ Y ↔ y ∉ Set.range seam ∧ collapse y ∈ X)
    (hr : ∀ y ∈ Y, Module.Ray.map (collapseFrame y) (r' y) = r (collapse y)) :
    (markedPoleSphere φ X r).IsGlueing (northPoint φ X r) (southPoint φ X r) poleGlueingMap
      (markedTorusWith Y r') :=
  ⟨torusGlueing φ X r Y r' hφ hY hr⟩

/-- The torus without marked points is the glueing of the sphere marked at its two poles only,
for every choice of the unused rays. -/
theorem isGlueing_markedPoleSphere_empty :
    (markedPoleSphere 0 ∅ r).IsGlueing (northPoint 0 ∅ r) (southPoint 0 ∅ r) poleGlueingMap
      (markedTorusWith ∅ r') :=
  isGlueing_markedPoleSphere 0 ∅ r ∅ r' rfl (fun y => by simp) fun y hy => absurd hy (by simp)

end BordismB.SphereTorus
