/-
The two coordinates of the plane, as a surface.
-/
import Canon.FactorizationHomology.Surface

/-!
# Coordinates on the plane

The plane, as a framed or oriented surface in any universe, is homeomorphic to the product
`ℝ × ℝ` by its two coordinates.  The homeomorphism is used to write down real functions on the
plane and points of it.
-/

universe u

namespace FactorizationHomology

namespace Surface

/-- The plane, as a surface, is homeomorphic to the product `ℝ × ℝ` by its two coordinates. -/
noncomputable def planeHomeo (s : Bool) : Surface.plane.{u} s ≃ₜ ℝ × ℝ :=
  (ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans
    (({ toFun := Orthant.val
        invFun := fun y => ⟨y, fun i hi => absurd hi (Finset.notMem_empty i)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Orthant.continuous_val
        continuous_invFun := Continuous.subtype_mk continuous_id _ } :
      Orthant ∅ ≃ₜ EuclideanSpace ℝ (Fin 2)).trans
      ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans (Homeomorph.piFinTwo fun _ => ℝ)))

/-- The plane has a point. -/
theorem nonempty_plane (s : Bool) : Nonempty (Surface.plane.{u} s) :=
  ⟨(planeHomeo s).symm (0, 0)⟩

end Surface

end FactorizationHomology
