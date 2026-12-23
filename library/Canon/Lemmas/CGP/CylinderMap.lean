/-
The cylinder over a closed oriented manifold, with a relabelled incoming end, is a mapping
cylinder.
-/
import Canon.CGP.Cylinder
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderOrientation

/-!
# The cylinder as a mapping cylinder

The identity map of the cylinder `[0, 1] × N` of the library (`BordismB.cylinder`) onto the
product `[0, 1] × N` is a cylinder map in the sense of `CGP.IsCylinderMap`: this ties the
collars written out in that definition to those of `BordismB.cylinder`.  The same holds for the
cylinder whose incoming end is parametrised through an orientation-preserving diffeomorphism
`f : M ≃ N`, which is the bordism underlying the mapping cylinder of `f`.

## Main results

* `CGP.isCylinderMap_cylinder`: the cylinder with the identity.
* `CGP.isCylinderMap_relabelIn_cylinder`: the cylinder relabelled through `f`.
-/

open scoped Manifold ContDiff
open BordismB Set

namespace CGP

/-- The identity map of the cylinder over `N` with its incoming end parametrised through a
diffeomorphism `f : M ≃ N` is a cylinder map over `f`. -/
theorem isCylinderMap_relabelIn_cylinder {m : ℕ} {M N : ClosedOrientedManifold m}
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    IsCylinderMap ((BordismB.cylinder N).relabelIn f hf) f (BordismB.cylinderDiffeomorph N) := by
  refine ⟨preserves_cylinderDiffeomorph N, 1, one_pos, fun p _ => ⟨?_, rfl⟩,
    fun p _ => ⟨?_, rfl⟩⟩
  · exact coe_projIcc_collarProfile p.1
  · exact coe_projIcc_one_sub_collarProfile p.1

/-- The identity map of the cylinder over `N` is a cylinder map over the identity of `N`. -/
theorem isCylinderMap_cylinder {m : ℕ} (N : ClosedOrientedManifold m) :
    IsCylinderMap (BordismB.cylinder N) id (BordismB.cylinderDiffeomorph N) := by
  refine ⟨preserves_cylinderDiffeomorph N, 1, one_pos, fun p _ => ⟨?_, rfl⟩,
    fun p _ => ⟨?_, rfl⟩⟩
  · exact coe_projIcc_collarProfile p.1
  · exact coe_projIcc_one_sub_collarProfile p.1

end CGP
