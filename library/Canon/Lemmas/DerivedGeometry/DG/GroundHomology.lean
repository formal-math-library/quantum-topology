import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.Homology

/-!
# The homology in degree zero of the ground ring

## Main results

* `DerivedGeometry.bijective_algebraMap_zeroHomology_groundAlgebra`: it is the ground ring.
-/

universe u

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The homology in degree zero of the ground ring is the ground ring. -/
theorem bijective_algebraMap_zeroHomology_groundAlgebra :
    Function.Bijective (algebraMap k (groundAlgebra k).zeroHomology) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun x => ?_⟩
  · obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hc
    exact hb.symm
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨z.1, congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)⟩

end DerivedGeometry
