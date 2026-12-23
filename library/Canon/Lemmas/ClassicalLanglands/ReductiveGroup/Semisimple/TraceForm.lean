import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility

/-!
# The trace form of a representation

The trace form of a representation of an affine group, on the tangent vectors at the unit, is
invariant under the points of the group.

## Main result

* `HopfAlgebra.traceForm_lieAdjointRepresentation`
-/

open WithConv

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The trace form of a representation is invariant under the points. -/
theorem traceForm_lieAdjointRepresentation (M : FDComod k H) (g : WithConv (H →ₐ[k] k))
    (ξ η : PointDerivation k H) :
    LieModule.traceForm k (PointDerivation k H) M (lieAdjointRepresentation k H g ξ)
        (lieAdjointRepresentation k H g η) =
      LieModule.traceForm k (PointDerivation k H) M ξ η := by
  let p : Module.End k M := M.toRightComodule.convAction (toConv g.ofConv.toLinearMap)
  let q : Module.End k M := M.toRightComodule.convAction (toConv (pointInv g.ofConv).toLinearMap)
  have hqp : q * p = 1 := by
    rw [← map_mul, ← AlgHom.toLinearMap_convMul (toConv (pointInv g.ofConv)) g,
      show toConv (pointInv g.ofConv) * g = 1 from inv_mul_cancel g, AlgHom.toLinearMap_convOne,
      map_one]
  have h : ∀ ζ, FDComod.lieAction M (lieAdjointRepresentation k H g ζ) =
      p * FDComod.lieAction M ζ * q := fun ζ => by
    change M.toRightComodule.convAction
        (toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.ofConv ζ))) =
      p * M.toRightComodule.convAction (toConv (PointDerivation.toForm k H ζ)) * q
    rw [PointDerivation.toConv_toForm_adjoint, map_mul, map_mul]
  rw [LieModule.traceForm_apply_apply, LieModule.traceForm_apply_apply]
  change LinearMap.trace k M (FDComod.lieAction M (lieAdjointRepresentation k H g ξ) *
      FDComod.lieAction M (lieAdjointRepresentation k H g η)) =
    LinearMap.trace k M (FDComod.lieAction M ξ * FDComod.lieAction M η)
  rw [h, h, show p * FDComod.lieAction M ξ * q * (p * FDComod.lieAction M η * q) =
    p * (FDComod.lieAction M ξ * (q * p) * FDComod.lieAction M η * q) by noncomm_ring,
    LinearMap.trace_mul_comm, hqp, mul_one, mul_assoc _ q p, hqp, mul_one]

end HopfAlgebra
