/-
Mapping cylinders of unoriented bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.CylinderCopy
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Bordism.Unoriented.Cylinder

/-!
# Mapping cylinders of unoriented bordisms in the two parts of the library

The bordism of a diffeomorphism `f : M ≃ N` is `[0, 1] × M` in this library and `M × [0, 1]` in
the other, both left through `f⁻¹` at the outgoing end.  The profiles of the collars differ, so the
exchange of the factors is followed by a diffeomorphism of the segment which makes them agree near
the two ends.

## Main results

* `Unoriented.BordismB.isEquivalent_toOther_ofDiffeo`: the two mapping cylinders are equivalent.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- The mapping cylinder of this library onto `M × [0, 1]`. -/
def ofDiffeoCopyDiffeomorph :
    (ofDiffeo f).toOther.carrier ≃ₘ^∞⟮Canon.collarModel m, Canon.collarModel m⟯
      (M.carrier × Icc (0 : ℝ) 1) :=
  ((ofDiffeo f).toOtherDiffeomorph.symm.trans (cylinderDiffeomorph M)).trans
    ((Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) M.carrier ∞).trans
      ((Diffeomorph.refl (𝓡 m) M.carrier ∞).prodCongr _root_.BordismB.intervalReparam))

/-- **Mapping cylinders in the two parts of the library.**  The bordism attached to a diffeomorphism is the
mapping cylinder of the other part of the library. -/
theorem isEquivalent_toOther_ofDiffeo :
    (ofDiffeo f).toOther.IsEquivalent
      (Canon.UnorientedBordism.cylinder (X := M.toOther) (Y := N.toOther) f) :=
  ⟨ofDiffeoCopyDiffeomorph f,
    fun x => (_root_.BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
      Prod.ext rfl (_root_.BordismB.exists_intervalReparam.choose_spec.2.1 p.2 hp),
    fun x => (_root_.BordismB.eventually_halfLineCoord_le x).mono fun p hp =>
      Prod.ext rfl (_root_.BordismB.exists_intervalReparam.choose_spec.2.2 p.2 hp)⟩

end BordismB

end

end Unoriented
