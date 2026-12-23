/-
The evaluation and coevaluation spin bordisms.
-/
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BentFrames

/-!
# Evaluation and coevaluation

The bent cylinder over a spin surface, with a product spin structure whose turns are trivial, is a
spin bordism from the disjoint union of the opposite surface and the surface to the empty one, and,
read the other way, from the empty surface to that of the surface and the opposite one.

## Main definitions

* `BordismB.ExtendedSpinSurface.reverse S`: the opposite spin surface.
* `BordismB.ExtendedSpinBordism.evaluation S q`, `BordismB.ExtendedSpinBordism.coevaluation S q`
-/

open scoped Manifold ContDiff
open Module Set Function

noncomputable section

namespace BordismB

/-- The cylinder over a surface read from the empty one to the surface and its opposite, of
weight `0`. -/
def ExtendedBordismB.coevaluation (S : ExtendedSurface) :
    ExtendedBordismB ExtendedSurface.empty (S.sum S.reverse) where
  toBordismB := (BordismB.cylinder S.surface).bendIn
  weight := 0

/-- The opposite spin surface. -/
def ExtendedSpinSurface.reverse (S : ExtendedSpinSurface) : ExtendedSpinSurface :=
  ⟨S.toExtendedSurface.reverse, reverseSpin S.spin⟩

/-- Frames exist only over points. -/
theorem isSpinRestriction_of_isEmpty {A B P : ClosedOrientedManifold 2} [IsEmpty P.carrier]
    (W : BordismB A B) (c : EuclideanHalfSpace 1 × P.carrier → W.carrier) (s : ℝ)
    (q : Manifold.RigidSpinStructure W.orientation)
    (σ : Manifold.RigidSpinStructure P.orientation) : W.IsSpinRestriction c s q σ :=
  fun p _ _ => isEmptyElim p.1.1

namespace ExtendedSpinBordism

variable {S : ExtendedSpinSurface}
  {q : Manifold.RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}

/-- The evaluation: the bent cylinder with such a structure. -/
def evaluation (h : IsBentProduct S.spin q) :
    ExtendedSpinBordism (S.reverse.disjointUnion S) ExtendedSpinSurface.empty :=
  BordismB.ExtendedSpinBordism.mk
    (toExtendedBordismB := ExtendedBordismB.evaluation S.toExtendedSurface)
    (spin := q)
    (restricts_in :=
        IsSpinRestriction.elimCollar
          ((cylinder S.toExtendedSurface.surface).bendOut.isLocalDiffeomorph_inCollar.contMDiff.of_le
            (by simp))
          (ExtendedSpinSurface.comap_inl_disjointUnion S.reverse S)
          (ExtendedSpinSurface.comap_inr_disjointUnion S.reverse S)
          h.isSpinRestriction_outCollar h.1.isSpinRestriction_inCollar)
    (restricts_out :=
        haveI : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
          ExtendedSurface.isEmpty_surface_empty
        isSpinRestriction_of_isEmpty _ _ _ _ _)

/-- The coevaluation: the cylinder bent the other way. -/
def coevaluation (h : IsBentProduct S.spin q) :
    ExtendedSpinBordism ExtendedSpinSurface.empty (S.disjointUnion S.reverse) :=
  BordismB.ExtendedSpinBordism.mk
    (toExtendedBordismB := ExtendedBordismB.coevaluation S.toExtendedSurface)
    (spin := q)
    (restricts_in :=
        haveI : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
          ExtendedSurface.isEmpty_surface_empty
        isSpinRestriction_of_isEmpty _ _ _ _ _)
    (restricts_out :=
        IsSpinRestriction.elimCollar
          ((cylinder S.toExtendedSurface.surface).bendIn.isLocalDiffeomorph_outCollar.contMDiff.of_le
            (by simp))
          (ExtendedSpinSurface.comap_inl_disjointUnion S S.reverse)
          (ExtendedSpinSurface.comap_inr_disjointUnion S S.reverse)
          h.1.isSpinRestriction_outCollar h.isSpinRestriction_inCollar)

end ExtendedSpinBordism

end BordismB

end
