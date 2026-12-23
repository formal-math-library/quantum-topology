/-
Two balls and the neck as fillings of two spheres.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model

/-!
# Two balls and the neck

Two spheres are filled by two balls and by the neck, without links and with weight zero.

## Main definitions

* `Canon.SpinTQFT.sphereEnds`: two round spheres with their only Lagrangian subspace.
* `Canon.SpinTQFT.balls`, `Canon.SpinTQFT.neck`: the two fillings.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SpinTQFT

open SphereCurves (sphere₂)

/-- Two round spheres with their only Lagrangian subspace. -/
@[reducible]
def sphereEnds : BordismB.ExtendedSurface :=
  BordismB.ExtendedSurface.ofOther (Neck.sphere.disjointUnion Neck.sphere)

/-- An empty surface as two. -/
def emptyPair : (ClosedOrientedManifold.empty 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    ((ClosedOrientedManifold.empty 2).disjointUnion (ClosedOrientedManifold.empty 2)).carrier :=
  (Diffeomorph.sumEmpty (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞).symm

/-- The two balls as a bordism from the empty surface to two spheres. -/
@[reducible]
def ballsBordism : Bordism (ClosedOrientedManifold.empty 2) (sphere₂.disjointUnion sphere₂) :=
  (BallArc.bordism.sum BallArc.bordism).precomp emptyPair fun x => isEmptyElim x

/-- The two balls, of weight zero and without a link. -/
@[reducible]
def balls : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    sphereEnds.toOther where
  bordism := ballsBordism
  weight := 0
  link := FramedLink.emptyLink _ _
  link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- The neck, of weight zero and without a link. -/
@[reducible]
def neck : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    sphereEnds.toOther where
  bordism := Neck.shell
  weight := 0
  link := FramedLink.emptyLink _ _
  link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

end Canon.SpinTQFT

end
