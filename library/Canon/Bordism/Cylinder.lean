/-
The cylinder over a closed oriented manifold and the bordism attached to a diffeomorphism.
-/
import Canon.Bordism.Basic
import Canon.Bordism.CylinderCollar
import Canon.Bordism.Relabel
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# The cylinder over a closed oriented manifold

For a closed oriented manifold `M` of dimension `m`, the cylinder `[0, 1] × M` is a bordism from
`M` to `M`: it represents the identity of `M` in the bordism category.  Reading the outgoing end
through an orientation-preserving diffeomorphism `f : M ≃ N` gives the bordism from `M` to `N`
attached to `f` (Carqueville–Runkel, (2.17)).

## Main definitions

* `BordismB.cylinder M`: the cylinder `[0, 1] × M`, a bordism from `M` to `M`.
* `BordismB.cylinderDiffeomorph M`: the identity map from the carrier of the cylinder, a manifold
  modelled on the half-space of dimension `m + 1`, to the product manifold `[0, 1] × M`.
* `BordismB.ofDiffeo f hf`: the bordism from `M` to `N` attached to an orientation-preserving
  diffeomorphism `f : M ≃ N`.

## Implementation notes

The segment is written first.  With this order the product of the standard orientation of
`[0, 1]` and the orientation of `M` is the orientation for which the collar of `{0} × M` preserves
orientation and the collar of `{1} × M` reverses it, as the definition of a bordism requires.  The
source writes the factors in the other order, `M × [0, 1]`.

The product `[0, 1] × M` is a manifold modelled on `[0, ∞) × ℝ^m`; the carrier of the cylinder is
the same space with its charts composed with the identification of `[0, ∞) × ℝ^m` with the
half-space of dimension `m + 1` (`Manifold.ProdOverHalfSpace`).
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The cylinder over a closed oriented manifold `M`, a bordism from `M` to `M`.  Its manifold is
the product `[0, 1] × M`, segment first, with the product of the standard orientation of the
segment and the orientation of `M`.  The incoming end is `{0} × M`, with collar
`(t, x) ↦ (t / (1 + 2 t), x)`; the outgoing end is `{1} × M`, with collar
`(t, x) ↦ (1 - t / (1 + 2 t), x)`. -/
def cylinder (M : ClosedOrientedManifold m) : BordismB M M where
  carrier := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × M.carrier)
  orientation :=
    Manifold.ProdOverHalfSpace.orientation m ((Manifold.Orientation.icc 0 1).prod M.orientation)
  inCollar := cylinderInCollar M.carrier
  outCollar := cylinderOutCollar M.carrier
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_cylinderInCollar_halfSpace m
  injective_inCollar := injective_cylinderInCollar
  preserves_inCollar := preserves_cylinderInCollar_halfSpace m M.orientation
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_cylinderOutCollar_halfSpace m
  injective_outCollar := injective_cylinderOutCollar
  reverses_outCollar := reverses_cylinderOutCollar_halfSpace m M.orientation
  disjoint_range := disjoint_range_cylinderCollars
  boundary_eq := boundary_cylinder_halfSpace m

/-- The identity map from the carrier of the cylinder over `M`, a manifold modelled on the
half-space of dimension `m + 1`, to the product manifold `[0, 1] × M`, as a diffeomorphism. -/
def cylinderDiffeomorph (M : ClosedOrientedManifold m) :
    (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier) :=
  (Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × M.carrier) ∞).symm

/-- The bordism from `M` to `N` attached to an orientation-preserving diffeomorphism `f : M ≃ N`:
the cylinder `[0, 1] × M` whose outgoing end `{1} × M` is parametrised by `N` through `f`, so
that its out-collar is `(t, y) ↦ (1 - t / (1 + 2 t), f⁻¹ y)`. -/
def ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : BordismB M N :=
  (cylinder M).relabelOut f hf

end BordismB
