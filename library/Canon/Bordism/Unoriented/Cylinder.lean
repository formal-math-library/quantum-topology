/-
The cylinder over a closed manifold and the bordism attached to a diffeomorphism.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Bordism.CylinderCollar
import Canon.Bordism.Unoriented.Relabel
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# The cylinder over a closed manifold

For a closed manifold `M` of dimension `m`, the cylinder `[0, 1] × M` is a bordism from `M` to
`M`: it represents the identity of `M` in the unoriented bordism category.  Reading the outgoing
end through a diffeomorphism `f : M ≃ N` gives the bordism from `M` to `N` attached to `f`.

## Main definitions

* `Unoriented.BordismB.cylinder M`: the cylinder `[0, 1] × M`, a bordism from `M` to `M`.
* `Unoriented.BordismB.cylinderDiffeomorph M`: the identity map from the carrier of the cylinder, a
  manifold modelled on the half-space of dimension `m + 1`, to the product manifold `[0, 1] × M`.
* `Unoriented.BordismB.ofDiffeo f`: the bordism from `M` to `N` attached to a diffeomorphism
  `f : M ≃ N`.

## Implementation notes

The segment is written first, as for the oriented cylinder of `Canon.Bordism.Cylinder`.

The product `[0, 1] × M` is a manifold modelled on `[0, ∞) × ℝ^m`; the carrier of the cylinder is
the same space with its charts composed with the identification of `[0, ∞) × ℝ^m` with the
half-space of dimension `m + 1` (`Manifold.ProdOverHalfSpace`).
-/

namespace Unoriented

open scoped ContDiff Topology Manifold
open Set Manifold _root_.BordismB

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- The cylinder over a closed manifold `M`, a bordism from `M` to `M`.  Its manifold is the
product `[0, 1] × M`, segment first.  The incoming end is `{0} × M`, with collar
`(t, x) ↦ (t / (1 + 2 t), x)`; the outgoing end is `{1} × M`, with collar
`(t, x) ↦ (1 - t / (1 + 2 t), x)`. -/
def cylinder (M : ClosedManifold m) : BordismB M M where
  carrier := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × M.carrier)
  inCollar := cylinderInCollar M.carrier
  outCollar := cylinderOutCollar M.carrier
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (isLocalDiffeomorph_cylinderInCollar_halfSpace m)
      (isLocalDiffeomorph_cylinderOutCollar_halfSpace m)
  injective_collar := Manifold.injective_elimCollar
      injective_cylinderInCollar
      injective_cylinderOutCollar
      disjoint_range_cylinderCollars
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      (boundary_cylinder_halfSpace m)

/-- The identity map from the carrier of the cylinder over `M`, a manifold modelled on the
half-space of dimension `m + 1`, to the product manifold `[0, 1] × M`, as a diffeomorphism. -/
def cylinderDiffeomorph (M : ClosedManifold m) :
    (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ (Icc (0 : ℝ) 1 × M.carrier) :=
  (Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × M.carrier) ∞).symm

/-- The bordism from `M` to `N` attached to a diffeomorphism `f : M ≃ N`: the cylinder
`[0, 1] × M` whose outgoing end `{1} × M` is parametrised by `N` through `f`, so that its
out-collar is `(t, y) ↦ (1 - t / (1 + 2 t), f⁻¹ y)`. -/
def ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) : BordismB M N :=
  (cylinder M).relabelOut f

end BordismB

end

end Unoriented
