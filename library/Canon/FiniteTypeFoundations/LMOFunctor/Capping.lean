/-
Closed manifolds obtained from cobordisms between discs by capping with a ball.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Euclidean

/-!
# Capping a cube with a ball

A cobordism from `F_0` to `F_0` has a sphere as boundary. Gluing a 3-ball to it gives a closed
oriented 3-manifold: for a Lagrangian cobordism, an integral homology sphere, whose invariants
are those of the cobordism.

## Main definitions

* `FiniteTypeFoundations.Cobordism.IsCappedBy M N`: the closed oriented manifold `N` is `M` capped
  with a ball.
-/

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

namespace Cobordism

/-- The map `i` of `M` into `N` keeps the orientation over one open set of three-space: a smooth
parametrisation of `N` which is positive lies in the image of `M` and is positive there. -/
def IsPositiveAlong (M : Cobordism 0 0) (N : BordismB.ClosedOrientedManifold 3)
    (i : C(M.carrier, N.carrier)) : Prop :=
  ∃ (U : Set Space) (ψ : Space → M.carrier) (hψ : ContinuousOn ψ U),
    IsOpen U ∧ U.Nonempty ∧ IsOpenEmbedding (U.domRestrict ψ) ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (i ∘ ψ) U ∧
    (∀ q ∈ U, (Manifold.Orientation.euclidean 3).PreservesAt N.orientation (i ∘ ψ) q) ∧
    ∀ q ∈ U, ∃ h : ψ q ∈ TopManifold.manifoldInterior 3 M.carrier,
      HasSimplexClass hψ (ψ q) spaceOrientation
        ((homologyAlong.map ℤ (Subtype.val : TopManifold.manifoldInterior 3 M.carrier → M.carrier)
          continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom
            (M.orientation.toFun ⟨ψ q, h⟩).val)

/-- The closed oriented smooth manifold `N` is the cobordism `M` from `F_0` to `F_0` **capped with
a 3-ball**: copies of `M` and of the closed ball cover `N` and meet exactly in `∂M`, which is the
boundary sphere of the ball, and the copy of `M` keeps its orientation: over some open set of
three-space a smooth parametrisation of `N` which is positive lies in the copy of `M` and is
positive there.

See more: chm-functorial-lmo-invariant p.13
See more: chm-functorial-lmo-invariant p.19
Convention: a relation, unique up to orientation-preserving homeomorphism as homeomorphisms of the sphere extend over the ball; orientations are compared over one open set, `M` being connected. -/
def IsCappedBy (M : Cobordism 0 0) (N : BordismB.ClosedOrientedManifold 3) : Prop :=
  ∃ (i : C(M.carrier, N.carrier)) (j : C(Metric.closedBall (0 : Space) 1, N.carrier)),
    IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
    range i ∩ range j = i '' range M.param ∧
    range i ∩ range j = j '' {x | ‖(x : Space)‖ = 1} ∧
    M.IsPositiveAlong N i

end Cobordism

end FiniteTypeFoundations

end
