/-
Surgery presentations of three-manifolds with framed loops.
-/
import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Surgery presentations of manifolds with framed loops

A link with framed loops beside it presents a closed oriented three-manifold with framed loops, if
surgery on the link gives the manifold and carries the loops to those of the manifold.

## Main definitions

* `HandleCalculus.IsPairPresentation`: a link with loops is glued onto a manifold with loops.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

/-- The link `F` with the framed loops `K` is glued onto the manifold `Y` with the framed loops
`T`, the loop `i` of `T` being read as the loop `e i` of `K`. -/
def IsPairPresentation (Y : ClosedOrientedManifold 3) {m : ℕ}
    (T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier) (F K : SpatialFramedLink)
    (e : Fin m ≃ Fin K.numComponents) : Prop :=
  Disjoint K.toFramedLink.image F.toFramedLink.image ∧
    ∃ (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : SphereThree → Y.carrier)
      (σ : Fin F.numComponents → ℝ × ℂ → Y.carrier),
      F.toLink.HasTubeFramings τ F.framingNumber ∧
        F.toLink.IsSurgeryGluing Y.orientation τ ψ σ ∧
        ∀ i t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band (e i) t) = T i t

end HandleCalculus

end
