/-
Surgery presentations of one homology sphere give one class.
-/
import Canon.Bordism.Basic
import Canon.Kirby.Surgery
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.HomologySphere

/-!
# Classes of homology spheres from surgery presentations

A second presentation of a homology sphere, up to oriented homeomorphism, presents a homology
sphere of the same class.
-/

open scoped Manifold
open Metric (sphere)

namespace Export

/-- Let `M` be an oriented integral homology 3-sphere obtained by surgery on the framed link `L`
and suppose that every closed oriented 3-manifold obtained by surgery on `L'` has an
orientation-preserving homeomorphism onto `M`. Then some oriented integral homology 3-sphere
obtained by surgery on `L'` has the class of `M` under orientation-preserving homeomorphism: an
orientation-preserving homeomorphism carries it onto `M`.

Catalogue: qt-thm-w-export-exists-toclass-eq -/
theorem exists_homeoClass_eq {m m' : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m')
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hL : Kirby.IsSurgery L M.carrier M.orientation)
    (h : ∀ X : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L' X.carrier X.orientation →
      ∃ f : X.carrier ≃ₜ M.carrier, X.orientation.HomeomorphPreserves M.orientation f) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
        Kirby.IsSurgery L' N.carrier N.orientation ∧
        ∃ f : N.carrier ≃ₜ M.carrier, N.orientation.HomeomorphPreserves M.orientation f :=
  sorry

end Export
