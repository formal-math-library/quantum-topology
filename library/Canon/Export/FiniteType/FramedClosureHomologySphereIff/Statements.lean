/-
When surgery on a framed closed braid gives an integral homology sphere.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Bordism.Basic
import Canon.Export.FiniteType.CrossingCount
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Kirby.Surgery
import Canon.Knot.LinkingNumber
import Canon.Manifold3.HomologySphere
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Homology spheres by surgery on framed closed braids

Surgery on the closure of a framed braid gives an integral homology sphere exactly when the
matrix of its framings and linking numbers is unimodular.
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- Label the positions of a braid `β` by the components of its closure, all of the finite set
`κ` occurring, frame the positions by `φ`, and let `A` have at each component the framing of its
positions and twice off the diagonal the crossing counts. Then the framed closure exists, `A` is
its linking matrix, surgery on it exists, the first homology of a result of surgery is the
cokernel of `A`, and the result is an integral homology 3-sphere exactly when the determinant
of `A` is `1` or `-1`.

Catalogue: qt-thm-w-export-exists-isclosureclass-iff -/
theorem framedBraidClosure_homologySphere_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (β : BraidGroup n) (lab : Fin n → κ) (hsurj : Function.Surjective lab)
    (hlab : ∀ p q, lab p = lab q ↔ (BraidGroup.toPerm n β).SameCycle p q)
    (φ : Fin n → ℤ) (A : Matrix κ κ ℤ) (hdiag : ∀ p, A (lab p) (lab p) = φ p)
    (hoff : ∀ j k, j ≠ k → 2 * A j k = crossingCount β lab s(j, k)) :
    (∃ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p)) ∧
      ∀ (m : ℕ) (g : Fin n → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough β g L.toLink ∧
           ∀ p, L.framing (g p) = φ p) →
          (∃ e : Fin m ≃ κ, (∀ p, e (g p) = lab p) ∧
              L.toLink.linkingMatrix L.framing = A.submatrix e e) ∧
            (∃ M : BordismB.ClosedOrientedManifold 3,
              Kirby.IsSurgery L M.carrier M.orientation) ∧
            ∀ M : BordismB.ClosedOrientedManifold 3, Kirby.IsSurgery L M.carrier M.orientation →
              Nonempty ((AlgebraicTopology.singularHomologyB ℤ 1).obj (TopCat.of M.carrier) ≃ₗ[ℤ]
                  ((κ → ℤ) ⧸ LinearMap.range A.mulVecLin)) ∧
                (Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ↔ A.det = 1 ∨ A.det = -1) :=
  sorry

end Export
