/-
Disjoint homotopic incompressible surfaces are isotopic: statement.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation
import Canon.Topology.Isotopy
import Mathlib.Topology.Homotopy.Path

/-!
# Moving a disjoint image of an incompressible surface back by an isotopy
-/

open Metric

namespace Export

/-- **Waldhausen.** Let `M` be a closed connected orientable irreducible 3-manifold and `S` a
compact connected two-sided surface without boundary in it that is injective on fundamental
groups and is not a 2-sphere. Let `g` be a homeomorphism of `M` with a homotopy from the identity
whose track of the base point `x₀` has a given class `p`. If `S` and `g(S)` are disjoint then a
homeomorphism `φ` isotopic to the identity carries `g(S)` onto `S`; so `g(S)` is ambient isotopic
to `S`.

Catalogue: qt-thm-w-export-exists-image-eq-of-disjoint -/
theorem exists_image_eq_of_disjoint {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (hor : Nonempty (TopManifold.Orientation 3 M))
    (hirr : Manifold3.IsIrreducible M) {S : Set M} (hS : TopManifold.IsClosedManifold 2 S)
    (hS₂ : Manifold3.IsTwoSided S) (hconn : IsConnected S) (hinj : Manifold3.IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {g : M ≃ₜ M} {x₀ : M}
    {p : Path.Homotopic.Quotient x₀ (g x₀)}
    (hp : ∃ H : ContinuousMap.Homotopy (ContinuousMap.id M) (g : C(M, M)),
      Path.Homotopic.Quotient.mk (H.evalAt x₀) = p)
    (hd : Disjoint S (g '' S)) :
    ∃ φ : M ≃ₜ M, (Homeomorph.refl M).IsotopicB φ ∧ φ '' (g '' S) = S :=
  sorry

end Export
