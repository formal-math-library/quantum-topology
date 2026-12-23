import Canon.Bridge.Proofs.Export.Waldhausen.DisjointSurfaces
import Canon.Export.Waldhausen.DisjointImageIsotopic.Statements

/-!
# Disjoint homotopic incompressible surfaces are isotopic: proof
-/

namespace Export

-- the order on sets is reached by the paths that the statement uses
attribute [local instance 10000] ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot

/-- Proof of `Export.exists_image_eq_of_disjoint`.

Route: the closed manifold is orientable through degree-one charts by
`Export.isOrientableManifold_three_of_orientation` and irreducible by
`Manifold3.IsIrreducible.toOther`; Moise's smoothing is `Canon.IsIrreducible.exists_smoothModel`;
the track of the homotopy fixes loop classes by `Export.isLoopTrack_evalAt`; Waldhausen's
proposition 5.4 is `Canon.exists_image_eq_of_disjoint` of the other part of the library. All these are
assembled in `Export.exists_isotopic_image_eq_of_disjoint`. -/
theorem exists_image_eq_of_disjoint_proved {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) (hor : Nonempty (TopManifold.Orientation 3 M))
    (hirr : Manifold3.IsIrreducible M) {S : Set M} (hS : TopManifold.IsClosedManifold 2 S)
    (hS₂ : Manifold3.IsTwoSided S) (hconn : IsConnected S) (hinj : Manifold3.IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {g : M ≃ₜ M} {x₀ : M}
    {p : Path.Homotopic.Quotient x₀ (g x₀)}
    (hp : ∃ H : ContinuousMap.Homotopy (ContinuousMap.id M) (g : C(M, M)),
      Path.Homotopic.Quotient.mk (H.evalAt x₀) = p)
    (hd : Disjoint S (g '' S)) :
    ∃ φ : M ≃ₜ M, (Homeomorph.refl M).IsotopicB φ ∧ φ '' (g '' S) = S :=
  let ⟨H, _⟩ := hp
  exists_isotopic_image_eq_of_disjoint hM hor hirr hS₂ hS hconn hinj hsph H hd

end Export
