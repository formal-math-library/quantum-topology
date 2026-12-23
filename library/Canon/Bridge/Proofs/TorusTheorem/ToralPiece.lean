/-
Toral pieces under homeomorphisms.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.IncompressibleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel

/-!
# Toral pieces under homeomorphisms

Being a toral piece is a property of the homeomorphism type.

## Main results

* `TorusTheorem.isToralPiece_of_homeomorph`
-/

open Set Canon
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace TorusTheorem

/-- A space homeomorphic to a toral piece is one. -/
theorem isToralPiece_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : IsToralPiece X) (e : X ≃ₜ Y) : IsToralPiece Y := by
  have := h.compactSpace
  have := h.connectedSpace
  have hb : e '' manifoldBoundary 3 X = manifoldBoundary 3 Y := image_manifoldBoundary e
  refine ⟨e.compactSpace, e.surjective.connectedSpace e.continuous,
    h.isOrientableManifold.of_homeomorph e, h.isIrreducible.of_homeomorph e,
    hb ▸ h.boundary_nonempty.image e, ?_, hb ▸ h.isPi1Injective.image e⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hb.superset hy
  obtain ⟨φ⟩ := h.nonempty_torus x hx
  have hc := e.image_connectedComponentIn hx
  rw [hb] at hc
  exact ⟨((Homeomorph.setCongr hc).symm.trans (e.image _).symm).trans φ⟩

end TorusTheorem
