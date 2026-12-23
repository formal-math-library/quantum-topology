/-
Every closed connected oriented 3-manifold as surgery on an evenly framed closed braid.
-/
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Basic
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold

/-!
# Surgery on evenly framed closed braids

A closed connected oriented 3-manifold is surgery on a link with even framings, and by Alexander's
theorem the link is a closed braid.

## Main results

* `Export.ClosureSurgery.exists_even_presented`
-/

open Canon

namespace Export.ClosureSurgery

/-- **Every closed connected oriented 3-manifold is presented by an evenly framed braid.** -/
theorem exists_even_presented (X : BordismB.ClosedOrientedManifold 3) [ConnectedSpace X.carrier] :
    ∃ (n : ℕ) (β : Canon.BraidGroup n) (φ : Fin n → ℤ), (∀ i, Even (φ i)) ∧
      X.toOther ∈ presented β φ := by
  have : ConnectedSpace X.toOther.carrier := ‹ConnectedSpace X.carrier›
  obtain ⟨L₀, h₀⟩ := X.toOther.exists_isPresentedBy
  obtain ⟨L, hL, heven⟩ := ClosedOrientedManifold.IsPresentedBy.exists_even_framings L₀
  obtain ⟨N, ⟨F, hLF, hF⟩, hNX⟩ := hL h₀
  obtain ⟨n, β, f, hf⟩ := Canon.BraidGroup.exists_isLabelledClosure F
  refine ⟨n, β, fun p => F.framingNumber (f p), fun p => ?_,
    ⟨F.toLink, F.framing, F.isFraming, F.framing, F.isFraming, f, hf, fun _ => rfl,
      N, ⟨F, SpatialFramedLink.isIsotopicUnoriented_refl F, hF⟩, hNX⟩⟩
  obtain ⟨e, s, hs⟩ := hLF.exists_linkingMatrix_eq
  obtain ⟨k, hk⟩ := e.surjective (f p)
  have h := heven k
  rwa [← one_mul (L.linkingMatrix k k), ← Units.val_one, ← Int.units_mul_self (s k), ← hs k k, hk,
    SpatialFramedLink.linkingMatrix, dif_pos rfl] at h

end Export.ClosureSurgery
