import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Basic
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery

/-!
# Manifolds presented by framed closed braids

Every closed connected oriented 3-manifold is the result of surgery on a framed link, and every
link is the closure of a braid; so some braid with one integer at each position presents it.

## Main results

* `Export.ClosureSurgery.exists_mem_presented`
-/

open Canon

namespace Export.ClosureSurgery

/-- **Every closed connected oriented 3-manifold is presented by a framed braid.** -/
theorem exists_mem_presented (X : ClosedOrientedManifold 3) [ConnectedSpace X.carrier] :
    ∃ (n : ℕ) (β : Canon.BraidGroup n) (φ : Fin n → ℤ), X ∈ presented β φ := by
  obtain ⟨N, hN, g, -, -, hg, -⟩ := exists_isSurgeryEquivalent_orientedSphereThree X
  obtain ⟨F, hF⟩ := hN.exists_isSurgeryPresentation
  obtain ⟨n, β, f, hf⟩ := BraidGroup.exists_isLabelledClosure F
  exact ⟨n, β, fun p => F.framingNumber (f p), F.toLink, F.framing, F.isFraming, F.framing,
    F.isFraming, f, hf, fun _ => rfl, N, hF, AreOrientedHomeomorphic.symm ⟨g, hg⟩⟩

end Export.ClosureSurgery
