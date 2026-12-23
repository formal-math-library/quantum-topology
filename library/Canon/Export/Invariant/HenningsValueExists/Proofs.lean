/-
A closed connected oriented 3-manifold has a Hennings value: proof.
-/
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Bridge.Proofs.Hennings.SurgeryValue
import Canon.Export.Invariant.HenningsValueExists.Statements

/-!
# Existence of the Hennings invariant: proof

A surgery link exists, a diagram of it has a rotational Gauss code, and its normalised bracket is a
value.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Export

/-- Every connected closed oriented 3-manifold has a Hennings value.

Route: Hennings's existence is the theorem of Lickorish and Wallace
(`Manifold.Orientation.exists_isSurgery`, from the surgery links of the other part of the library) with a
diagram, base points and a code for every framed link (`Hennings.exists_isLinkValue`); the
balancing element is a unit because it is group-like. No departure. -/
theorem isHenningsValue_exists_of_connectedSpace_proved (k : Type*) [Field k] (H : Type*) [Ring H]
    [HopfAlgebra k H] [Module.Finite k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam)
    (hpos : lam v ≠ 0) (hneg : lam (Ring.inverse v) ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      ∃ z, Hennings.IsValue lam G s t v M o z := by
  have hg := hv.isPivotalElem_balancingElement.isGroupLikeElem
  let G : Hˣ := ⟨Hopf.balancingElement k R v, _, hg.mul_antipode_cancel, hg.antipode_mul_cancel⟩
  obtain ⟨n, L, hL⟩ := o.exists_isSurgery finrank_euclideanSpace_fin
  obtain ⟨z, hz⟩ := Hennings.exists_isLinkValue (L := L) (G := G) (hR ▸ hv)
    (hR ▸ (rfl : (G : H) = Hopf.balancingElement k R v)) hlam (mul_ne_zero hpos hneg)
  exact ⟨G, rfl, z, n, L, hL, hz⟩

end Export

end
