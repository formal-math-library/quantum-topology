/-
The parity of the charges of a nonsingular vector field on a surgery presentation: proof.
-/
import Canon.Export.Surgery.TwoDvdOfHasCharge.Statements
import Canon.Bridge.Proofs.Export.Surgery.ChargeParity

/-!
# Parity of charges: proof
-/

open scoped Manifold ContDiff
open Metric

namespace Export

/-- The charges of a nowhere-vanishing field have the parity of one plus the linking numbers with
the other components.

Route: `Export.isCharge_of_isChargeField` compares the glued field of the charges with a charge of
the earlier development on a reading of the tube in space, and there the parity is
`Canon.SpatialFramedLink.two_dvd_of_hasCharge`: the frame of a charge field is odd on meridians
and framed on longitudes, and the parity of a frame is a combination of linking numbers. -/
theorem spatialFramedLink_two_dvd_of_hasCharge_proved {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (Tb : Knot.Tube L.toLink.toSphere)
    (hT : ∀ i, ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, P 0 t = L.toLink.toSphere i t) ∧ (∀ t, P 1 t = Tb i (t, 1)) ∧
        P.sphereLinkingNumber 0 1 = L.framing i)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (k : Fin n → ℤ) (hk : HasCharges o Tb φ u k) (i : Fin n) :
    (2 : ℤ) ∣ k i + 1 + ∑ j ∈ Finset.univ.erase i, L.toLink.linkingNumber i j := by
  obtain ⟨hmap, -, v, K, T', u₀, u₁, G, hG, hv, hdir, hu₀, hu₁, hglue, -⟩ := hk
  obtain ⟨a, ha⟩ := isCharge_of_isChargeField hmap hv hdir hu₀ hu₁ hglue hG i
  have hs : ∑ j, L.toLink.toSphere.sphereLinkingNumber i j =
      ∑ j ∈ Finset.univ.erase i, L.toLink.linkingNumber i j := by
    rw [← Finset.sum_erase (a := i) (s := Finset.univ)
      (Knot.Link.sphereLinkingNumber_self L.toLink.toSphere i)]
    exact Finset.sum_congr rfl fun j _ => Knot.Link.sphereLinkingNumber_toSphere _ i j
  rw [hs] at ha
  exact ⟨a + 1 + ∑ j ∈ Finset.univ.erase i, L.toLink.linkingNumber i j, by linarith⟩

end Export
