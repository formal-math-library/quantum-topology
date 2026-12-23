/-
The theorem on peripheral systems of knots, read for tubes given with a subset.
-/
import Canon.Bridge.Proofs.Knot.OrientedIsotopy
import Canon.Bridge.Proofs.Knot.PeripheralPair
import Canon.Other.Proofs.Knot.PeripheralSystem.Proofs

/-!
# Peripheral systems determine knots, for topological tubes

The theorem `Canon.knots_determined_by_peripheral_system_proved`, stated
with the meridian, the longitude and the oriented ambient isotopy, for tubes that
are orientation-preserving topological tubes.

## Main results

* `Knot.orientedAmbientIsotopic_iff_of_isTopologicalTube`: such knots are ambient isotopic exactly
  when their groups are isomorphic by an isomorphism respecting the peripheral pairs up to one
  conjugation.
-/

namespace Knot

/-- Tubes that are topological tubes have knots determined by their
peripheral systems. -/
theorem orientedAmbientIsotopic_iff_of_isTopologicalTube
    {K K' : Set Canon.SphereThree} {ν ν' : Canon.SolidTorus → Canon.SphereThree}
    (hν : IsTube K ν) (hν' : IsTube K' ν') (hτ : Canon.IsTopologicalTube ν)
    (hτ' : Canon.IsTopologicalTube ν') (p p' : Circle × Circle) :
    (OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) ↔
      ∃ (φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'))
        (g : FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p')),
        φ (hν.meridian p) = g * hν'.meridian p' * g⁻¹ ∧
          φ (hν.longitude p) = g * hν'.longitude p' * g⁻¹) ∧
    ∀ φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
        FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'),
      φ (hν.meridian p) = hν'.meridian p' →
        φ (hν.longitude p) = hν'.longitude p' →
          OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) := by
  obtain rfl := hν.tubeCore_eq
  obtain rfl := hν'.tubeCore_eq
  obtain ⟨hiff, hex⟩ := Canon.knots_determined_by_peripheral_system_proved hτ hτ' p p'
    (hν.meridian p) (hν.longitude p) (hν'.meridian p') (hν'.longitude p')
    (hν.isPeripheralPair_meridian_longitude hτ p) (hν'.isPeripheralPair_meridian_longitude hτ' p')
  rw [← areAmbientIsotopicOriented_iff]
  exact ⟨hiff, fun φ hμ hl => hex ⟨φ, hμ, hl⟩⟩

end Knot
