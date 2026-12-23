/-
Proof that a tame knot of the 3-sphere is determined by its group and peripheral system.
-/
import Canon.Knot.Peripheral.Statements
import Canon.Bridge.Proofs.Knot.PeripheralSystem
import Canon.Bridge.Proofs.Knot.TopologicalTube

/-!
# Knots are determined by their group and peripheral system: proof
-/

namespace Knot

-- keep the instances on `ℂ` of the statement, which has fewer imports
attribute [local instance 2000] NormedField.toNormedCommRing

/-- Waldhausen's theorem for knots: the oriented knots at the cores of two orientation-preserving
tubes are ambient isotopic exactly when an isomorphism of their groups carries meridian and
longitude to meridian and longitude up to one conjugation.
Route: Waldhausen's theorem on peripheral isomorphisms of irreducible sufficiently large
manifolds, which the published proof cites, is used for exteriors of tubes
(`Canon.IsSmoothTube.exists_exteriorSide`) as
`Canon.Chartwise.isPeripherallyRigid_of_discsRetreat`. It rests on a hierarchy, which ends by
`Canon.Chartwise.not_forall_isStageChain`, on the loop theorem for the surfaces to cut along
(`Canon.exists_dualSurface`), and on the rigidity of surfaces
(`Canon.PolygonScheme.exists_homeomorph_of_boundaryPathIso`) and of balls
(`Canon.Chartwise.IsCompactSide.isPeripherallyRigid_of_sphere_mem_edge`). Rigidity gives the isotopy
by `Canon.areAmbientIsotopicOriented_iff_of_rigid`: the tubes are filled, and the homeomorphism of
the sphere, which preserves orientation, is isotopic to the identity
(`Canon.areAmbientIsotopicOriented_of_exteriorHomeomorph`). All this enters through
`Canon.knots_determined_by_peripheral_system_proved`. Departures: the isomorphism is not realised
by a homotopy equivalence that is then deformed, and a topological tube is first narrowed and made
smooth after an isotopy. A tube preserving orientation in the local degree of `ℝ⁴` is one in the
stereographic chart by `Knot.IsTube.isTopologicalTube`; the two forms of the peripheral pair and
of oriented isotopy are matched by `Knot.IsTube.isPeripheralPair_meridian_longitude` and
`Knot.areAmbientIsotopicOriented_iff`. -/
theorem orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved
    (K K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (_hK : IsTame K)
    (_hK' : IsTame K')
    (ν ν' : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (hν' : IsTube K' ν') (hor : PreservesOrientation ν)
    (hor' : PreservesOrientation ν') (p p' : Circle × Circle) :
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
          OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) :=
  orientedAmbientIsotopic_iff_of_isTopologicalTube hν hν' (hν.isTopologicalTube hor)
    (hν'.isTopologicalTube hor') p p'

end Knot
