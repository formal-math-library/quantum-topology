/-
The step from equal LMO invariants to equal invariants at roots of unity.
-/
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.Universal
import Canon.Bridge.Proofs.Manifold.HomologySphere
import Canon.LMO.Universal
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT.LMO.Proofs
import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.WRT.InterpolatedValues
import Canon.Bridge.Proofs.WRT.Manifold

/-!
# The LMO series and the invariants at roots of unity

Homology spheres with one series `Ω` have the same invariants of Witten, Reshetikhin and Turaev
at all roots of unity, in the sense of the other part of the library.

## Main results

* `WRT.forall_isWRTInvariant_iff_of_omegaSeries_eq`: equal series `Ω` give equal invariants.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Canon Canon.FiniteType Jacobi

/-- Homology spheres with one series `Ω` have the same invariants at all roots of unity in the
other part of the library. -/
theorem forall_isWRTInvariant_iff_of_omegaSeries_eq
    (M M' : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M'.carrier) {k k' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}
    {hL : L.toLink.IsMorse} {hL' : L'.toLink.IsMorse}
    {hS : Kirby.IsSurgery L.toSphere M.carrier M.orientation}
    {hS' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation}
    (h : LMO.omegaSeries M L hL hS = LMO.omegaSeries M' L' hL' hS') (r : ℕ) (z : ℂˣ) (t : ℂ) :
    M.toOther.IsWRTInvariant r z t ↔ M'.toOther.IsWRTInvariant r z t := by
  obtain ⟨⟨Z, hZ⟩, -⟩ := Canon.lmo_universal_finite_type_proved
  set T := Canon.OrientedHomologySphere.ofBundled M hM
  set T' := Canon.OrientedHomologySphere.ofBundled M' hM'
  suffices hz : Z (Quot.mk _ T') = Z (Quot.mk _ T) from
    (Canon.QuantumInvariant.lmoInvariant_determines_unifiedWRTInvariant_proved T T' _ (hZ T)
      (hz ▸ hZ T')).2 r z t
  have hpart : ∀ (N : BordismB.ClosedOrientedManifold 3)
      (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) (l : ℕ)
      (K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l), K.toLink.IsMorse →
      Kirby.IsSurgery K.toSphere N.carrier N.orientation → ∀ n, 1 ≤ n →
        JacobiModule.mapCoeff (algebraMap ℚ ℂ)
            (Z (Quot.mk _ (Canon.OrientedHomologySphere.ofBundled N hN)) n) =
          Space.trivalentEquiv ℂ (LMO.omegaSeries.topPart ℂ n (LMO.omega n K)) := by
    intro N hN l K hK hKS n hn
    obtain ⟨-, A, hA, hAn⟩ := hZ (Canon.OrientedHomologySphere.ofBundled N hN)
    obtain ⟨x, hx, e⟩ := hAn n hn
    exact e.trans
      (LMO.component_eq_topPart LMO.isIotaValue_iotaClass_modifiedIntegral n hK hKS hA hx)
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hZ T').1.trans (hZ T).1.symm
  · refine JacobiModule.mapCoeff_injective (algebraMap ℚ ℂ) ?_
    rw [hpart M' hM' k' L' hL' hS' n hn, hpart M hM k L hL hS n hn]
    have hc := congrArg (fun s : Space.Completed ℂ => PowerSeries.coeff n s.1) h
    simp only [LMO.omegaSeries, PowerSeries.coeff_mk, if_neg (Nat.pos_iff_ne_zero.1 hn)] at hc
    rw [hc]

end WRT

end
