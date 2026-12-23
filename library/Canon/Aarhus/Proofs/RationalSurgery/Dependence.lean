/-
Rational surgeries on knots with equal integrals have equal values.
-/
import Canon.Aarhus.Proofs.Assembly.Invariance
import Canon.Aarhus.Proofs.RationalSurgery.Chains
import Canon.Lemmas.Tangle.Closure.Existence
import Canon.Manifold3.OrientedSurgery

/-!
# The value of a rational surgery depends on the coefficient and the integral of the knot

The Århus integral of a framed link is read off its linking matrix and its Kontsevich integral.
For a rational surgery these are the matrix of a chain and a function of the integral of the knot
with framing zero.

## Main results

* `Aarhus.smul_toTruncated_integral`: the classes of an integral.
* `Aarhus.integral_eq_of_framedLinkIntegral_eq`: links with equal matrices and integrals.
* `Aarhus.eq_of_rationalSurgery`: knots with equal integrals.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Kontsevich

variable (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K)

include hC

/-- The classes of the integral of a framed link are read off its linking matrix and its
Kontsevich integral. -/
theorem smul_toTruncated_integral {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : TangleB m 0}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) (n : ℕ) :
    ((L.toSphere.toLink.linkingMatrix L.framing).det.natAbs : ℂ) ^ n •
        Space.Completed.toTruncated ℂ n (integral T L) =
      Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot 1))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot (-1)))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
        LMO.omega.iotaClass ℂ n ((List.finRange m).foldr (fun i x =>
          ChordDiagram.Space.Completed.connectedSum i LMO.modifiedIntegral.nu x)
            (framedLinkIntegral L)) := by
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  have hm : (Knot.IntFramedLink.toSphere ⟨D, L.framing⟩).toLink.linkingMatrix L.framing =
      L.toSphere.toLink.linkingMatrix L.framing := linkingMatrix_eq_of_isotopicB hD
  have hint : integral T (⟨D, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) = integral T L := by
    unfold integral preIntegral matrixOf
    rw [hm]
  have h := omega_eq_smul (L := ⟨D, L.framing⟩) hDm (hC hT (closesTo_of_isotopicB hTL hD))
    (isGaussian_of_closesTo hC hT (closesTo_of_isotopicB hTL hD))
    (by rwa [hm]) (fun ε _ => straightStrand_spec hC ε) n
  rw [hint, hm] at h
  rw [← h, LMO.omega, hm,
    FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse (L := ⟨D, L.framing⟩) hDm,
    framedLinkIntegral_eq_finalFramedIntegral L hD hDm]

/-- Framed links with equal linking matrices and equal Kontsevich integrals have equal Århus
integrals. -/
theorem integral_eq_of_framedLinkIntegral_eq {m : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T T' : TangleB m 0}
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) (hT' : T'.IsMorse)
    (hTL' : T'.ClosesTo L'.toLink)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hmat : L'.toSphere.toLink.linkingMatrix L'.framing =
      L.toSphere.toLink.linkingMatrix L.framing)
    (hZ : framedLinkIntegral L' = framedLinkIntegral L) : integral T L = integral T' L' := by
  refine GradedCompletion.ext fun n => ?_
  have h := (smul_toTruncated_integral hC hT hTL hdet n).trans
    ((smul_toTruncated_integral hC hT' hTL' (by rwa [hmat]) n).trans (by rw [hmat, hZ])).symm
  rw [hmat] at h
  have h' := congrArg (LMO.omegaSeries.topPart ℂ n)
    (smul_right_injective _ (pow_ne_zero n (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hdet))) h)
  rwa [LMO.omegaSeries.topPart_toTruncated, LMO.omegaSeries.topPart_toTruncated] at h'

/-- **Rational surgery depends on the integral of the knot.** The value `hI` of a link
with a meridian added is a hypothesis. -/
theorem eq_of_rationalSurgery (H : ChordDiagram.Space.Completed ℂ 2)
    (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            ChordDiagram.Space.Completed.connectedSum (Fin.last n)
              (framedIntegral.expTheta ((b : ℂ) / 2))
              (ChordDiagram.Space.Completed.graft i H (framedLinkIntegral L)))
    (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
    (T' : Knot.Tube K'.toSphere) (M M' : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ)
    (z z' : Space.Completed ℂ) (hp : 1 ≤ p) (hq : q ≠ 0) (hpq : IsCoprime (p : ℤ) q)
    (hT : T.IsZeroFramed) (hT' : T'.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) M.orientation)
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' (fun _ => (p : ℤ))
      (fun _ => q) M'.orientation)
    (hK : framedLinkIntegral ⟨K, fun _ => 0⟩ = framedLinkIntegral ⟨K', fun _ => 0⟩)
    (hz : IsValue M z) (hz' : IsValue M' z') : z = z' := by
  obtain ⟨l, a, ha, hpa⟩ := Matrix.exists_chain_fraction p q hq (by omega) hpq
  have hpa' : (p : ℤ) = Matrix.chainState a 0 0 ∧ q = Matrix.chainState a 1 0 ∨
      (p : ℤ) = -Matrix.chainState a 0 0 ∧ q = -Matrix.chainState a 1 0 :=
    hpa.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => by omega
  obtain ⟨L, -, hmat, hL, hLZ⟩ := exists_chainLink H hI K T hT a hpa' hM
  obtain ⟨L', -, hmat', hL', hLZ'⟩ := exists_chainLink H hI K' T' hT' a hpa' hM'
  have hdet : (Matrix.chain a).det ≠ 0 := by
    rw [Matrix.det_chain a ha]
    omega
  obtain ⟨S, hS₀, hSL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  obtain ⟨S', hS', hSL'⟩ := TangleB.exists_isMorse_closesTo L'.toLink
  obtain ⟨m, N, U, hN, hNM, hU, hUN, rfl⟩ := hz
  obtain ⟨m', N', U', hN', hNM', hU', hUN', rfl⟩ := hz'
  rw [integral_eq_of_homeomorphPreserves hC hN (hmat ▸ hdet) hNM hL hU hUN hS₀ hSL
      ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id M.orientation⟩,
    integral_eq_of_homeomorphPreserves hC hN' (hmat' ▸ hdet) hNM' hL' hU' hUN' hS' hSL'
      ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id M'.orientation⟩]
  exact integral_eq_of_framedLinkIntegral_eq hC hS₀ hSL hS' hSL' (hmat ▸ hdet)
    (hmat'.trans hmat.symm) (by rw [hLZ, hLZ', hK])

end Aarhus

end
