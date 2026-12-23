/-
The rational surgery formula for the Århus integral, from its parts.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainOmega
import Canon.Aarhus.Proofs.RationalSurgery.Dependence
import Canon.Aarhus.Proofs.RationalSurgery.UnknotChain
import Canon.Aarhus.Proofs.ValueExistence
import Canon.Lemmas.LMO.UnknotSeries

/-!
# The rational surgery formula

Existence is that of values. Equal knot integrals give equal values by the chains of meridians.
For the unknot the chain closes like the wheeled series of the chain of Hopf links, so its element
`Ω_n` is that of the lens space.

## Main results

* `Aarhus.eq_lens_of_isUnknot`: the value of a surgery on the unknot.
* `Aarhus.integral_rationalSurgery_of`: the three parts.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Kontsevich

/-- The final integral of the unknot with framing zero. -/
theorem framedLinkIntegral_of_isUnknot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) :
    framedLinkIntegral ⟨K, fun _ => 0⟩ = finalFramedIntegral hump 0 :=
  framedLinkIntegral_eq_finalFramedIntegral _
    (hK.trans Invariance.unknot_isotopic_hump) Invariance.isMorse_hump

variable
  (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K)
  (H : ChordDiagram.Space.Completed ℂ 2)
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            ChordDiagram.Space.Completed.connectedSum (Fin.last n)
              (framedIntegral.expTheta ((b : ℂ) / 2))
              (ChordDiagram.Space.Completed.graft i H (framedLinkIntegral L)))
  (hclose : ∀ {l : ℕ} (a : Fin (l + 1) → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)),
      framedLinkIntegral L = chainSeries H a (finalFramedIntegral hump 0) → ClosesLikeChain a L)

include hC hI hclose in
/-- **The value of a rational surgery on the unknot.** -/
theorem eq_lens_of_isUnknot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ)
    (z : Space.Completed ℂ) (hK : K.IsUnknot) (hp : 1 ≤ p) (hpq : IsCoprime (p : ℤ) q)
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) M.orientation)
    (hz : IsValue M z) : z = lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4) := by
  have hU := fun ε (_ : ε = 1 ∨ ε = -1) => closesLikeChain_unknot H hclose ε
  -- every presentation by a chain gives the same answer
  obtain ⟨l, a, hdet, hpa, hchain⟩ : ∃ (l : ℕ) (a : Fin (l + 1) → ℤ),
      (Matrix.chain a).det.natAbs = p ∧
      ((p : ℤ) = Matrix.chainState a 0 0 ∧ q = Matrix.chainState a 1 0 ∨
        (p : ℤ) = -Matrix.chainState a 0 0 ∧ q = -Matrix.chainState a 1 0) ∧
      ∀ (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)),
        ClosesLikeChain a L → L.toSphere.toLink.linkingMatrix L.framing = Matrix.chain a →
        ∀ n, LMO.omega n L = (p : ℂ) ^ n • Space.Completed.toTruncated ℂ n
          (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) := by
    rcases eq_or_ne q 0 with rfl | hq
    · obtain rfl : p = 1 := by
        have := Int.isCoprime_iff_nat_coprime.1 hpq
        simpa using this
      refine ⟨1, ![0, 0], ?_, Or.inr ?_, fun L h hmat n => ?_⟩
      · simp [Matrix.det_fin_two, Matrix.chain]
      · simp [Matrix.chainState]
      · have hl : lensPairing 1 = 1 :=
          (Jacobi.isUnit_wheelsPairing 1).mul_right_cancel (by
            rw [Jacobi.lensPairing_mul_wheelsPairing_one, Nat.cast_one, inv_one, one_mul])
        rw [omega_chain_zero_zero h hmat hU n, hl, show dedekindSum 0 1 = 0 by
          simp [dedekindSum]]
        simp [thetaExp_zero]
    · obtain ⟨l, a, hreg, hs⟩ := Matrix.exists_chain_fraction p q hq (by omega) hpq
      refine ⟨l, a, natAbs_det_chain hreg (hs.imp And.left And.left),
        hs.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => by omega, fun L h hmat n => ?_⟩
      exact omega_eq_smul_lens h hmat hU hreg hp hs n
  obtain ⟨L, hfr, hmat, hL, hLZ⟩ := exists_chainLink H hI K T hT a hpa hM
  rw [framedLinkIntegral_of_isUnknot hK] at hLZ
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  set L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1) := ⟨D, L.framing⟩
  have hmat' : L'.toSphere.toLink.linkingMatrix L'.framing = Matrix.chain a :=
    (linkingMatrix_eq_of_isotopicB hD).trans hmat
  have hclosed : ClosesLikeChain a L' := hclose a L' (by
    rw [← hLZ, framedLinkIntegral_eq_finalFramedIntegral L hD hDm,
      framedLinkIntegral_eq_finalFramedIntegral L' (Knot.Link.IsotopicB.refl _) hDm])
  have hdet' : (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0 := by
    rw [hmat']
    omega
  obtain ⟨S, hS₀, hSL⟩ := TangleB.exists_isMorse_closesTo L'.toLink
  obtain ⟨m, N, U, hN, hNM, hU', hUN, rfl⟩ := hz
  rw [integral_eq_of_homeomorphPreserves hC hN hdet' hNM (isSurgery_of_isotopicB hD hL) hU' hUN
    hS₀ hSL ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id M.orientation⟩]
  refine GradedCompletion.ext fun n => ?_
  have h := (omega_eq_smul (L := L') hDm (hC hS₀ hSL) (isGaussian_of_closesTo hC hS₀ hSL)
    hdet' (fun ε _ => straightStrand_spec hC ε) n).symm.trans (hchain L' hclosed hmat' n)
  rw [hmat', hdet] at h
  have h' := congrArg (LMO.omegaSeries.topPart ℂ n)
    (smul_right_injective _ (pow_ne_zero n (Nat.cast_ne_zero.2 (by omega : p ≠ 0))) h)
  rwa [LMO.omegaSeries.topPart_toTruncated, LMO.omegaSeries.topPart_toTruncated] at h'

include hC hI hclose in
/-- **The rational surgery formula**, from the closing theorem, the value of a
meridian and the closing of a chain on the unknot. -/
theorem integral_rationalSurgery_of :
    (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (p : ℕ) (q : ℤ),
      1 ≤ p → IsCoprime (p : ℤ) q →
        ∃ (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3),
          T.IsZeroFramed ∧
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
              (fun _ => q) M.orientation ∧
            Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ ∃ z, IsValue M z) ∧
    (∀ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (T' : Knot.Tube K'.toSphere) (M M' : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ)
        (z z' : Space.Completed ℂ),
      1 ≤ p → q ≠ 0 → IsCoprime (p : ℤ) q → T.IsZeroFramed → T'.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' (fun _ => (p : ℤ))
          (fun _ => q) M'.orientation →
        Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩ =
            Kontsevich.framedLinkIntegral ⟨K', fun _ => 0⟩ →
          IsValue M z → IsValue M' z' → z = z') ∧
    ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      K.IsUnknot → 1 ≤ p → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          z = lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4) :=
  ⟨fun K _ _ hp hpq => exists_dehnSurgery_isValue K hp hpq,
    fun K K' T T' M M' p q z z' hp hq hpq hT hT' hM hM' hKK hz hz' =>
      eq_of_rationalSurgery hC H hI K K' T T' M M' p q z z' hp hq hpq hT hT' hM hM' hKK
        hz hz',
    eq_lens_of_isUnknot hC H hI hclose⟩

end Aarhus

end
