/-
The rational surgery formula for a knot.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Dependence
import Canon.Aarhus.Proofs.RationalSurgery.KnotIntegral
import Canon.Aarhus.Proofs.ValueExistence
import Canon.Lemmas.Aarhus.SeriesPairingValues
import Canon.Lemmas.Aarhus.SurgeryIntegral

/-!
# The rational surgery formula for a knot

The Gaussian integral of a chain on a knot is an invertible series times the surgery pairing of
the knot. The other factors of the value see the chain alone, so the value divided by the pairing
does not depend on the knot.

## Main results

* `Aarhus.exists_mul_surgeryPairing`: the integral of a chain on a knot.
* `Aarhus.mul_surgeryPairing_eq`: the formula.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Kontsevich GradedCompletion

variable {p : ℕ} {q : ℤ} {c t : ℂ}

/-- The pairing of a knot with the surgery kernel, glued before wheeling. -/
theorem component_kernelPairing_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hc : c = (q : ℂ) / p) (ht : t = (p : ℂ)⁻¹ ∨ t = -(p : ℂ)⁻¹) (n : ℕ) :
    component (Space.degreePart ℂ) n (seriesPairing (knotOpenIntegral K)
        (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential (-(q : ℂ) / (2 * p)))) =
      ∑ e ∈ Finset.range (4 * n + 1), component (Space.degreePart ℂ) n
        (surgeryGlue c t (atColour ℂ 0 (component _ e (knotSeries K)))) := by
  obtain ⟨G, hG, hGmap, hGfull⟩ := exists_surgerySeries p t ht
  rw [← map_symmetricKnotSeries, ← hGfull,
    component_seriesPairing_strutExponential (atColour_symmetricKnotSeries_mem_strutFreePart K) hG,
    hGmap, show -2 * (-(q : ℂ) / (2 * p)) = c by rw [hc]; ring]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  rw [← wheelingMap_component_knotSeries]
  have hspan := mem_span_legsOnVertices_of_atColour (component_mem e (knotSeries K))
    (atColour_knotSeries_mem_strutFreePart K e)
  generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) e
    (knotSeries K) = y at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, -, rfl⟩ := hx
    exact (surgeryGlue_atColour c t (Submodule.subset_span ⟨D, hD, rfl, rfl⟩)).symm
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul r u _ hu => simp only [map_smul, hu]

/-- High terms of the series of a knot do not reach a degree of the gluing. -/
theorem component_surgeryGlue_eq_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {e n : ℕ} (h : 4 * n < e) :
    component (Space.degreePart ℂ) n
      (surgeryGlue c t (atColour ℂ 0 (component _ e (knotSeries K)))) = 0 := by
  have hzero : component (Space.degreePart ℂ) n
      (glueSeries (strutPairing (surgeryWeights c)) (surgeryWheels t) (atColour ℂ (0 : Colour 2)
        (component _ e (symmetricKnotSeries K)))) = 0 :=
    component_glueSeries_atColour_eq_zero (component_surgeryWheels_mem t) h (component_mem e _)
      (atColour_symmetricKnotSeries_mem_strutFreePart K e)
  refine Eq.trans (congrArg _ ?_) hzero
  rw [← wheelingMap_component_knotSeries]
  have hspan := mem_span_legsOnVertices_of_atColour (component_mem e (knotSeries K))
    (atColour_knotSeries_mem_strutFreePart K e)
  generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) e
    (knotSeries K) = y at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, -, rfl⟩ := hx
    exact surgeryGlue_atColour c t (Submodule.subset_span ⟨D, hD, rfl, rfl⟩)
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, hu, hv]
  | smul r u _ hu => simp only [map_smul, hu]

/-- **The integral of a chain on a knot** is an invertible series that does not see the knot
times the surgery pairing of the knot. -/
theorem exists_mul_surgeryPairing {l : ℕ} (hq : q ≠ 0) (a : Fin (l + 1) → ℤ)
    (hreg : Matrix.IsChainRegular a)
    (hs : Matrix.chainState a 0 0 = p ∧ Matrix.chainState a 1 0 = q ∨
      Matrix.chainState a 0 0 = -(p : ℤ) ∧ Matrix.chainState a 1 0 = -q) :
    ∃ κ : Space.Completed ℂ, IsUnit κ ∧
      ∀ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        gaussianIntegral (complexChain a) (wheeledKnotChain a K) =
          κ * surgeryPairing (knotOpenIntegral K) p q := by
  obtain ⟨κ, hκ, hX⟩ :=
    exists_component_gaussianIntegral_wheeledKnotChain a (isUnit_det_complexChain a hreg)
  obtain ⟨h00, -, h0l⟩ := complexChain_inv_apply a hreg
  have hsymm : ((complexChain a)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, ((Matrix.chain_isSymm a).map _).eq]
  have hc : (complexChain a)⁻¹ 0 0 = (q : ℂ) / p := by
    rw [h00]
    rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', neg_div_neg_eq]
  have ht : -(complexChain a)⁻¹ (Fin.last l) 0 = (p : ℂ)⁻¹ ∨
      -(complexChain a)⁻¹ (Fin.last l) 0 = -(p : ℂ)⁻¹ := by
    rw [hsymm.apply, h0l]
    rcases neg_one_pow_eq_or ℂ l with e' | e' <;> rcases hs with ⟨e, -⟩ | ⟨e, -⟩ <;>
      simp [e, e', div_eq_inv_mul, inv_neg]
  refine ⟨κ * Ring.inverse (thetaExp (-1 / (48 * p * q))),
    hκ.mul (IsUnit.ringInverse (isUnit_thetaExp _)), fun K => ?_⟩
  rw [← map_symmetricKnotSeries, surgeryPairing, seriesPairing_inverseWheels_mul_scaledWheels
      (atColour_symmetricKnotSeries_mem_strutFreePart K) hq, mul_assoc,
    ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ (isUnit_thetaExp _), one_mul]
  change _ = κ * seriesPairing (knotOpenIntegral K) _
  refine GradedCompletion.ext fun n => ?_
  rw [hX K n]
  simp only [component_mul _ κ, component_kernelPairing_knot K hc ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun e _ he => ?_).symm
  rw [component_surgeryGlue_eq_zero K (by simp only [Finset.mem_range] at he; omega), mul_zero]

/-- The surgery pairing of the unknot is a unit. -/
theorem isUnit_surgeryPairing {U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hU : U.IsUnknot) (p : ℕ) {q : ℤ} (hq : q ≠ 0) :
    IsUnit (surgeryPairing (knotOpenIntegral U) p q) := by
  rw [← map_symmetricKnotSeries, surgeryPairing, seriesPairing_inverseWheels_mul_scaledWheels
    (atColour_symmetricKnotSeries_mem_strutFreePart U) hq]
  refine (isUnit_thetaExp _).mul ?_
  change IsUnit (seriesPairing (knotOpenIntegral U) _)
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  rw [knotOpenIntegral_of_isUnknot U hU,
    component_seriesPairing (FullOpenSpace.component_wheels_mem ℂ)
      (component_surgeryKernel_mem p _), Finset.sum_range_one, component_zero_mul,
    component_zero_mul, component_strutExponential, FullOpenSpace.wheels, component_zero_exp,
    component_zero_exp, component_scaledWheels, FullOpenSpace.wheels, component_zero_exp]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, mul_one]
  rw [innerProduct_one_one, Space.vertexProj_of_mem ℂ _ (Space.one_mem_trivalentPart ℂ)]

variable
  (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K)
  (H₀ : ChordDiagram.Space.Completed ℂ 2)
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            ChordDiagram.Space.Completed.connectedSum (Fin.last n)
              (framedIntegral.expTheta ((b : ℂ) / 2))
              (ChordDiagram.Space.Completed.graft i
                (ChordDiagram.Space.Completed.connectedSum 0
                  (Ring.inverse (finalFramedIntegral hump 0)) H₀) (framedLinkIntegral L)))

include hC hH hI in
/-- A value of a rational surgery, read off the integral of a chain on the knot. -/
theorem exists_smul_toTruncated_eq {l : ℕ} (a : Fin (l + 1) → ℤ)
    (hreg : Matrix.IsChainRegular a)
    (hpa : (p : ℤ) = Matrix.chainState a 0 0 ∧ q = Matrix.chainState a 1 0 ∨
      (p : ℤ) = -Matrix.chainState a 0 0 ∧ q = -Matrix.chainState a 1 0) (n : ℕ) :
    ∃ A : Space.Truncated ℂ n, ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3) (z : Space.Completed ℂ),
      T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          ((Matrix.chain a).det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n z =
            A * Space.Completed.toTruncated ℂ n
              (gaussianIntegral (complexChain a) (wheeledKnotChain a K)) := by
  refine ⟨(-complexChain a).det ^ n •
    (Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot 1))) ^
        ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).posInertia *
      Ring.inverse (LMO.omega.iotaClass ℂ n (LMO.modifiedIntegral (LMO.omega.unknot (-1)))) ^
        ((Matrix.chain a).map (Int.cast : ℤ → ℝ)).negInertia), fun K T M z hT hM hz => ?_⟩
  obtain ⟨L, -, hmat, hL, hLZ⟩ := exists_chainLink _ hI K T hT a hpa hM
  have hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 := by
    rw [hmat, Matrix.det_chain a hreg]
    exact hreg.1
  obtain ⟨S, hS₀, hSL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  obtain ⟨m, N, U, hN, hNM, hU, hUN, rfl⟩ := hz
  rw [integral_eq_of_homeomorphPreserves hC hN hdet hNM hL hU hUN hS₀ hSL
      ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id M.orientation⟩, ← hmat,
    smul_toTruncated_integral hC hS₀ hSL hdet n, hLZ, hmat,
    iotaClass_chainSeries a K hH (isUnit_det_complexChain a hreg) n, mul_smul_comm,
    smul_mul_assoc]

include hC hH hI in
/-- **The rational surgery formula for a knot.** The value of the unknot is a hypothesis. -/
theorem mul_surgeryPairing_eq
    (hlens : ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
      (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      K.IsUnknot → 1 ≤ p → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z → z = lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4))
    (K U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
    (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ)
    (hU : U.IsUnknot) (hp : 1 ≤ p) (hq : q ≠ 0) (hpq : IsCoprime (p : ℤ) q)
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
      (fun _ => q) M.orientation)
    (hz : IsValue M z) :
    IsUnit (surgeryPairing (knotOpenIntegral U) p q) ∧
      z * surgeryPairing (knotOpenIntegral U) p q =
        surgeryPairing (knotOpenIntegral K) p q *
          (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) := by
  refine ⟨isUnit_surgeryPairing hU p hq, ?_⟩
  obtain ⟨l, a, hreg, hs⟩ := Matrix.exists_chain_fraction p q hq (by omega) hpq
  have hpa : (p : ℤ) = Matrix.chainState a 0 0 ∧ q = Matrix.chainState a 1 0 ∨
      (p : ℤ) = -Matrix.chainState a 0 0 ∧ q = -Matrix.chainState a 1 0 :=
    hs.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => by omega
  obtain ⟨κ, hκ, hX⟩ := exists_mul_surgeryPairing hq a hreg hs
  obtain ⟨T', M', hT', hM', -, z', hz'⟩ := exists_dehnSurgery_isValue U hp hpq
  have hz'' := hlens U T' M' p q z' hU hp hpq hT' hM' hz'
  have hne : (Matrix.chain a).det.natAbs ≠ 0 := by
    rw [natAbs_det_chain hreg (hs.imp And.left And.left)]
    omega
  have hcross : z * (κ * surgeryPairing (knotOpenIntegral U) p q) =
      z' * (κ * surgeryPairing (knotOpenIntegral K) p q) := by
    rw [← hX, ← hX]
    refine GradedCompletion.ext fun n => ?_
    obtain ⟨A, hA⟩ := exists_smul_toTruncated_eq hC H₀ hH hI a hreg hpa n
    have e₁ := hA K T M z hT hM hz
    have e₂ := hA U T' M' z' hT' hM' hz'
    have h : ((Matrix.chain a).det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n
          (z * gaussianIntegral (complexChain a) (wheeledKnotChain a U)) =
        ((Matrix.chain a).det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n
          (z' * gaussianIntegral (complexChain a) (wheeledKnotChain a K)) := by
      rw [map_mul, map_mul, ← smul_mul_assoc, ← smul_mul_assoc, e₁, e₂]
      ring
    have h' := congrArg (LMO.omegaSeries.topPart ℂ n)
      (smul_right_injective _ (pow_ne_zero n (Nat.cast_ne_zero.2 hne)) h)
    rwa [LMO.omegaSeries.topPart_toTruncated, LMO.omegaSeries.topPart_toTruncated] at h'
  rw [← hz'']
  refine hκ.mul_left_cancel ?_
  linear_combination hcross

end Aarhus

end
