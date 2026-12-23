import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.SurgerySide
import Canon.LMO.Invariant.Proofs
import Canon.Lemmas.LMO.RationalSeries
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior

/-!
# Invariance of the Århus integral from that of the LMO invariant

Given the closing theorem — the closure of a string link is, on the reduced chord diagrams, the
final integral of the closed link — the terms of the Århus integral
are those of the series `Ω` divided by powers of the order of the first homology. So the Århus
integral is an invariant of rational homology spheres with rational coefficients, and is
invariant under Kirby moves.

## Main results

* `Aarhus.exists_omegaSeries_component_eq`: the terms of a value.
* `Aarhus.integral_eq_of_homeomorphPreserves`: invariance.
* `Aarhus.exists_baseChange_eq_of_isValue`: rationality.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

variable {m m' : ℕ} {T : TangleB m 0} {T' : TangleB m' 0}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
  {M M' : BordismB.ClosedOrientedManifold 3}

variable
  (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K)

include hC

/-- **The terms of a value.** A value computed from `T` and `L` has the terms of the series `Ω`
of a Morse link isotopic to `L`, divided by powers of the order of the first homology. -/
theorem exists_omegaSeries_component_eq (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) :
    ∃ (D : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hD : D.toLink.IsMorse)
      (hS : Kirby.IsSurgery D.toSphere M.carrier M.orientation),
      ∀ n, GradedCompletion.component _ n (integral T L) =
        (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ ^ n •
          GradedCompletion.component _ n (LMO.omegaSeries M D hD hS) := by
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  refine ⟨⟨D, L.framing⟩, hDm, isSurgery_of_isotopicB hD hM, fun n => ?_⟩
  have hmat : (Knot.IntFramedLink.toSphere ⟨D, L.framing⟩).toLink.linkingMatrix L.framing =
      L.toSphere.toLink.linkingMatrix L.framing := linkingMatrix_eq_of_isotopicB hD
  have hint : integral T (⟨D, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) = integral T L := by
    unfold integral preIntegral matrixOf
    rw [hmat]
  have hord : (L.toSphere.toLink.linkingMatrix L.framing).det.natAbs =
      Manifold3.firstHomologyOrder M.carrier :=
    (natAbs_det_linkingMatrix (isRationalHomologySphere_of_isSurgery hdet hM) hM).1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LMO.component_omegaSeries, if_pos rfl, pow_zero, one_smul,
      component_zero_integral]
  rw [LMO.component_omegaSeries, if_neg hn, omega_eq_smul hDm
      (hC hT (closesTo_of_isotopicB hTL hD))
      (isGaussian_of_closesTo hC hT (closesTo_of_isotopicB hTL hD))
      (by rwa [hmat]) (fun ε _ => straightStrand_spec hC ε) n,
    map_smul, LMO.omegaSeries.topPart_toTruncated, hint, hmat, hord, smul_smul, ← mul_pow,
    inv_mul_cancel₀, one_pow, one_smul]
  rw [← hord]
  exact_mod_cast Int.natAbs_ne_zero.2 hdet

/-- Values for manifolds related by an orientation-preserving homeomorphism are equal. -/
theorem integral_eq_of_homeomorphPreserves
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (hdet' : (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) (hT' : T'.IsMorse)
    (hTL' : T'.ClosesTo L'.toLink)
    (hf : ∃ f : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation f) :
    integral T L = integral T' L' := by
  obtain ⟨D, hD, hS, h⟩ := exists_omegaSeries_component_eq hC hdet hM hT hTL
  obtain ⟨D', hD', hS', h'⟩ := exists_omegaSeries_component_eq hC hdet' hM' hT' hTL'
  have hord : Manifold3.firstHomologyOrder M.carrier = Manifold3.firstHomologyOrder M'.carrier := by
    obtain ⟨f, -⟩ := hf
    exact Nat.card_congr ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo f)).toLinearEquiv.toEquiv)
  refine GradedCompletion.ext fun n => ?_
  rw [h, h', hord, LMO.component_omegaSeries, LMO.component_omegaSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos rfl, if_pos rfl]
  rw [if_neg hn, if_neg hn, (LMO.omega_eq_of_homeomorphPreserves_proved n (Nat.pos_of_ne_zero hn)).2
    _ _ D.toSphere D'.toSphere D D' hD hD' (isotopicB_refl _) (isotopicB_refl _) M.carrier M.orientation
      M'.carrier M'.orientation hS hS' hf]

/-- The value does not depend on the string link. -/
theorem integral_eq_of_closesTo {T₁ : TangleB m 0}
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) (hT₁ : T₁.IsMorse) (hTL₁ : T₁.ClosesTo L.toLink) :
    integral T L = integral T₁ L := by
  obtain ⟨N, hN⟩ := exists_closedOrientedManifold_isSurgery L
  exact integral_eq_of_homeomorphPreserves hC hdet hdet hN hN hT hTL hT₁ hTL₁
    ⟨Homeomorph.refl _, Manifold.Orientation.homeomorphPreserves_id N.orientation⟩

/-- **Rationality.** A value of the Århus integral has rational coefficients. -/
theorem exists_baseChange_eq_of_isValue {z : Space.Completed ℂ} (hz : IsValue M z) :
    ∃ x : Space.Completed ℚ, Space.Completed.baseChange (algebraMap ℚ ℂ) x = z := by
  obtain ⟨k, F, S, hdet, hM, hS, hSF, rfl⟩ := hz
  obtain ⟨D, hD, hSD, h⟩ := exists_omegaSeries_component_eq hC hdet hM hS hSF
  obtain ⟨q, hq⟩ := LMO.exists_baseChange_eq_omegaSeries M D hD hSD
  refine ⟨GradedCompletion.mk (Space.degreePart ℚ) fun n =>
    ⟨(Manifold3.firstHomologyOrder M.carrier : ℚ)⁻¹ ^ n • GradedCompletion.component _ n q,
      Submodule.smul_mem _ _ (GradedCompletion.component_mem n q)⟩,
    GradedCompletion.ext fun n => ?_⟩
  rw [Space.Completed.component_baseChange, GradedCompletion.component_mk, h, ← hq,
    Space.Completed.component_baseChange, map_smulₛₗ]
  simp

end Aarhus

end
