/-
The elements `Ω_n` of a framed link of nonzero determinant as classes of the Århus integral.
-/
import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.OmegaValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaUnique

/-!
# `Ω_n` and the Århus integral in the library of spatial framed links

For a framed link of nonzero linking determinant the element `Ω_n` is `|det| ^ n` times the class
of the Århus integral of any Morse string link closing to it. So when `Ω_n` of a link is the product
of those of others, in every degree, and the determinants multiply, the integrals multiply.

## Main results

* `Aarhus.isOmega_integral`
* `Aarhus.integral_eq_mul_prod`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Aarhus

open Jacobi Canon.FiniteType

variable {m : ℕ} {T : TangleB m 0}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {F : Canon.SpatialFramedLink} {e : Fin m ≃ Fin F.numComponents}

/-- `Ω_n` is `|det| ^ n` times the class of the Århus integral. -/
theorem isOmega_integral (hl : L.toLink = Knot.Link.ofPeriodOne F.toLink e)
    (hf : ∀ i, L.framing i = F.framingNumber (e i)) (h0 : F.linkingMatrix.det ≠ 0)
    (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) (n : ℕ) :
    Canon.FiniteType.LMO.IsOmega n F (Space.truncatedEquiv ℂ n
      ((F.linkingMatrix.det.natAbs : ℂ) ^ n •
        Space.Completed.toTruncated ℂ n (integral T L))) := by
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  have hmat : (Knot.IntFramedLink.toSphere ⟨D, L.framing⟩).toLink.linkingMatrix L.framing =
      L.toSphere.toLink.linkingMatrix L.framing := linkingMatrix_eq_of_isotopicB hD
  have hdet : (L.toSphere.toLink.linkingMatrix L.framing).det = F.linkingMatrix.det := by
    rw [Knot.IntFramedLink.linkingMatrix_eq_submatrix hl hf, Matrix.det_submatrix_equiv_self]
  have hint : integral T (⟨D, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) = integral T L := by
    unfold integral preIntegral matrixOf
    rw [hmat]
  have hω := omega_eq_smul (L := ⟨D, L.framing⟩) hDm
    (isReducedClosure_of_closesTo hT (closesTo_of_isotopicB hTL hD))
    (isGaussian_of_closesTo isReducedClosure_of_closesTo hT (closesTo_of_isotopicB hTL hD))
    (by rwa [hmat, hdet]) (fun ε _ => straightStrand_spec isReducedClosure_of_closesTo ε) n
  rw [hint, hmat, hdet] at hω
  rw [← hω]
  refine LMO.isOmega_omega_of_isotopicB n (LMO.isIotaValue_iotaClass_modifiedIntegral n) hDm
    (e := e) ⟨Equiv.refl _, fun _ => false, ?_, fun i => hf i⟩
  exact (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => by rw [hl]; rfl)).trans hD

/-- If the elements `Ω_n` of a link are the products of those of others, and so is the absolute
determinant, then the Århus integral is the product of theirs. -/
theorem integral_eq_mul_prod {k : ℕ} {G : Canon.SpatialFramedLink}
    {U : Fin k → Canon.SpatialFramedLink} (hG : G.linkingMatrix.det ≠ 0)
    (hmul : G.linkingMatrix.det.natAbs =
      F.linkingMatrix.det.natAbs * ∏ i, (U i).linkingMatrix.det.natAbs)
    (hΩ : ∀ (n : ℕ) (x : TruncatedTrivalentAlgebra ℂ n)
      (y : Fin k → TruncatedTrivalentAlgebra ℂ n),
      Canon.FiniteType.LMO.IsOmega n F x → (∀ i, Canon.FiniteType.LMO.IsOmega n (U i) (y i)) →
        Canon.FiniteType.LMO.IsOmega n G (x * ∏ i, y i))
    {a b : Space.Completed ℂ} {u : Fin k → Space.Completed ℂ}
    (hb : ∀ n, Canon.FiniteType.LMO.IsOmega n F (Space.truncatedEquiv ℂ n
      ((F.linkingMatrix.det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n b)))
    (hu : ∀ i n, Canon.FiniteType.LMO.IsOmega n (U i) (Space.truncatedEquiv ℂ n
      (((U i).linkingMatrix.det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n (u i))))
    (ha : ∀ n, Canon.FiniteType.LMO.IsOmega n G (Space.truncatedEquiv ℂ n
      ((G.linkingMatrix.det.natAbs : ℂ) ^ n • Space.Completed.toTruncated ℂ n a))) :
    a = b * ∏ i, u i := by
  refine GradedCompletion.ext fun n => ?_
  rw [← LMO.omegaSeries.topPart_toTruncated, ← LMO.omegaSeries.topPart_toTruncated]
  refine congrArg _ (smul_right_injective (Space.Truncated ℂ n)
    (pow_ne_zero n (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hG) :
      (G.linkingMatrix.det.natAbs : ℂ) ≠ 0)) ((Space.truncatedEquiv ℂ n).injective ?_))
  refine (ha n).unique (?_)
  convert hΩ n _ _ (hb n) (fun i => hu i n) using 1
  rw [← map_prod, ← map_mul, hmul, Finset.prod_smul, smul_mul_smul_comm, Finset.prod_pow,
    map_mul, map_prod]
  push_cast
  rw [mul_pow]

end Aarhus

end
