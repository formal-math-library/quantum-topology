import Canon.Aarhus.Proofs.Assembly.Class
import Canon.Aarhus.Proofs.Gaussianity.Linking
import Canon.Lemmas.Aarhus.StraightStrand
import Canon.Lemmas.Kirby.SurgeryIsotopy

/-!
# String links that close to a framed link

Isotopies of the underlying link keep the linking matrix, the results of surgery and the closings.
Given the closing theorem — the closure of a string link is, on the reduced chord diagrams, the
final integral of the closed link — the symmetrised integral of a string link is Gaussian with the
linking matrix of the link to which it closes.

## Main results

* `Aarhus.isGaussian_of_closesTo`: the symmetrised integral is Gaussian.
* `Aarhus.component_zero_integral`: the term of degree zero of the Århus integral.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

variable {m : ℕ} {T : TangleB m 0}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {M : BordismB.ClosedOrientedManifold 3}

/-- Being a reduced closure depends on the link up to isotopy only. -/
theorem IsReducedClosure.of_isotopicB
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsReducedClosure T K) (hi : K.IsotopicB K') : IsReducedClosure T K' := by
  obtain ⟨Y, h1, h2⟩ := h
  exact ⟨Y, h1, h2.trans (Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic hi)⟩

/-- An isotopy of the underlying link keeps the linking matrix. -/
theorem linkingMatrix_eq_of_isotopicB
    {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : L.toLink.IsotopicB D) :
    (Knot.IntFramedLink.toSphere ⟨D, L.framing⟩).toLink.linkingMatrix L.framing =
      L.toSphere.toLink.linkingMatrix L.framing :=
  ((Knot.Link.isotopic_toSphere_iff.2 h).linkingMatrix_eq L.framing).symm

/-- An isotopy of the underlying link keeps the results of surgery. -/
theorem isSurgery_of_isotopicB {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.toLink.IsotopicB D) (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    Kirby.IsSurgery (Knot.IntFramedLink.toSphere ⟨D, L.framing⟩) M.carrier M.orientation := by
  refine hM.of_isotopicB ⟨Equiv.refl _, fun _ => false, ?_, fun _ => rfl⟩
  refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)).trans
    (Knot.Link.isotopic_toSphere_iff.2 h)
  rfl

/-- A string link closes to every link isotopic to a link to which it closes. -/
theorem closesTo_of_isotopicB {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : T.ClosesTo K) (hi : K.IsotopicB K') : T.ClosesTo K' := by
  obtain ⟨hp, T₁, K₁, h1, h0, h2, h3⟩ := h
  exact ⟨hp, T₁, K₁, h1, h0, hi.symm.trans h2, h3⟩

/-- The term of degree zero of the Århus integral. -/
theorem component_zero_integral (T : TangleB m 0)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    GradedCompletion.component _ 0 (integral T L) = 1 := by
  have h : ∀ ε, GradedCompletion.component _ 0 (Ring.inverse (unknotIntegral ε)) = 1 := fun ε => by
    have := congrArg (GradedCompletion.component (Space.degreePart ℂ) 0)
      (Ring.mul_inverse_cancel _ (isUnit_unknotIntegral ε))
    rwa [GradedCompletion.component_zero_mul, component_zero_unknotIntegral, one_mul,
      GradedCompletion.component_zero_one] at this
  have hp : ∀ (k : ℕ) (x : Space.Completed ℂ), GradedCompletion.component _ 0 x = 1 →
      GradedCompletion.component _ 0 (x ^ k) = 1 := fun k x hx => by
    induction k with
    | zero => rw [pow_zero, GradedCompletion.component_zero_one]
    | succ k ih => rw [pow_succ, GradedCompletion.component_zero_mul, ih, hx, one_mul]
  rw [integral, GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
    hp _ _ (h 1), hp _ _ (h (-1)), component_zero_preIntegral, one_mul, one_mul]

/-- Isotopy of framed links of the sphere is reflexive. -/
theorem isotopicB_refl {k : ℕ}
    (F : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    F.IsotopicB F :=
  ⟨Equiv.refl _, fun _ => false,
    Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl), fun _ => rfl⟩

variable
  (hC : ∀ {k : ℕ} {S : TangleB k 0} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k},
    S.IsMorse → S.ClosesTo K → IsReducedClosure S K)

include hC

/-- `σ Ž(T)` is Gaussian with the linking matrix of the closed link. -/
theorem isGaussian_of_closesTo (hT : T.IsMorse) (hTL : T.ClosesTo L.toLink) :
    IsGaussian (matrixOf L) (symmetrizedIntegral T L.framing) := by
  obtain ⟨D, hD, hDm⟩ := L.toLink.exists_isotopic_isMorse
  have hmat : (Knot.IntFramedLink.toSphere ⟨D, L.framing⟩).toLink.linkingMatrix L.framing =
      L.toSphere.toLink.linkingMatrix L.framing := linkingMatrix_eq_of_isotopicB hD
  have h := isGaussian_of_isReducedClosure (L := ⟨D, L.framing⟩) hTL.1 hT hDm
    (hC hT (closesTo_of_isotopicB hTL hD))
  have e : matrixOf (⟨D, L.framing⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) = matrixOf L := by
    unfold matrixOf
    rw [hmat]
  rwa [e] at h

/-- For the unknots with framing `±1`: the straight strand. -/
theorem straightStrand_spec (ε : ℤ) :
    IsReducedClosure straightStrand (LMO.omega.unknot ε).toLink ∧
      IsGaussian (matrixOf (LMO.omega.unknot ε))
        (symmetrizedIntegral straightStrand (LMO.omega.unknot ε).framing) := by
  refine ⟨hC straightStrand_isMorse straightStrand_closesTo,
    isGaussian_of_closesTo hC straightStrand_isMorse straightStrand_closesTo⟩

end Aarhus

end
