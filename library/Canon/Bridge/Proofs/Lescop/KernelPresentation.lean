/-
Presentations whose linking matrix kills the vector of ones.
-/
import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.Bridge.Proofs.Kirby.MatrixCongruence
import Canon.Bridge.Proofs.Surgery.CorrespondingMatrix
import Canon.Lemmas.Knot.AlgebraicallySlice.Metabolic
import Canon.Manifold3.AlexanderNorm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# Presentations with the vector of ones in the kernel

A closed connected oriented 3-manifold with positive first Betti number is surgery on a framed
link of the sphere with at least two components whose linking matrix kills `(1, …, 1)`: the
linking matrix of any presentation is singular, a blow-up adds a component, and handle slides and
reversals carry a primitive vector of the kernel to the vector of ones.

These are auxiliary facts for the proof of the theorem on Lescop's invariant with positive first
Betti number; none of them is a notion of a source.

## Main results

* `Matrix.exists_isUnit_det_mulVec_one_eq`: a primitive vector is the image of the vector of ones.
* `Lescop.exists_isSurgery_linkingMatrix_mulVec_one_eq_zero`: the presentations.
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric CategoryTheory AlgebraicTopology

/-- An integer vector on which some functional takes the value one is the image of the vector of
ones under an invertible matrix. -/
theorem Matrix.exists_isUnit_det_mulVec_one_eq {m : ℕ} (u x : Fin (m + 1) → ℤ)
    (h : u ⬝ᵥ x = 1) :
    ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsUnit P.det ∧ P *ᵥ 1 = x := by
  obtain ⟨P, hP, hPx, -⟩ := Matrix.exists_unimodular_of_dotProduct_eq_one u x h
  -- the vector of ones goes to the first unit vector
  set Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => (if i = j then 1 else 0) - (if i ≠ 0 ∧ j = 0 then 1 else 0) with hQ
  have hQdet : Q.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Q fun i j hij => ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [hQ]
    · have hlt : i < j := hij
      simp [hQ, hlt.ne, ((Fin.zero_le i).trans_lt hlt).ne']
  have hQ1 : Q *ᵥ 1 = Pi.single 0 1 := by
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [hQ, Matrix.mulVec, dotProduct]
    · simp [hQ, Matrix.mulVec, dotProduct, hi, Finset.sum_sub_distrib]
  refine ⟨P * Q, by rw [Matrix.det_mul, hQdet, mul_one]; exact hP, ?_⟩
  rw [← Matrix.mulVec_mulVec, hQ1, Matrix.mulVec_single_one]
  exact hPx

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The linking matrix of a presentation of a manifold with positive first Betti number is
singular. -/
theorem det_linkingMatrix_eq_zero_of_one_le_finrank {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) S3 m} {M : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] (hL : Kirby.IsSurgery L M.carrier M.orientation) (x₀ : M.carrier)
    (hb : 1 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) :
    (L.toLink.linkingMatrix L.framing).det = 0 := by
  by_contra h0
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  obtain ⟨φ, -, hφ, hker, -⟩ := hL.exists_linkingPresentation_closedOriented
  have := (Matrix.det_ne_zero_iff_finite_of_presentation _ φ hφ hker).1 h0
  have hfin : Finite (Additive (Abelianization (FundamentalGroup M.carrier x₀))) :=
    Finite.of_equiv _ (_root_.Hurewicz.hurewiczAddEquiv
      (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x₀).toEquiv.symm
  have : Subsingleton (Manifold3.FreeFirstHomology M.carrier x₀) := by
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact (QuotientAddGroup.eq_zero_iff a).2 (isOfFinAddOrder_of_finite a)
  rw [Module.finrank_zero_of_subsingleton] at hb
  omega

/-- **Presentations with the vector of ones in the kernel.**  A closed connected oriented
manifold with positive first Betti number is surgery on a framed link with at least two
components whose linking matrix kills the vector of ones. -/
theorem exists_isSurgery_linkingMatrix_mulVec_one_eq_zero (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (x₀ : M.carrier)
    (hb : 1 ≤ Module.finrank ℤ (Manifold3.FreeFirstHomology M.carrier x₀)) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 (n + 2)),
      Kirby.IsSurgery L M.carrier M.orientation ∧
        L.toLink.linkingMatrix L.framing *ᵥ 1 = 0 := by
  obtain ⟨F, N, hN, hMN⟩ := Canon.lickorish_wallace_proved
    { carrier := M.carrier, orientation := M.orientation.toOther }
  obtain ⟨g, -⟩ := id hMN
  have : ConnectedSpace N.carrier := g.surjective.connectedSpace g.continuous
  -- every presentation up to homeomorphism is a presentation
  have key : ∀ (G : Canon.SpatialFramedLink) (N' : Canon.ClosedOrientedManifold 3) {k : ℕ}
      (e : Fin k ≃ Fin G.numComponents), G.IsSurgeryPresentation N'.orientation →
      Canon.AreOrientedHomeomorphic M.orientation.toOther N'.orientation →
      Kirby.IsSurgery (Knot.IntFramedLink.ofPeriodOne G e).toSphere M.carrier M.orientation := by
    intro G N' k e hG hMN'
    obtain ⟨g', -⟩ := id hMN'
    have : ConnectedSpace N'.carrier := g'.surjective.connectedSpace g'.continuous
    obtain ⟨f, hf⟩ := Canon.AreOrientedHomeomorphic.exists_diffeomorph
      (M := { carrier := M.carrier, orientation := M.orientation.toOther }) (N := N') hMN'.symm
    refine (hG.isSurgery_ofPeriodOne e).of_diffeomorphic
      ⟨f, (Manifold.Orientation.preserves_toOther_iff _ _ f).1 ?_⟩
    rwa [Manifold.Orientation.toOther_ofOther]
  have hdet : F.linkingMatrix.det = 0 := by
    have h := det_linkingMatrix_eq_zero_of_one_le_finrank
      (key F N (Equiv.refl _) hN hMN) x₀ hb
    rwa [show (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere.toLink.linkingMatrix
      (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere.framing =
      F.linkingMatrix.submatrix (Equiv.refl _) (Equiv.refl _) from
        Knot.IntFramedLink.linkingMatrix_eq_submatrix rfl fun _ => rfl,
      Matrix.det_submatrix_equiv_self] at h
  -- a component is added
  obtain ⟨B, f, hFB, hB⟩ := Canon.SpatialFramedLink.exists_related_fromBlocks
    (R := Canon.SpatialFramedLink.IsKirbyEquivalent) (fun h h' => .trans _ _ _ h h')
    (fun h => .rel _ _ (.inl h)) (fun h => .rel _ _ (.inr (.inl h))) F 1 (fun _ => 1)
    fun _ => isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.numComponents = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have : IsEmpty (Fin F.numComponents) := h ▸ Fin.isEmpty
    rw [Matrix.det_isEmpty] at hdet
    exact one_ne_zero hdet
  let e₁ : Fin (k + 2) ≃ Fin B.numComponents :=
    ((finSumFinEquiv (m := F.numComponents) (n := 1)).trans
      (finCongr (by rw [hk]))).symm.trans f
  have hX : (B.linkingMatrix.submatrix e₁ e₁).det = 0 := by
    rw [Matrix.det_submatrix_equiv_self, ← Matrix.det_submatrix_equiv_self f, hB,
      Matrix.det_fromBlocks_zero₂₁, hdet, zero_mul]
  obtain ⟨x, u, hx, hu⟩ := Matrix.exists_primitive_of_mulVec_eq_zero _ hX
  obtain ⟨P, hP, hPx⟩ := Matrix.exists_isUnit_det_mulVec_one_eq u x hu
  obtain ⟨C, e, hBC, hC⟩ := Canon.SpatialFramedLink.realisesMatrix_congruence
    (B := B) ⟨B, e₁, .refl _, rfl⟩ P hP
  obtain ⟨N', hN'⟩ := C.exists_isSurgeryPresentation
  refine ⟨k, (Knot.IntFramedLink.ofPeriodOne C e).toSphere,
    key C N' e hN' (hMN.trans (Canon.SpatialFramedLink.IsKirbyEquivalent.areOrientedHomeomorphic
      (.trans _ _ _ hFB hBC) hN hN')), ?_⟩
  rw [show (Knot.IntFramedLink.ofPeriodOne C e).toSphere.toLink.linkingMatrix
    (Knot.IntFramedLink.ofPeriodOne C e).toSphere.framing = C.linkingMatrix.submatrix e e from
      Knot.IntFramedLink.linkingMatrix_eq_submatrix rfl fun _ => rfl, hC,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPx, hx,
    Matrix.mulVec_zero]

end Lescop

end
