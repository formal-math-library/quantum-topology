/-
The linking determinant of a surgery presentation of a rational homology sphere.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.RationalHomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.DeterminantInvariance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti

/-!
# The linking determinant of a presentation of a rational homology sphere

The first homology of a surgery is the cokernel of the linking matrix. So a framed link that
presents a copy of a rational homology sphere has a linking matrix of determinant `± |H₁(M; ℤ)|`,
and as many positive and negative eigenvalues as components.

## Main statements

* `Manifold3.IsRationalHomologySphere.natAbs_det_linkingMatrix`
* `Manifold3.IsRationalHomologySphere.sigmaPos_add_sigmaNeg`
-/

noncomputable section

open scoped Manifold ContDiff
open Matrix Function

universe u

namespace Canon

/-- The first homology order of a surgery, when it is finite, is the absolute determinant of the
linking matrix. -/
theorem ClosedOrientedManifold.IsPresentedBy.natAbs_det_linkingMatrix
    {T : ClosedOrientedManifold 3} {F : SpatialFramedLink} (hT : T.IsPresentedBy F)
    [ConnectedSpace T.carrier] (x₀ : T.carrier)
    [Finite (AbelianizedFundamentalGroup T.carrier x₀)] :
    F.linkingMatrix.det ≠ 0 ∧
      F.linkingMatrix.det.natAbs = Nat.card (AbelianizedFundamentalGroup T.carrier x₀) := by
  classical
  obtain ⟨φ, hφ, hker, -⟩ := hT.exists_linkingForm x₀
  have hrange : LinearMap.range F.linkingMatrix.mulVecLin = LinearMap.ker φ.toIntLinearMap := by
    ext y
    rw [mem_range_mulVecLin, LinearMap.mem_ker]
    exact (hker y).symm
  have e : MatrixCokernel F.linkingMatrix ≃ AbelianizedFundamentalGroup T.carrier x₀ :=
    ((Submodule.quotEquivOfEq _ _ hrange).trans
      (φ.toIntLinearMap.quotKerEquivOfSurjective hφ)).toEquiv
  have := Finite.of_equiv _ e.symm
  have h0 := det_ne_zero_of_finite_matrixCokernel F.linkingMatrix
  exact ⟨h0, (natCard_matrixCokernel h0).symm.trans (Nat.card_congr e)⟩

end Canon

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A framed link that presents a copy of a rational homology sphere has a linking matrix of
determinant `± |H₁(M; ℤ)|`. -/
theorem IsRationalHomologySphere.natAbs_det_linkingMatrix
    (hM : IsRationalHomologySphere (𝓡 3) M) {T : Canon.ClosedOrientedManifold 3}
    (e : M ≃ₜ T.carrier) {F : Canon.SpatialFramedLink} (hF : T.IsPresentedBy F) :
    F.linkingMatrix.det ≠ 0 ∧ F.linkingMatrix.det.natAbs = firstHomologyOrder M := by
  obtain ⟨-, -, -, -, hcon, hfin⟩ := hM
  have : ConnectedSpace T.carrier := e.surjective.connectedSpace e.continuous
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨x⟩ := hcon.toNonempty
  let h := (_root_.Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
    ULift.moduleEquiv x).toEquiv
  let g : Canon.AbelianizedFundamentalGroup M x ≃
      Canon.AbelianizedFundamentalGroup T.carrier (e x) :=
    (MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective e x)).abelianizationCongr.toAdditive.toEquiv
  have : Finite (Canon.AbelianizedFundamentalGroup T.carrier (e x)) :=
    have := Finite.of_equiv _ h.symm
    Finite.of_equiv _ g
  obtain ⟨h0, hc⟩ := hF.natAbs_det_linkingMatrix (e x)
  exact ⟨h0, hc.trans ((Nat.card_congr (h.symm.trans g)).symm)⟩

/-- A framed link that presents a copy of a rational homology sphere has as many positive and
negative eigenvalues as components. -/
theorem IsRationalHomologySphere.sigmaPos_add_sigmaNeg
    (hM : IsRationalHomologySphere (𝓡 3) M) {T : Canon.ClosedOrientedManifold 3}
    (e : M ≃ₜ T.carrier) {F : Canon.SpatialFramedLink} (hF : T.IsPresentedBy F) :
    F.sigmaPos + F.sigmaNeg = F.numComponents := by
  have h0 : IsUnit (F.linkingMatrix.map (Int.cast : ℤ → ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show F.linkingMatrix.map (Int.cast : ℤ → ℚ) =
        (Int.castRingHom ℚ).mapMatrix F.linkingMatrix from rfl, ← RingHom.map_det, eq_intCast]
    exact_mod_cast (hM.natAbs_det_linkingMatrix e hF).1
  rw [Canon.SpatialFramedLink.sigmaPos, Canon.SpatialFramedLink.sigmaNeg,
    show sigNeg (Canon.IntegralForm.realForm F.linkingMatrix) =
      sigPos (-Canon.IntegralForm.realForm F.linkingMatrix) from rfl,
    Canon.IntegralForm.sigPos_add_sigPos_neg_eq_rank F.isSymm_linkingMatrix,
    ← Canon.rank_map_intCast (K := ℚ) F.linkingMatrix, Matrix.rank_of_isUnit _ h0,
    Fintype.card_fin]

end Manifold3

end
