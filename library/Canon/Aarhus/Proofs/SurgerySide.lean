/-
The manifold side of the Århus integral: surgeries that are rational homology spheres.
-/
import Canon.Bridge.Proofs.Kirby.Invariants
import Canon.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Bridge.Proofs.LMO.SpatialLink
import Canon.Bridge.Proofs.WRT.PresentationDeterminant
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# Surgeries that are rational homology spheres

A manifold obtained by surgery on a framed link of space is a rational homology sphere exactly
when the linking matrix is invertible over the rationals, and then the absolute determinant is
the order of the first homology. Every closed connected oriented manifold is such a surgery.

## Main results

* `Aarhus.natAbs_det_linkingMatrix`: the determinant and the order of the first homology.
* `Aarhus.isRationalHomologySphere_of_isSurgery`: the converse.
* `Aarhus.exists_isSurgery`, `Aarhus.exists_closedOrientedManifold_isSurgery`: manifolds and
  framed links of space have each other as partners in surgery.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Aarhus

variable {m m' : ℕ} {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
  {M M' : BordismB.ClosedOrientedManifold 3}

/-- A result of surgery on a framed link of space is presented by a framed link of period one
with the same linking matrix up to the numbering. -/
theorem exists_isPresentedBy (h : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    ∃ (F : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3)
      (e : Fin m ≃ Fin F.numComponents) (_ : M.carrier ≃ₜ N.carrier),
      N.IsPresentedBy F ∧
        L.toSphere.toLink.linkingMatrix L.framing = F.linkingMatrix.submatrix e e := by
  obtain ⟨F, e, -, hl, hf⟩ := L.exists_spatialFramedLink
  obtain ⟨N, hN, hh⟩ := h.exists_isSurgeryPresentation_toSphere hl hf
  obtain ⟨g, -⟩ := id hh
  exact ⟨F, N, e, g.symm, ⟨N, hN, Canon.AreOrientedHomeomorphic.refl _⟩,
    Knot.IntFramedLink.linkingMatrix_eq_submatrix hl hf⟩

/-- When surgery on a framed link gives a rational homology sphere, the absolute value of the
determinant of the linking matrix is the order of its first homology, and is not zero. -/
theorem natAbs_det_linkingMatrix
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (h : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    (L.toSphere.toLink.linkingMatrix L.framing).det.natAbs =
        Manifold3.firstHomologyOrder M.carrier ∧
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 := by
  obtain ⟨F, N, e, g, hF, hmat⟩ := exists_isPresentedBy h
  obtain ⟨h0, hc⟩ := hM.natAbs_det_linkingMatrix g hF
  rw [hmat, Matrix.det_submatrix_equiv_self]
  exact ⟨hc, h0⟩

/-- Surgery on a framed link with a linking matrix of nonzero determinant gives a rational
homology sphere. -/
theorem isRationalHomologySphere_of_isSurgery
    (h0 : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0)
    (h : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier := by
  obtain ⟨F, N, e, g, hF, hmat⟩ := exists_isPresentedBy h
  rw [hmat, Matrix.det_submatrix_equiv_self] at h0
  have : ConnectedSpace M.carrier := h.connectedSpace
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  have : ConnectedSpace N.carrier := g.surjective.connectedSpace g.continuous
  obtain ⟨x⟩ := (‹ConnectedSpace M.carrier›).toNonempty
  obtain ⟨φ, hφ, hker, -⟩ := hF.exists_linkingForm (g x)
  have hrange : LinearMap.range F.linkingMatrix.mulVecLin = LinearMap.ker φ.toIntLinearMap := by
    ext y
    rw [Canon.mem_range_mulVecLin, LinearMap.mem_ker]
    exact (hker y).symm
  have : Finite (Canon.MatrixCokernel F.linkingMatrix) := Canon.finite_matrixCokernel h0
  have : Finite (Canon.AbelianizedFundamentalGroup N.carrier (g x)) :=
    Finite.of_equiv _ ((Submodule.quotEquivOfEq _ _ hrange).trans
      (φ.toIntLinearMap.quotKerEquivOfSurjective hφ)).toEquiv
  have : Finite (Canon.AbelianizedFundamentalGroup M.carrier x) :=
    Finite.of_equiv _ (MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective g x)).abelianizationCongr.toAdditive.toEquiv.symm
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
    Finite.of_equiv _ (_root_.Hurewicz.hurewiczAddEquiv
      (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv x).toEquiv⟩

/-- A rational homology sphere is the result of surgery on a framed link of space with a linking
matrix of nonzero determinant. -/
theorem exists_isSurgery_det_ne_zero
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      Kirby.IsSurgery L.toSphere M.carrier M.orientation ∧
        (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨m, L, hL⟩ := exists_isSurgery M
  exact ⟨m, L, hL, (natAbs_det_linkingMatrix hM hL).2⟩

/-- Surgery on every framed link of space gives a closed oriented manifold. -/
theorem exists_closedOrientedManifold_isSurgery
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Kirby.IsSurgery L.toSphere M.carrier M.orientation := by
  obtain ⟨F, e, -, hl, hf⟩ := L.exists_spatialFramedLink
  obtain ⟨N, -, hN⟩ := Kirby.exists_isSurgeryPresentation_and_isSurgery hl hf
  exact ⟨{ carrier := N.carrier, orientation := Manifold.Orientation.ofOther N.orientation }, hN⟩

end Aarhus

end
