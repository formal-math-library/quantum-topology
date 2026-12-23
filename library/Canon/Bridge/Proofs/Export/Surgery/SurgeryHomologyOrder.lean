import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Bridge.Proofs.Kirby.LinkingPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.DeterminantInvariance

/-!
# The order of the first homology of a result of surgery

The linking matrix of a framed link presents the first homology of every result of surgery on it,
so that group has the absolute determinant of the matrix as its number of elements, `0` standing
for infinitely many.

## Main results

* `Export.natCard_eq_natAbs_det_of_presentation`
* `Export.natCard_homology_eq_natAbs_det`
-/

noncomputable section

open scoped Manifold ContDiff Matrix
open Metric CategoryTheory AlgebraicTopology

namespace Export

/-- An abelian group presented by a square integer matrix has as many elements as the absolute
value of the determinant, none being counted when it is infinite. -/
theorem natCard_eq_natAbs_det_of_presentation {k : ℕ} {G : Type*} [AddCommGroup G]
    (A : Matrix (Fin k) (Fin k) ℤ) (φ : (Fin k → ℤ) →+ G) (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) : Nat.card G = A.det.natAbs := by
  by_cases h0 : A.det = 0
  · have : Infinite G := not_finite_iff_infinite.1 fun h =>
      (A.det_ne_zero_iff_finite_of_presentation φ hφ hker).2 h h0
    rw [Nat.card_eq_zero_of_infinite, h0, Int.natAbs_zero]
  · rw [← Canon.natCard_matrixCokernel h0]
    have hrange : LinearMap.range A.mulVecLin = LinearMap.ker φ.toIntLinearMap := by
      ext y
      rw [Canon.mem_range_mulVecLin, LinearMap.mem_ker]
      exact (hker y).symm
    exact Nat.card_congr ((Submodule.quotEquivOfEq _ _ hrange).trans
      (φ.toIntLinearMap.quotKerEquivOfSurjective hφ)).toEquiv.symm

/-- The first homology of a closed oriented manifold obtained by surgery on a framed link has as
many elements as the absolute value of the linking determinant. -/
theorem natCard_homology_eq_natAbs_det {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {M : BordismB.ClosedOrientedManifold 3} (h : Kirby.IsSurgery L M.carrier M.orientation) :
    Nat.card ((singularHomologyB ℤ 1).obj (TopCat.of M.carrier)) =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  have := h.connectedSpace
  obtain ⟨φ, -, hφ, hker, -⟩ := h.exists_linkingPresentation_closedOriented
  exact natCard_eq_natAbs_det_of_presentation _ φ hφ hker

/-- The same over the half-space, for a manifold without boundary. -/
theorem natCard_homology_eq_natAbs_det_halfSpace {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (h : Kirby.IsSurgery L M o) :
    Nat.card ((singularHomologyB ℤ 1).obj (TopCat.of M)) =
      (L.toLink.linkingMatrix L.framing).det.natAbs := by
  obtain ⟨φ, -, hφ, hker, -⟩ := h.exists_linkingPresentation
  exact natCard_eq_natAbs_det_of_presentation _ φ hφ hker

/-- Homeomorphic spaces have first homology groups with the same number of elements. -/
theorem natCard_homology_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) :
    Nat.card ((singularHomologyB ℤ 1).obj (TopCat.of X)) =
      Nat.card ((singularHomologyB ℤ 1).obj (TopCat.of Y)) :=
  Nat.card_congr
    ((singularHomologyB ℤ 1).mapIso (TopCat.isoOfHomeo h)).toLinearEquiv.toEquiv

end Export

end
