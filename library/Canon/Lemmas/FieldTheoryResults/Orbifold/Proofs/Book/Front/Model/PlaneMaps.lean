/-
Maps of space of positive Jacobian.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Thinning
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Maps of space of positive Jacobian

An injective smooth map of an open part of space with positive Jacobian is there a local
diffeomorphism that preserves the orientation; its Jacobian is the determinant of the derivatives
of its coordinates.

## Main results

* `FieldTheoryResults.Orbifold.isLocalDiffeomorph_of_det_pos`: local diffeomorphisms.
* `FieldTheoryResults.Orbifold.det_space`: the Jacobian by its entries.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A map with these properties on an open set is a local diffeomorphism there. -/
theorem isLocalDiffeomorph_of_det_pos {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (h : ContDiffOn ℝ ∞ F U)
    (hi : InjOn F U) (hd : ∀ x ∈ U, 0 < (fderiv ℝ F x).det) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ U) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x := by
  refine Port.isLocalDiffeomorphAt_of_injOn hU h.contMDiffOn hi (fun y hy => ?_) hx
  rw [mfderiv_eq_fderiv]
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ F y
  exact (LinearMap.equivOfDetNeZero D (hd y hy).ne').bijective

/-- A map of positive Jacobian preserves the orientation of space. -/
theorem preservesAt_of_det_pos {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hd : 0 < (fderiv ℝ F x).det) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) F x :=
  Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hd

/-- The coordinates of the derivative. -/
theorem fderiv_coord_apply {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : fderiv ℝ F x v i = fderiv ℝ (fun y => F y i) x v := by
  have h : HasFDerivAt (fun y => F y i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The determinant of an endomorphism of space by its entries. -/
theorem det_space (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    {e : Matrix (Fin 3) (Fin 3) ℝ}
    (he : ∀ i j, L (EuclideanSpace.single j 1) i = e i j) : L.det = e.det := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  simpa using he i j

end FieldTheoryResults.Orbifold

end
