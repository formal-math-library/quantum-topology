/-
The complex plane as the oriented Euclidean plane.
-/
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Manifold.Orientation.Euclidean

/-!
# The complex plane and the Euclidean plane

* `BordismB.preserves_complexToEuclidean`: the identification `z ↦ (Re z, Im z)` preserves the
  orientation.
-/

open scoped Manifold ContDiff
open Module

namespace BordismB

/-- The identification `z ↦ (Re z, Im z)` of the complex plane with the Euclidean plane carries
the orientation in which `(1, I)` is positive to the standard orientation. -/
theorem preserves_complexToEuclidean :
    PlanarDomain.planeOrientation.Preserves (Manifold.Orientation.euclidean 2)
      (Complex.orthonormalBasisOneI.repr : ℂ → EuclideanSpace ℝ (Fin 2)) := by
  intro z
  have hn : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hn' : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn' Complex.basisOneI
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis ?_ ?_ ?_
  · exact (Basis.orientation_reindex Complex.basisOneI (finCongr hn.symm)).symm
  · exact (Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (finCongr hn'.symm)).symm
  · have hd : mfderiv 𝓘(ℝ, ℂ) (𝓡 2)
        (Complex.orthonormalBasisOneI.repr : ℂ → EuclideanSpace ℝ (Fin 2)) z =
        (Complex.orthonormalBasisOneI.repr : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      rw [mfderiv_eq_fderiv]
      exact (Complex.orthonormalBasisOneI.repr : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).fderiv
    rw [hd]
    change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      (fun i => Complex.orthonormalBasisOneI.repr (Complex.basisOneI i))
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, Complex.orthonormalBasisOneI_repr_apply]

end BordismB
