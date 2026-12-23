/-
The standard orientation of a segment in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Interval

/-!
# The standard orientation of a segment in the two parts of the library

The other part of the library pulls the orientation of the real line back along the inclusion of the segment;
this one gives it in the preferred charts.  The inclusion preserves both, so they agree.

## Main results

* `Manifold.Orientation.toOther_icc`: the two orientations are the same.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Manifold.Orientation

/-- The orientation of an interval by increasing parameter is the same in both parts of the library. -/
theorem toOther_icc (a b : ℝ) [Fact (a < b)] :
    (icc a b).toOther = Canon.ManifoldOrientation.Icc a b := by
  refine toOther_eq_of_preserves (f := (Subtype.val : Icc a b → ℝ))
    (o' := ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun z => ?_)
    (Canon.ManifoldOrientation.real.isOrientationPreserving_comap Subtype.val
      isSmoothEmbedding_subtypeVal_Icc.contMDiff
      Canon.ManifoldOrientation.bijective_differential_Icc_val)
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
  by_cases hz : (z : ℝ) < b
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    refine preservesAt_of_basis_det_pos hn hn' (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (Basis.singleton (Fin 1) ℝ) (if_pos hz) rfl ?_
    rw [(hasMFDerivAt_subtypeVal_Icc_of_lt a b hz).mfderiv]
    exact hdet.symm ▸ one_pos
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    refine preservesAt_neg_neg_iff.1 ?_
    refine preservesAt_neg_of_basis_det_neg hn hn' (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
      (Basis.singleton (Fin 1) ℝ) ?_ rfl ?_
    · rw [neg_toFun]
      exact (congrArg Neg.neg (if_neg hz)).trans (_root_.neg_neg line)
    · rw [(hasMFDerivAt_subtypeVal_Icc_of_le a b (not_lt.1 hz)).mfderiv]
      exact hdet.symm ▸ neg_one_lt_zero

end Manifold.Orientation

end
