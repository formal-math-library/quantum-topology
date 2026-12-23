/-
The orientation of a positive tube in the quaternion frame.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorFrame
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.ExteriorIndex
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The orientation of a positive tube in the quaternion frame

Along a tube of space of positive frame, carried to the sphere, the plane parts of the two disc
vectors turn positively about the vector along the tube.

## Main results

* `CGP.ExteriorCharge.im_ratio_tubeVec_pos`
-/

open Set Filter Topology SmoothEulerStructure.Locus
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace CGP.ExteriorCharge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The imaginary part of the ratio of two plane parts is a triple product. -/
theorem im_ratio_planePart (u a b : E3) :
    (ratio u (planePart u a) (planePart u b)).im =
      Canon.tripleProduct u a b / (‖u‖ * ‖planePart u a‖ ^ 2) := by
  show ⟪cross u (planePart u a), planePart u b⟫ / _ = _
  congr 1
  simp [planePart, PiLp.inner_apply, Fin.sum_univ_three, cross, cross_apply, Canon.tripleProduct,
    Matrix.det_fin_three]
  ring

/-- The triple product of the frame of a positive tube of space is positive everywhere. -/
theorem tripleProduct_fderiv_pos {l : Knot.Link (𝓡 3) E3 1} (V : Knot.Tube l)
    (hV : 0 < V.coreFrameDet 0) (p : ℝ × ℂ) :
    0 < Canon.tripleProduct (fderiv ℝ (V 0) p (1, 0)) (fderiv ℝ (V 0) p (0, 1))
      (fderiv ℝ (V 0) p (0, Complex.I)) := by
  let f : ℝ × ℂ → ℝ := fun q => Canon.tripleProduct (fderiv ℝ (V 0) q (1, 0))
    (fderiv ℝ (V 0) q (0, 1)) (fderiv ℝ (V 0) q (0, Complex.I))
  have hd : ∀ v, Continuous fun q => fderiv ℝ (V 0) q v := fun v =>
    ((V.contDiff_apply 0).continuous_fderiv (by simp)).clm_apply continuous_const
  have hfc : Continuous f := by
    simp only [f, Canon.tripleProduct, Matrix.det_fin_three]
    fun_prop (disch := exact hd _)
  have hf0 : ∀ q, f q ≠ 0 := fun q e => by
    have hinj : Function.Injective (fderiv ℝ (V 0) q) := by
      have h := V.mfderiv_injective 0 q
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h
    have hli : LinearIndependent ℝ ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      simp [Fin.sum_univ_three, Prod.ext_iff, Complex.ext_iff] at hc
      fin_cases i <;> simp [hc]
    have h3 := hli.map' (fderiv ℝ (V 0) q).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    rw [show (fderiv ℝ (V 0) q).toLinearMap ∘ ![((1 : ℝ), (0 : ℂ)), (0, 1), (0, Complex.I)] =
        ![fderiv ℝ (V 0) q (1, 0), fderiv ℝ (V 0) q (0, 1), fderiv ℝ (V 0) q (0, Complex.I)] from
      funext fun i => by fin_cases i <;> rfl] at h3
    have h5 := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det
      (basisOfLinearIndependentOfCardEqFinrank h3 (by simp))).ne_zero
    rw [coe_basisOfLinearIndependentOfCardEqFinrank, Canon.basisFun_det_eq_tripleProduct] at h5
    exact h5 e
  have h0 : 0 < f (0, 0) := by
    refine lt_of_lt_of_eq hV ?_
    simp [f, Knot.Tube.coreFrameDet, GaussLinking.det3, Knot.coords3_apply, Canon.tripleProduct,
      Matrix.det_fin_three]
    ring
  by_contra hlt
  obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ (0, 0))
    hfc.continuousOn ⟨not_lt.1 hlt, h0.le⟩
  exact hf0 q hq

/-- The vectors of a tube of space on the sphere. -/
theorem tubeVec_toSphere {l : Knot.Link (𝓡 3) E3 1} (V : Knot.Tube l) (p d : ℝ × ℂ) :
    tubeVec V.toSphere 0 p d = stereoFrame (V 0 p) (fderiv ℝ (V 0) p d) := by
  have h1 := mfderiv_comp p (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((V.contMDiff 0).mdifferentiableAt (by simp))
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) p = fderiv ℝ (V 0) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  refine congrArg (Manifold.quatFrame (Knot.stereoInv (V 0 p))).symm ?_
  refine (congrArg (fun L => L d) h1).trans ?_
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (V 0 p)) (congrArg (fun L => L d) h2)

/-- **The orientation of a positive tube in coefficients.** -/
theorem im_ratio_tubeVec_pos {l : Knot.Link (𝓡 3) E3 1} (V : Knot.Tube l)
    (hV : 0 < V.coreFrameDet 0) (p : ℝ × ℂ) :
    0 < (ratio (tubeVec V.toSphere 0 p (1, 0))
      (planePart (tubeVec V.toSphere 0 p (1, 0)) (tubeVec V.toSphere 0 p (0, 1)))
      (planePart (tubeVec V.toSphere 0 p (1, 0)) (tubeVec V.toSphere 0 p (0, Complex.I)))).im := by
  have hu : tubeVec V.toSphere 0 p (1, 0) ≠ 0 := tubeVec_ne_zero _ _ _ (by simp)
  have he : planePart (tubeVec V.toSphere 0 p (1, 0)) (tubeVec V.toSphere 0 p (0, 1)) ≠ 0 :=
    (linearIndependent_iff_planePart hu).1 (linearIndependent_tubeVec _ _ _ (by
      rw [LinearIndependent.pair_iff]
      intro a b h
      simpa [Prod.ext_iff, Complex.ext_iff] using h))
  rw [im_ratio_planePart]
  refine div_pos ?_ (mul_pos (norm_pos_iff.2 hu) (pow_pos (norm_pos_iff.2 he) 2))
  rw [tubeVec_toSphere, tubeVec_toSphere, tubeVec_toSphere, tripleProduct_map]
  exact mul_pos (det_mfderiv_stereoInv_pos _) (tripleProduct_fderiv_pos V hV p)

end CGP.ExteriorCharge
