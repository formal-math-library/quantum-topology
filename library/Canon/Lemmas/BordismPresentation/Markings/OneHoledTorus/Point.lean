/-
The orientation of a map of the plane into the one-holed torus given by two angles.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Coordinates
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.PlanarDomain.PreservesOrientation
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegree

/-!
# A point of known orientation

Near `(1, -1)` two angles are positive coordinates of the one-holed torus.

## Main result

* `BordismPresentation.OneHoledTorus.preservesOrientationAt_angles`: the two angles.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The point of the torus with the angles `v.re` and `π + v.im`. -/
def anglesTorus (v : ℂ) : Circle × Circle :=
  (Circle.exp v.re, Circle.exp (Real.pi + v.im))

/-- The point of the surface with these angles. -/
def angles (v : ℂ) : Body :=
  ofTorus (anglesTorus v)

theorem contMDiff_anglesTorus : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ anglesTorus :=
  (contMDiff_circleExp.comp Complex.reCLM.contDiff.contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.add Complex.imCLM.contDiff).contMDiff)

theorem eventually_level_anglesTorus : ∀ᶠ v in 𝓝 (0 : ℂ), 0 < level (coords (anglesTorus v)) := by
  refine ((continuous_level.comp (continuous_coords.comp
    contMDiff_anglesTorus.continuous)).continuousAt).eventually (eventually_gt_nhds ?_)
  norm_num [anglesTorus, level, coords]

theorem toTorus_angles_eventually :
    toTorus ∘ angles =ᶠ[𝓝 (0 : ℂ)] anglesTorus :=
  eventually_level_anglesTorus.mono fun _ hv => toTorus_ofTorus hv.le

theorem contMDiffAt_angles {v : ℂ} (hv : ∀ᶠ w in 𝓝 v, 0 < level (coords (anglesTorus w))) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ angles v :=
  contMDiffAt_of_toTorus ((contMDiff_anglesTorus v).congr_of_eventuallyEq
    (hv.mono fun _ hw => toTorus_ofTorus hw.le))

theorem preservesAt_anglesTorus (v : ℂ) :
    PlanarDomain.planeOrientation.PreservesAt Surface.torusOrientation anglesTorus v := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [finrank_prod, finrank_euclideanSpace_fin]
  let F : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ((Surface.circleFrame (anglesTorus v).1).prod
      (Surface.circleFrame (anglesTorus v).2)).reindex finSumFinEquiv
  have hF0 : F 0 = (Surface.circleFrame (anglesTorus v).1 0, 0) :=
    Orientation.prod_reindex_finSumFinEquiv_zero _ _
  have hF1 : F 1 = (0, Surface.circleFrame (anglesTorus v).2 0) :=
    Orientation.prod_reindex_finSumFinEquiv_one _ _
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex hdim
    Complex.basisOneI F (PlanarDomain.planeOrientation_toFun v)
    (Orientation.prod_orientation_of_finrank_eq_one
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
      hdim _ _ F hF0 hF1) ?_
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 1) (fun z : ℂ => Circle.exp z.re) v
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp v.re).comp Complex.reCLM) :=
    (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp v
      Complex.reCLM.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 1) (fun z : ℂ => Circle.exp (Real.pi + z.im)) v
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi + v.im)).comp Complex.imCLM) :=
    (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp v
      (Complex.imCLM.hasFDerivAt.const_add Real.pi).hasMFDerivAt
  have hv : ∀ i, mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) anglesTorus v (Complex.basisOneI i) =
      F i := by
    intro i
    have hw : ∀ (t : ℝ), (Surface.circleFrame (Circle.exp t) 0 : EuclideanSpace ℝ (Fin 1)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) := fun t =>
      (Surface.circleFrame_apply _ 0).trans
        ((Surface.circleTangent_exp t).trans (one_smul ℝ _))
    refine (DFunLike.congr_fun (h1.prodMk h2).mfderiv (Complex.basisOneI i)).trans ?_
    have key : ∀ a : ℂ, ∀ (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp v.re a.re = p.1 →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi + v.im) a.im = p.2 →
        (((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp v.re).comp Complex.reCLM).prod
          ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi + v.im)).comp Complex.imCLM)) a = p :=
      fun _ _ e1 e2 => Prod.ext e1 e2
    fin_cases i
    · refine key _ _ ?_ ?_
      · exact (congrArg _ (by simp)).trans ((hw _).symm.trans (congrArg Prod.fst hF0).symm)
      · exact (congrArg _ (by simp : (Complex.basisOneI 0).im = 0)).trans
          ((map_zero _).trans (congrArg Prod.snd hF0).symm)
    · refine key _ _ ?_ ?_
      · exact (congrArg _ (by simp : (Complex.basisOneI 1).re = 0)).trans
          ((map_zero _).trans (congrArg Prod.fst hF1).symm)
      · exact (congrArg _ (by simp)).trans ((hw _).symm.trans (congrArg Prod.snd hF1).symm)
  refine lt_of_lt_of_eq one_pos ?_
  exact (F.det_self.symm.trans (congrArg F.det (funext fun i => (hv i).symm)))

/-- The two angles preserve orientation at `0`. -/
theorem preservesOrientationAt_angles : Surface.PreservesOrientationAt orientation angles 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) angles 0 :=
    (contMDiffAt_angles eventually_level_anglesTorus).mdifferentiableAt (by simp)
  refine preservesOrientationAt_of_preservesAt hd
    (eventually_level_anglesTorus.eventually_nhds.mono fun v hv =>
      (contMDiffAt_angles hv).continuousAt)
    (preservesAt_of_toTorus hd ((preservesAt_anglesTorus 0).congr_of_eventuallyEq
      toTorus_angles_eventually.symm))

end BordismPresentation.OneHoledTorus
