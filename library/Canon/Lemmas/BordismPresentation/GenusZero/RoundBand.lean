/-
The orientation of round bands of the plane.
-/
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Surface.TorusShear
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Manifold3.MappingTorus

/-!
# Round bands of the plane

* `BordismPresentation.Twist.preserves_band`: the band whose circle at height `t` has radius
  `s - (s - r) t` is positive, angle first.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module

noncomputable section

namespace BordismPresentation.Twist

/-- The band about `a` whose circle at height `t` has radius `s - (s - r) t`. -/
def band (a : ℂ) (r s : ℝ) (p : Circle × Icc (0 : ℝ) 1) : ℂ :=
  a + (s - (s - r) * (p.2 : ℝ)) • (p.1 : ℂ)

/-- The band is smooth. -/
theorem contMDiff_band (a : ℂ) (r s : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (band a r s) := by
  have hr : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => s - (s - r) * (p.2 : ℝ) :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
      contMDiff_subtypeVal_Icc).comp contMDiff_snd
  exact contMDiff_const.add (hr.smul (Manifold.contMDiff_circle_coe.comp contMDiff_fst))

/-- The band, angle first, preserves the orientation of the plane. -/
theorem preserves_band (a : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      PlanarDomain.planeOrientation (band a r s) := by
  intro p
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
  set t : ℝ := (p.2 : ℝ) with ht
  let P : Circle × ℝ → ℂ := fun q => a + (s - (s - r) * q.2) • (q.1 : ℂ)
  have hP : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ P :=
    contMDiff_const.add
      (((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd).smul
        (Manifold.contMDiff_circle_coe.comp contMDiff_fst))
  -- the map in angular coordinates
  have hG : HasFDerivAt (fun q : ℝ × ℝ => P (Circle.exp q.1, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((s - (s - r) * t) • (Complex.exp (θ * Complex.I) * Complex.I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (-(s - r) • Complex.exp (θ * Complex.I))) (θ, t) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => s - (s - r) * q.2)
        (-((s - r) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (θ, t) :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (θ, t))).const_mul (s - r)).const_sub s
    have h : HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I))
        (Complex.exp (θ * Complex.I) * (1 * Complex.I)) θ :=
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
    have h2 := HasFDerivAt.comp (g := fun x : ℝ => Complex.exp (x * Complex.I)) (θ, t)
      h.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (θ, t)))
    refine ((h1.smul h2).const_add a).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp
    ring
  -- orientations
  let j : ℝ × ℝ → Circle × ℝ := Prod.map Circle.exp id
  have hjd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) j (θ, t) :=
    (Manifold.mdifferentiableAt_circleExp θ).prodMap mdifferentiableAt_id
  have hj : (Manifold3.realLine.prod Manifold3.realLine).PreservesAt
      (Surface.circleOrientation.prod Manifold3.realLine) j (θ, t) :=
    Manifold.Orientation.PreservesAt.prodMap (Surface.preserves_circleExp θ)
      (Manifold.Orientation.preservesAt_id _ t) (Manifold.mdifferentiableAt_circleExp θ)
      mdifferentiableAt_id
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, finrank_self]
  let b : Basis (Fin 2) ℝ (ℝ × ℝ) :=
    ((Basis.singleton (Fin 1) ℝ).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv
  have hb0 : b 0 = (1, 0) := by
    refine (_root_.Orientation.prod_reindex_finSumFinEquiv_zero (Basis.singleton (Fin 1) ℝ)
      (Basis.singleton (Fin 1) ℝ)).trans ?_
    simp
  have hb1 : b 1 = (0, 1) := by
    refine (_root_.Orientation.prod_reindex_finSumFinEquiv_one (Basis.singleton (Fin 1) ℝ)
      (Basis.singleton (Fin 1) ℝ)).trans ?_
    simp
  have hPj : (Manifold3.realLine.prod Manifold3.realLine).PreservesAt
      PlanarDomain.planeOrientation (P ∘ j) (θ, t) := by
    have hcomp : P ∘ j = fun q : ℝ × ℝ => P (Circle.exp q.1, q.2) := rfl
    rw [hcomp]
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hn Complex.finrank_real_complex b
      Complex.basisOneI ?_ (PlanarDomain.planeOrientation_toFun _) ?_
    · exact _root_.Orientation.prod_orientation_of_finrank_eq_one (finrank_self ℝ)
        (finrank_self ℝ) hn (Basis.singleton (Fin 1) ℝ) (Basis.singleton (Fin 1) ℝ) b
        (_root_.Orientation.prod_reindex_finSumFinEquiv_zero _ _)
        (_root_.Orientation.prod_reindex_finSumFinEquiv_one _ _)
    · have hm := hG.hasMFDerivAt.mfderiv
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hm
      rw [hm]
      refine lt_of_lt_of_eq ?_ (PlanarDomain.basisOneI_det _).symm
      set L : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((s - (s - r) * t) • (Complex.exp (θ * Complex.I) * Complex.I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (-(s - r) • Complex.exp (θ * Complex.I))
      have key : 0 < ((starRingEnd ℂ) (L (b 0)) * L (b 1)).im := by
        have hpos : 0 < (s - (s - r) * t) * (s - r) := by
          refine mul_pos ?_ (sub_pos.2 hrs)
          nlinarith [p.2.2.1, p.2.2.2]
        rw [hb0, hb1]
        simp [L]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      exact key
  have hPd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) P (j (θ, t)) :=
    hP.mdifferentiableAt (by simp)
  have h3 : (Surface.circleOrientation.prod Manifold3.realLine).PreservesAt
      PlanarDomain.planeOrientation P (j (θ, t)) := hj.of_comp_right hPj hPd hjd
  have hv : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (Surface.circleOrientation.prod Manifold3.realLine) (Prod.map id Subtype.val) p :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ p.1)
      (Surface.TorusShear.preserves_subtypeVal_icc p.2) mdifferentiableAt_id
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
  have hjp : j (θ, t) = Prod.map (id : Circle → Circle) Subtype.val p := Prod.ext hθ rfl
  rw [hjp] at h3 hPd
  exact h3.comp hv hPd
    (mdifferentiableAt_id.prodMap (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero))

end BordismPresentation.Twist
