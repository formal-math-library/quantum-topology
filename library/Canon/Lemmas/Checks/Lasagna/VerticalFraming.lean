/-
Framed unknots that are not vertically framed.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# Framed unknots that are not vertically framed

The framed mirror image of a link of `ℝ³` is unique.  So the great circle of the 3-sphere, with a
field that turns `k` times round it, is the vertically framed mirror image of the round unknot of
the plane only for `k = 0`.

## Main results

* `Checks.VerticalFraming.isVerticalMirror_unknot_iff`: the vertical mirror of the round unknot.
* `Checks.VerticalFraming.not_isVerticalMirror_unknot`: fields that turn are not vertical.
-/

open scoped Manifold ContDiff
open Metric Knot Lasagna Lasagna.FlatDisc Lasagna.DeathMovie

noncomputable section

namespace Checks.VerticalFraming

/-- The round unknot of the plane has exactly one vertically framed mirror image. -/
theorem isVerticalMirror_unknot_iff (K : SphereLink) :
    IsVerticalMirror K Knot.unknot ↔ K = roundUnknot :=
  ⟨fun h => OrientedFramedLink.ext (h.1.trans isVerticalMirror_roundUnknot.1.symm)
    (h.2.trans isVerticalMirror_roundUnknot.2.symm), fun h => h ▸ isVerticalMirror_roundUnknot⟩

/-- In `ℝ⁴` the core field of the tube that turns `k` times is `cos (k t) e₂ + sin (k t) e₃`. -/
theorem tangentMap_coe_coreField_tube (k : ℤ) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      ((SphereTube.tube k).coreField 1 0 t) =
      ⟨plane !₂[Real.cos t, Real.sin t], !₂[0, 0, Real.cos (k * t), Real.sin (k * t)]⟩ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set T := SphereTube.tubeMap k
  set v : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, Real.cos (k * t), Real.sin (k * t)]
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (T (t, 0)) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) T (t, (0 : ℂ)) :=
    ((SphereTube.contMDiff_tubeMap k).mdifferentiable (by simp)) _
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s : ℝ => (t, (s : ℂ))) 0
      ((0 : ℝ →L[ℝ] ℝ).prod Complex.ofRealCLM) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) t (0 : ℝ)).prodMk Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt
  have hd : HasDerivAt (fun s : ℝ => SphereTube.tubeFun k (t, (s : ℂ))) v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹) 0 0 := by
      have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (1 : ℝ)
      refine ((h.sqrt (by norm_num)).fun_inv (by norm_num)).congr_deriv ?_
      simp
    have h2 : HasDerivAt
        (fun s : ℝ => (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) + s • v)
        v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add
        (!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4))
    have e : (fun s : ℝ => SphereTube.tubeFun k (t, (s : ℂ))) = fun s : ℝ =>
        (Real.sqrt (1 + s ^ 2))⁻¹ •
          ((!₂[Real.cos t, Real.sin t, 0, 0] : EuclideanSpace ℝ (Fin 4)) + s • v) := by
      funext s
      unfold SphereTube.tubeFun SphereTube.rho
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine congrArg _ ?_
      have h : SphereTube.twist k (t, (s : ℂ)) =
          Complex.mk (s * Real.cos (k * t)) (s * Real.sin (k * t)) := by
        simp only [SphereTube.twist]
        rw [show (k : ℂ) * t = ((k * t : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        generalize Real.cos (k * t) = c, Real.sin (k * t) = d
        apply Complex.ext <;> simp [mul_comm]
      rw [h]
      ext i
      fin_cases i <;> simp [v]
    rw [e]
    refine (h1.fun_smul h2).congr_deriv ?_
    simp
  have hg : ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ T ∘
      (fun s : ℝ => (t, (s : ℂ))) = fun s : ℝ => SphereTube.tubeFun k (t, (s : ℂ)) := rfl
  have h := (HasMFDerivAt.comp (f := fun s : ℝ => (t, (s : ℂ))) (0 : ℝ)
    (hc.hasMFDerivAt.comp (t, (0 : ℂ)) hT.hasMFDerivAt) hl).mfderiv
  rw [Function.comp_assoc, hg, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  have h1 := congrArg (fun φ => φ (1 : ℝ)) h
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact (congrArg Subtype.val ((SphereTube.tube k).proj_coreField 1 0 t)).trans
      (coe_greatCircle_eq_plane t)
  · refine Eq.trans ?_ ((h1.symm.trans ?_))
    · rfl
    · exact one_smul ℝ _

/-- **A framed unknot that is not vertically framed.**  The great circle with a field that turns
`k` times round it, `k ≠ 0`, is no vertically framed mirror image of the round unknot. -/
theorem not_isVerticalMirror_unknot {k : ℤ} (hk : k ≠ 0) {K : SphereLink}
    (hK : K.framing = Set.range ((SphereTube.tube k).coreField 1 0)) :
    ¬ IsVerticalMirror K Knot.unknot := fun h => by
  obtain rfl := (isVerticalMirror_unknot_iff K).1 h
  obtain ⟨s, hs⟩ : (SphereTube.tube k).coreField 1 0 (Real.pi / k) ∈ roundUnknot.framing :=
    hK ▸ ⟨_, rfl⟩
  have e := congrArg (tangentMap (𝓡 3) (𝓡 4)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))) hs
  replace e := (tangentMap_coe_coreField s).symm.trans
    (e.trans (tangentMap_coe_coreField_tube k _))
  have h2 := congrArg (fun w : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
    (show EuclideanSpace ℝ (Fin 4) from w.2) 2) e
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  rw [mul_div_cancel₀ _ hk'] at h2
  simp [normalVector] at h2
  norm_num at h2

end Checks.VerticalFraming

end
