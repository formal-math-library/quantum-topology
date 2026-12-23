/-
The symmetry of the kernel of the disc under the exchange of the two points.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Kernel
import Canon.FieldTheory.BVBFV.SymmetricPropagator

/-!
# The kernel of the disc is symmetric up to a smooth form

The arguments of the gap of a pair of points and of the exchanged pair differ by that of
`-(1 - z conj w) / conj (1 - z conj w)`, which is smooth inside the disc.

* `BVBFV.ClosedDisc.isSymmetricUpToSmooth_kernel`: the symmetry.
-/

open Complex Filter Set
open scoped Manifold ContDiff Topology ComplexConjugate Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- The number `1 - z conj w`, whose argument is the angle at a point of the reflection of the other
one in the circle. -/
def imageGap (q : ℂ × ℂ) : ℂ :=
  1 - q.1 * conj q.2

theorem contDiff_imageGap : ContDiff ℝ ∞ imageGap :=
  contDiff_const.sub (contDiff_fst.mul (conjCLE.contDiff.comp contDiff_snd))

/-- The difference of the kernel of the disc and its transpose. -/
def planeDefect (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (2 * π)⁻¹ • ((2 : ℝ) • argDeriv imageGap q - (sweep q -
    sweep q.swap ∘L (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ)))

theorem contDiffAt_planeDefect {q : ℂ × ℂ} (h : imageGap q ≠ 0) : ContDiffAt ℝ ∞ planeDefect q := by
  have h1 := contDiffAt_argDeriv contDiff_imageGap.contDiffAt h
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => sweep q.swap :=
    sweep.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  exact ((h1.const_smul 2).sub
    (sweep.contDiff.sub (h2.clm_comp contDiff_const)).contDiffAt).const_smul (2 * π)⁻¹

/-- The difference of the plane kernel and its transpose. -/
theorem planeDefect_apply {q : ℂ × ℂ} (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ ≤ 1) (h : q.1 ≠ q.2)
    (v : ℂ × ℂ) : planeDefect q v = planeKernel q v - planeKernel q.swap v.swap := by
  have hi : imageGap q ≠ 0 := one_sub_mul_conj_ne_zero h1 h2 h
  have hd : Differentiable ℝ fun q : ℂ × ℂ => q.2 - q.1 := differentiable_snd.sub differentiable_fst
  have hI : DifferentiableAt ℝ imageGap q := contDiff_imageGap.differentiable (by simp) q
  have h0 : q.2 - q.1 ≠ 0 := sub_ne_zero.2 h.symm
  have e1 : argDeriv gap q = argDeriv (fun q : ℂ × ℂ => q.2 - q.1) q + argDeriv imageGap q :=
    argDeriv_mul hd.differentiableAt hI h0 hi
  have e2 : argDeriv (fun q : ℂ × ℂ => gap q.swap) q =
      argDeriv (fun q : ℂ × ℂ => q.2 - q.1) q - argDeriv imageGap q := by
    have h3 : (fun q : ℂ × ℂ => gap q.swap) =
        fun q => (-1) * ((q.2 - q.1) * conj (imageGap q)) := by
      funext q
      simp [gap, imageGap]
      ring
    have h4 : DifferentiableAt ℝ (fun q => conj (imageGap q)) q :=
      conjCLE.differentiableAt.comp q hI
    have h5 : conj (imageGap q) ≠ 0 := (map_ne_zero _).2 hi
    rw [h3, argDeriv_const_mul (f := fun q : ℂ × ℂ => (q.2 - q.1) * conj (imageGap q))
      (hd.differentiableAt.mul h4) (by simp) (mul_ne_zero h0 h5),
      argDeriv_mul hd.differentiableAt h4 h0 h5, argDeriv_conj, sub_eq_add_neg]
  have e3 := argDeriv_comp (f := gap) (g := Prod.swap) (x := q)
    (contDiff_gap.differentiable (by simp) _)
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).differentiableAt
  have e4 : fderiv ℝ (Prod.swap : ℂ × ℂ → ℂ × ℂ) q =
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ : ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).fderiv
  have e5 := DFunLike.congr_fun (e3.symm.trans e2) v
  rw [e4] at e5
  have e6 : argDeriv gap q.swap v.swap = argDeriv (fun q : ℂ × ℂ => q.2 - q.1) q v -
      argDeriv imageGap q v := e5
  show (2 * π)⁻¹ * (2 * argDeriv imageGap q v - (sweep q v - sweep q.swap v.swap)) =
    (2 * π)⁻¹ * (argDeriv gap q v - sweep q v) -
      (2 * π)⁻¹ * (argDeriv gap q.swap v.swap - sweep q.swap v.swap)
  rw [e6, e1]
  show _ = (2 * π)⁻¹ * ((argDeriv (fun q : ℂ × ℂ => q.2 - q.1) q v + argDeriv imageGap q v) - _) - _
  ring

/-- The difference of the kernel of the disc and its transpose as a smooth form. -/
def defect (x : ClosedBall (1 + 1) × ClosedBall (1 + 1)) :
    TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair
    (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (planeDefect q)) x

theorem defect_apply {x : ClosedBall (1 + 1) × ClosedBall (1 + 1)} (hx : x.1 ≠ x.2)
    (w : Fin 1 → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x) :
    defect x w = kernel x w - kernel x.swap fun i => ((w i).2, (w i).1) := by
  have h : defect x w = planeDefect (pointPair x) (mvfderiv (𝓡∂ (1 + 1)) point x.1 (w 0).1,
      mvfderiv (𝓡∂ (1 + 1)) point x.2 (w 0).2) := by
    rw [← mfderiv_pointPair]
    rfl
  have h2 : (kernel x.swap fun i => ((w i).2, (w i).1)) =
      planeKernel (pointPair x).swap (mvfderiv (𝓡∂ (1 + 1)) point x.2 (w 0).2,
        mvfderiv (𝓡∂ (1 + 1)) point x.1 (w 0).1) := kernel_apply x.swap _
  rw [h, h2, kernel_apply]
  exact planeDefect_apply (norm_point_le _) (norm_point_le _) (injective_point.ne hx) _

theorem contDiffAt_defect {x : ClosedBall (1 + 1)} (hx : (𝓡∂ (1 + 1)).IsInteriorPoint x) :
    ContDiffAt ℝ ∞ (formInChartB ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x, x) defect)
      (extChartAt ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x, x) (x, x)) := by
  have h1 : ‖point x‖ < 1 := (norm_point x).trans_lt ((ClosedBall.isInteriorPoint_iff x).1 hx)
  have h2 : imageGap (pointPair (x, x)) ≠ 0 := fun h => by
    have h3 : ‖point x * conj (point x)‖ = 1 :=
      (congrArg norm (sub_eq_zero.1 h).symm).trans norm_one
    rw [norm_mul, norm_conj] at h3
    nlinarith [norm_nonneg (point x)]
  have h3 := ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ)
    (0 : Fin 1)).contDiff.contDiffAt.comp _ (contDiffAt_planeDefect h2)).contDiffWithinAt
      (s := range 𝓘(ℝ, ℂ × ℂ))
  refine (contDiffWithinAt_formInChart_pullback (I := (𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1)))
    (Eventually.of_forall fun q => contMDiff_pointPair q)
    ((congrArg (fun F => ContDiffWithinAt ℝ ∞ F (range 𝓘(ℝ, ℂ × ℂ)) (pointPair (x, x)))
      (formInChart_modelSpace 𝓘(ℝ, ℂ × ℂ) (pointPair (x, x)) _)).mpr h3)).contDiffAt ?_
  refine mem_interior_iff_mem_nhds.1 ?_
  have h4 : (x, x) ∈ ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))).interior
      (ClosedBall (1 + 1) × ClosedBall (1 + 1)) := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨hx, hx⟩
  exact h4

variable {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)} (hs : IsClopen s)

/-- **The kernel of the disc is symmetric up to a smooth form.** -/
theorem isSymmetricUpToSmooth_kernel : IsSymmetricUpToSmooth (P := closedDisc s hs) kernel :=
  ⟨defect, fun _ hx => contDiffAt_defect hx, fun x hx w => (defect_apply hx w).trans (by
    rw [neg_one_pow_two, one_mul]
    rfl)⟩

end BVBFV.ClosedDisc
