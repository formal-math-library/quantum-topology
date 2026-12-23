/-
A disc squeezed onto a segment of its axis.
-/
import Canon.Lemmas.FloerAnalysis.BP.PieceTools

/-!
# Squeezed discs

In a disc whose axis shows three points at `-1`, `0` and `1`, the map of the line that fixes them,
together with a scaling of the height, gives discs with the same three points whose part of radius
two lies in a thin rectangle about the segment.  Their two round circles meet the segment only
just beyond their ends and cross a vertical line between transversely.

## Main definitions

* `FloerAnalysis.BP.squeeze η ε`: the map of the plane.

## Main results

* `FloerAnalysis.BP.IsDisc.comp_squeeze`: the discs.
* `FloerAnalysis.BP.signedArea_squeezed_ne_zero`: their circles cross vertical lines.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The first coordinate goes by `segmentMap η`, the second is multiplied by `ε`. -/
def squeeze (η ε : ℝ) (z : ℂ) : ℂ :=
  ⟨segmentMap η z.re, ε * z.im⟩

theorem contDiff_squeeze (η ε : ℝ) : ContDiff ℝ ∞ (squeeze η ε) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_segmentMap η).comp Complex.reCLM.contDiff).prodMk
      (contDiff_const.mul Complex.imCLM.contDiff))

/-- The squeeze on the axis. -/
theorem squeeze_ofReal (η ε x : ℝ) : squeeze η ε x = (segmentMap η x : ℂ) := by
  apply Complex.ext <;> simp [squeeze]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℂ → S} {O : Set ℂ} {η ε : ℝ}

/-- A disc after a squeeze. -/
theorem IsDisc.comp_squeeze (h : IsDisc Φ O) (hη : 0 < η) (hε : 0 < ε) :
    IsDisc (Φ ∘ squeeze η ε) (squeeze η ε ⁻¹' O) := by
  refine ⟨h.isOpen.preimage (contDiff_squeeze η ε).continuous,
    h.contMDiffOn.comp (contDiff_squeeze η ε).contMDiff.contMDiffOn (mapsTo_preimage _ _),
    fun a ha b hb e => ?_, fun z hz => ?_⟩
  · have h1 := h.injOn ha hb e
    exact Complex.ext ((strictMono_segmentMap hη).injective (congrArg Complex.re h1))
      (mul_left_cancel₀ hε.ne' (congrArg Complex.im h1))
  · refine det_mfderiv_comp_pos ((contDiff_squeeze η ε).contMDiff.mdifferentiableAt (by simp))
      (h.mdifferentiableAt hz) ?_ (h.det_pos _ hz)
    let L : ℂ →L[ℝ] ℂ := (deriv (segmentMap η) z.re • Complex.reCLM).smulRight (1 : ℂ) +
      (ε • Complex.imCLM).smulRight Complex.I
    have hd : HasFDerivAt (squeeze η ε) L z := by
      have h1 : HasFDerivAt (fun w : ℂ => segmentMap η w.re)
          (deriv (segmentMap η) z.re • Complex.reCLM) z :=
        ((contDiff_segmentMap η).differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
          Complex.reCLM.hasFDerivAt
      refine ((h1.smul_const (1 : ℂ)).add
        ((Complex.imCLM.hasFDerivAt.const_smul ε).smul_const Complex.I)).congr_of_eventuallyEq
          (Eventually.of_forall fun w => ?_)
      apply Complex.ext <;> simp [squeeze]
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hd.fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (squeeze η ε) z = _)).symm
    show 0 < L.det
    rw [det_eq_im_conj_mul]
    simp [L, mul_pos (deriv_segmentMap_pos hη z.re) hε]

/-- The part of radius two is squeezed into the rectangle of half width `1 + δ` and half height
`δ`. -/
theorem squeeze_mem_rect {δ : ℝ} (hη : 0 < η) (hηδ : η ≤ δ) (hε : 0 < ε) (hεδ : 2 * ε ≤ δ)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 2) :
    |(squeeze η ε z).re| ≤ 1 + δ ∧ |(squeeze η ε z).im| ≤ δ := by
  rw [mem_closedBall_zero_iff] at hz
  refine ⟨(abs_segmentMap_le hη ((Complex.abs_re_le_norm z).trans hz)).trans (by linarith), ?_⟩
  show |ε * z.im| ≤ δ
  rw [abs_mul, abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz) hε.le).trans (by linarith)

/-- The left closed disc is squeezed to the left of `δ`. -/
theorem squeeze_re_le {δ : ℝ} (hη : 0 < η) (hηδ : η ≤ δ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (-(1 / 2) : ℂ) 1) : (squeeze η ε z).re ≤ δ := by
  have h1 : z.re ≤ 1 / 2 := by
    have := (Complex.re_le_norm (z - -(1 / 2))).trans (mem_closedBall_iff_norm.1 hz)
    norm_num at this
    linarith
  refine ((strictMono_segmentMap hη).monotone h1).trans ?_
  rw [segmentMap_of_abs_le (by norm_num), div_le_iff₀ (by positivity)]
  nlinarith

/-- The velocity of the left circle in the squeezed disc. -/
theorem hasDerivAt_squeeze_circle (η ε θ : ℝ) :
    HasDerivAt (fun φ : ℝ => squeeze η ε (-(1 / 2) + (Circle.exp φ : ℂ)))
      (⟨deriv (segmentMap η) (-(1 / 2) + Real.cos θ) * (-Real.sin θ), ε * Real.cos θ⟩ : ℂ) θ := by
  have h1 : HasDerivAt (fun φ : ℝ => segmentMap η (-(1 / 2) + Real.cos φ))
      (deriv (segmentMap η) (-(1 / 2) + Real.cos θ) * (-Real.sin θ)) θ :=
    ((contDiff_segmentMap η).differentiable (by simp) _).hasDerivAt.comp θ
      ((Real.hasDerivAt_cos θ).const_add _)
  have h2 : HasDerivAt (fun φ : ℝ => ε * Real.sin φ) (ε * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul ε
  refine ((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_of_eventuallyEq
    (Eventually.of_forall fun φ => ?_)).congr_deriv ?_
  · apply Complex.ext <;>
      simp [squeeze, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        -Complex.ofReal_sin, -Complex.ofReal_cos]
  · apply Complex.ext <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos]

/-- The left circle of a squeezed disc, as a curve in the disc. -/
theorem IsDisc.velocity_squeezed (h : IsDisc Φ O) (hη : 0 < η) (hε : 0 < ε) {θ : ℝ}
    (hO : squeeze η ε (-(1 / 2) + (Circle.exp θ : ℂ)) ∈ O) :
    HeegaardFloer.velocity (discCircle (Φ ∘ squeeze η ε) (-(1 / 2))) (Circle.exp θ) =
      curveVelocity (Φ ∘ fun φ : ℝ => squeeze η ε (-(1 / 2) + (Circle.exp φ : ℂ))) θ := by
  have hψ := h.comp_squeeze hη hε
  have hexp : HasDerivAt (fun φ : ℝ => -(1 / 2 : ℂ) + (Circle.exp φ : ℂ))
      ((Circle.exp θ : ℂ) * Complex.I) θ := by
    simpa [Circle.coe_exp] using
      (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp).const_add (-(1 / 2 : ℂ))
  rw [hψ.velocity_discCircle hO]
  exact (curveVelocity_comp (Φ := Φ ∘ squeeze η ε) (g := fun φ : ℝ => -(1 / 2 : ℂ) +
    (Circle.exp φ : ℂ)) (hψ.mdifferentiableAt hO) hexp).symm

/-- The image of the left circle crosses a vertical line at `x₀ ∈ (-1, 0)` transversely. -/
theorem signedArea_squeezed_ne_zero [RiemannSurface S] (h : IsDisc Φ O) (hη : 0 < η)
    (hε : 0 < ε) {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 0) {s t : Circle}
    (hsO : squeeze η ε (-(1 / 2) + s) ∈ O) (hre : (squeeze η ε (-(1 / 2) + s)).re = x₀)
    (hev : ∀ᶠ y in 𝓝 (squeeze η ε (-(1 / 2) + s)), Φ y ∈ range c → y.re = x₀)
    (hst : discCircle (Φ ∘ squeeze η ε) (-(1 / 2)) s = c t) :
    signedArea (HeegaardFloer.velocity (discCircle (Φ ∘ squeeze η ε) (-(1 / 2))) s)
      (HeegaardFloer.velocity c t) ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have hre' : segmentMap η (-(1 / 2) + Real.cos θ) = x₀ := by
    rw [← hre]
    simp [squeeze, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hsin : Real.sin θ ≠ 0 := fun h0 => by
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h1 | h1 <;> rw [h1] at hre'
    · norm_num [segmentMap_of_abs_le] at hre'
      have : 0 < η * (1 / 2) / (1 + η) := by positivity
      linarith [hx₀.2]
    · have := (strictMono_segmentMap hη) (show (-(1 / 2) + -1 : ℝ) < -1 by norm_num)
      rw [segmentMap_neg_one hη] at this
      linarith [hx₀.1]
  have hkey := h.signedArea_ne_zero_of_vertical hc (s := t) (x := θ)
    (g := fun φ : ℝ => squeeze η ε (-(1 / 2) + (Circle.exp φ : ℂ))) hsO hst.symm
    (hre.symm ▸ hev) (hasDerivAt_squeeze_circle η ε θ)
    (mul_ne_zero (deriv_segmentMap_pos hη _).ne' (neg_ne_zero.2 hsin))
  rw [h.velocity_squeezed hη hε hsO, signedArea_swap]
  exact neg_ne_zero.2 hkey

end FloerAnalysis.BP

end
