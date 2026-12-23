/-
Exchanging the rays of two star-shaped bodies.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.Cone
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Rescaling rays between two gauges, the square and the disc

A linear isomorphism followed by a rescaling of rays carries the body of one gauge onto that of
another, level by level. Two instances are used for the model of a stage: the disc and the square
`[-1, 1]²`, with the first coordinate of the square along the imaginary axis, and the disc and the
trapezoid which is the section of a hole of the saddle block.
-/

open Set Metric Filter Topology

namespace DiscEmbedding

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → ℝ} {h : F → ℝ}

/-- The isomorphism `L`, rescaled on each ray so that the gauge `g` turns into the gauge `h`. -/
def rescale (g : E → ℝ) (h : F → ℝ) (L : E ≃L[ℝ] F) (x : E) : F := (g x / h (L x)) • L x

theorem rescale_zero (g : E → ℝ) (h : F → ℝ) (L : E ≃L[ℝ] F) : rescale g h L 0 = 0 := by
  simp [rescale]

theorem gauge_rescale (hg : IsGauge g) (hh : IsGauge h) (L : E ≃L[ℝ] F) (x : E) :
    h (rescale g h L x) = g x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [rescale_zero, hh.zero, hg.zero]
  have hp : 0 < h (L x) := hh.pos _ fun e => hx (L.map_eq_zero_iff.1 e)
  rw [rescale, hh.smul _ (div_nonneg (hg.nonneg x) hp.le), div_mul_cancel₀ _ hp.ne']

theorem rescale_rescale (hg : IsGauge g) (hh : IsGauge h) (L : E ≃L[ℝ] F) (x : E) :
    rescale h g L.symm (rescale g h L x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [rescale_zero, rescale_zero]
  have hp : 0 < h (L x) := hh.pos _ fun e => hx (L.map_eq_zero_iff.1 e)
  have hq : 0 < g x := hg.pos x hx
  rw [rescale, gauge_rescale hg hh, rescale, map_smul, L.symm_apply_apply,
    hg.smul _ (div_nonneg hq.le hp.le), smul_smul]
  exact (congrArg (· • x) (by field_simp)).trans (one_smul ℝ x)

theorem continuous_rescale [FiniteDimensional ℝ F] (hg : IsGauge g) (hh : IsGauge h)
    (L : E ≃L[ℝ] F) : Continuous (rescale g h L) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨C, hC⟩ := (hh.isCompact_le 1).isBounded.exists_norm_le
    rw [ContinuousAt, rescale_zero]
    refine squeeze_zero_norm (a := fun y => C * g y) (fun y => ?_) ?_
    · rcases eq_or_ne (rescale g h L y) 0 with e | e
      · rw [e, norm_zero]
        exact mul_nonneg ((norm_nonneg _).trans (hC 0 (by simp [hh.zero]))) (hg.nonneg y)
      have hp : 0 < g y := gauge_rescale hg hh L y ▸ hh.pos _ e
      have := hC ((g y)⁻¹ • rescale g h L y) (by
        show h _ ≤ 1
        rw [hh.smul _ (inv_nonneg.2 hp.le), gauge_rescale hg hh, inv_mul_cancel₀ hp.ne'])
      rwa [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp,
        mul_comm (g y)] at this
    · simpa [hg.zero] using (hg.continuous.tendsto 0).const_mul C
  · refine ContinuousAt.smul (hg.continuous.continuousAt.div
      (hh.continuous.comp L.continuous).continuousAt ?_) L.continuous.continuousAt
    exact (hh.pos _ fun e => hx (L.map_eq_zero_iff.1 e)).ne'

/-- The coordinates `(im, re)` of a complex number. -/
def imRe : ℂ ≃L[ℝ] ℝ × ℝ :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

theorem imRe_apply (b : ℂ) : imRe b = (b.im, b.re) := rfl

theorem imRe_symm_apply (v : ℝ × ℝ) : imRe.symm v = ⟨v.2, v.1⟩ :=
  imRe.injective (by rw [imRe.apply_symm_apply, imRe_apply])

/-- The disc onto the square, along rays. -/
def square : ℂ → ℝ × ℝ := rescale norm norm imRe

/-- The square onto the disc, along rays. -/
def round : ℝ × ℝ → ℂ := rescale norm norm imRe.symm

theorem norm_square (b : ℂ) : ‖square b‖ = ‖b‖ := gauge_rescale .norm .norm _ b

theorem norm_round (v : ℝ × ℝ) : ‖round v‖ = ‖v‖ := gauge_rescale .norm .norm _ v

theorem round_square (b : ℂ) : round (square b) = b := rescale_rescale .norm .norm imRe b

theorem square_round (v : ℝ × ℝ) : square (round v) = v :=
  rescale_rescale .norm .norm imRe.symm v

/-- The square coordinates are homogeneous. -/
theorem square_smul {r : ℝ} (hr : 0 ≤ r) (b : ℂ) : square (r • b) = r • square b := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · rw [zero_smul, zero_smul, square, rescale_zero]
  simp only [square, rescale, map_smul, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
  congr 1
  rw [mul_div_mul_left _ _ hr.ne', mul_comm]

theorem continuous_square : Continuous square := continuous_rescale .norm .norm _

theorem continuous_round : Continuous round := continuous_rescale .norm .norm _

theorem abs_square_le {b : ℂ} (hb : ‖b‖ ≤ 1) : |(square b).1| ≤ 1 ∧ |(square b).2| ≤ 1 :=
  ⟨(norm_fst_le (square b)).trans ((norm_square b).trans_le hb),
    (norm_snd_le (square b)).trans ((norm_square b).trans_le hb)⟩

/-- The section of a hole of the saddle block, about its middle: a trapezoid. -/
def sectionGauge (w : ℂ) : ℝ := max (4 * |w.im|) (4 / 5 * (|w.re| + w.im))

theorem isGauge_sectionGauge : IsGauge sectionGauge := by
  refine ⟨by unfold sectionGauge; fun_prop, fun r hr w => ?_, fun w hw => ?_⟩
  · simp only [sectionGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]
    ring_nf
  · by_contra hc
    simp only [sectionGauge, lt_max_iff, not_or, not_lt] at hc
    have hi : |w.im| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    rw [abs_eq_zero] at hi
    refine hw (Complex.ext (abs_nonpos_iff.1 ?_) hi)
    show |w.re| ≤ 0
    linarith

/-- The disc onto the section, along rays. -/
def sectionPoint : ℂ → ℂ := rescale norm sectionGauge (ContinuousLinearEquiv.refl ℝ ℂ)

theorem sectionGauge_sectionPoint (c : ℂ) : sectionGauge (sectionPoint c) = ‖c‖ :=
  gauge_rescale .norm isGauge_sectionGauge _ c

theorem sectionPoint_injective : Function.Injective sectionPoint :=
  (Function.LeftInverse.injective
    (rescale_rescale IsGauge.norm isGauge_sectionGauge (ContinuousLinearEquiv.refl ℝ ℂ)) :)

theorem exists_sectionPoint_eq (w : ℂ) : ∃ c, sectionPoint c = w :=
  ⟨_, rescale_rescale isGauge_sectionGauge IsGauge.norm (ContinuousLinearEquiv.refl ℝ ℂ) w⟩

theorem continuous_sectionPoint : Continuous sectionPoint :=
  continuous_rescale .norm isGauge_sectionGauge _

end

end DiscEmbedding
