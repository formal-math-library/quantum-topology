/-
Exponentially decaying maps of the strip are sections of class W^{1,p}.
-/
import Canon.FloerAnalysis.SobolevStrip
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Decaying maps as sections

Continuous maps of the strip decaying exponentially in the time are in every `L^q`, and continuously
differentiable ones, decaying with their derivative, give elements of `stripBoundarySpace`.

## Main results

* `FloerAnalysis.memLp_strip_of_decay`.
* `FloerAnalysis.exists_section_of_decay`.
-/

open Set MeasureTheory Filter
open scoped ENNReal ContDiff

noncomputable section

namespace FloerAnalysis

/-- `exp (-δ |t|)` is integrable on the line. -/
lemma integrable_exp_neg_const_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hδ) 0).congr_fun
      (fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun
      (fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]) measurableSet_Iic
  simpa using h2.union h1

/-- A product of an integrable function of the time with the constant one is integrable on the
strip. -/
lemma integrable_strip_comp_snd {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x : ℝ × ℝ => f x.2)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  simpa using (integrable_const (μ := volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ)).mul_prod hf

/-- A continuous map decaying exponentially in the time is in every `L^q` of the strip. -/
theorem memLp_strip_of_decay {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖f x‖ ≤ C * Real.exp (-δ * |x.2|))
    (q : ℝ≥0∞) :
    MemLp f q (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  have hm : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
  have hfm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (isClosed_Icc.prod isClosed_univ).measurableSet |> hf.continuousOn.aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hfm
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · refine memLp_top_of_bound hfm |C| (hm.mono fun x hx => (hC x hx).trans ?_)
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_
    exact mul_le_of_le_one_right (abs_nonneg C)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg _)))
  have hg : MemLp (fun x : ℝ × ℝ => C * Real.exp (-δ * |x.2|)) q
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    refine MemLp.const_mul ((integrable_norm_rpow_iff
      (by fun_prop : Continuous fun x : ℝ × ℝ => Real.exp (-δ * |x.2|)).aestronglyMeasurable
      hq0 hqtop).1 ?_) C
    refine (integrable_strip_comp_snd (integrable_exp_neg_const_mul_abs
      (mul_pos hδ (ENNReal.toReal_pos hq0 hqtop)))).congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_mul]
    ring_nf
  refine hg.mono hfm (hm.mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact (hC x hx).trans (le_abs_self _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A continuously differentiable map has its derivatives as weak derivatives. -/
theorem hasWeakPartial_of_contDiff {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (U : Set (ℝ × ℝ))
    (v : ℝ × ℝ) : HasWeakPartial U v u fun x => fderiv ℝ u x v := by
  intro w hw hw' hsupp
  have hd : Continuous fun x => fderiv ℝ u x v :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwd : Continuous fun x => fderiv ℝ w x v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable fun x => w x • fderiv ℝ u x v :=
    (hw.continuous.smul hd).integrable_of_hasCompactSupport hw'.smul_right
  have i2 : Integrable fun x => fderiv ℝ w x v • u x :=
    (hwd.smul hu.continuous).integrable_of_hasCompactSupport (hw'.fderiv_apply ℝ v).smul_right
  have i3 : Integrable fun x => w x • u x :=
    (hw.continuous.smul hu.continuous).integrable_of_hasCompactSupport hw'.smul_right
  refine ⟨i1.integrableOn, i2.integrableOn, ?_⟩
  have hz : ∀ x ∉ U, w x = 0 ∧ fderiv ℝ w x v = 0 := fun x hx => by
    have h : x ∉ tsupport w := fun h => hx (interior_subset (hsupp h))
    refine ⟨image_eq_zero_of_notMem_tsupport h, ?_⟩
    rw [fderiv_of_notMem_tsupport ℝ h, zero_apply]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (v := v) i2 i1 i3
    (fun x _ => hw.differentiable (by simp) x) (fun x _ => hu.differentiable one_ne_zero x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [(hz x hx).1, zero_smul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [(hz x hx).2, zero_smul]]
  exact h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A continuously differentiable map decaying with its derivative and meeting the boundary
conditions is a section. -/
theorem exists_section_of_decay {F₀ F₁ : ℝ → Submodule ℝ V} {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖u x‖ ≤ C * Real.exp (-δ * |x.2|) ∧
      ‖fderiv ℝ u x‖ ≤ C * Real.exp (-δ * |x.2|))
    (hb : ∀ t : ℝ, u (0, t) ∈ F₀ t ∧ u (1, t) ∈ F₁ t) :
    ∃ ξ : stripBoundarySpace F₀ F₁ p,
      ⇑(ξ : Lp (V × V × V) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
        =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
          fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1)) := by
  set J : ℝ × ℝ → V × V × V := fun x => (u x, fderiv ℝ u x (1, 0), fderiv ℝ u x (0, 1))
  have hd : Continuous fun x => fderiv ℝ u x := hu.continuous_fderiv one_ne_zero
  have hJ : MemLp J p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    refine memLp_strip_of_decay (hu.continuous.prodMk ((hd.clm_apply continuous_const).prodMk
      (hd.clm_apply continuous_const))) hδ (C := C) (fun x hx => ?_) p
    obtain ⟨h1, h2⟩ := hC x hx
    have hv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ u x v‖ ≤ C * Real.exp (-δ * |x.2|) := fun v hv =>
      ((ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_of_le_one_right (norm_nonneg _) hv)).trans h2
    exact max_le h1 (max_le (hv _ (by simp [Prod.norm_def])) (hv _ (by simp [Prod.norm_def])))
  have he := hJ.coeFn_toLp
  refine ⟨⟨hJ.toLp J, ⟨?_, ?_⟩, ?_⟩, he⟩
  · exact (hasWeakPartial_of_contDiff hu _ _).congr (he.mono fun x hx => by simp only [hx, J])
      (he.mono fun x hx => by simp only [hx, J])
  · exact (hasWeakPartial_of_contDiff hu _ _).congr (he.mono fun x hx => by simp only [hx, J])
      (he.mono fun x hx => by simp only [hx, J])
  · exact ⟨u, hu.continuous.continuousOn, he.mono fun x hx => by simp only [hx, J], hb⟩

end FloerAnalysis
