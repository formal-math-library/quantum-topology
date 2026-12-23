/-
Reflection of holomorphic functions across the real axis.
-/
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Reflection across the real axis

A function on the part of a symmetric open set in the closed upper half-plane that is continuous,
holomorphic off the axis and real on it continues to a holomorphic function commuting with
conjugation.  By Morera it is enough that the integral round a rectangle vanishes when the
rectangle lies on one side of the axis.

## Main result

* `Complex.exists_differentiableOn_eqOn_conj_symm`
-/

open Set Filter MeasureTheory
open scoped ComplexConjugate Interval Topology

namespace Complex

/-- The integrals round rectangles of a continuous function vanish if it is holomorphic off the
real axis. -/
theorem isConservativeOn_of_differentiableAt_off_real {U : Set ℂ} {g : ℂ → ℂ}
    (hg : ContinuousOn g U) (hd : ∀ x ∈ U, x.im ≠ 0 → DifferentiableAt ℂ g x) :
    IsConservativeOn g U := by
  have hside : ∀ a b : ℂ, Rectangle a b ⊆ U → (0 : ℝ) ∉ Ioo (min a.im b.im) (max a.im b.im) →
      wedgeIntegral a b g + wedgeIntegral b a g = 0 := fun a b hab h0 => by
    rw [wedgeIntegral_add_wedgeIntegral_eq]
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g a b
      (hg.mono hab) fun x hx => (hd x (hab ?_) ?_).differentiableWithinAt
    · exact ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
    · exact fun e => h0 (e ▸ hx.2)
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg]
  by_cases h0 : (0 : ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  swap
  · exact hside z w hzw h0
  have h0' : (0 : ℝ) ∈ uIcc z.im w.im := Ioo_subset_Icc_self h0
  have hlow : Rectangle z (⟨w.re, 0⟩ : ℂ) ⊆ U := Subset.trans
    (reProdIm_subset_iff.2 (prod_mono Subset.rfl (uIcc_subset_uIcc_left h0'))) hzw
  have hupp : Rectangle (⟨z.re, 0⟩ : ℂ) w ⊆ U := Subset.trans
    (reProdIm_subset_iff.2 (prod_mono Subset.rfl (uIcc_subset_uIcc_right h0'))) hzw
  have e₁ := hside z ⟨w.re, 0⟩ hlow (by simp; intros; linarith)
  have e₂ := hside ⟨z.re, 0⟩ w hupp (by simp; intros; linarith)
  rw [wedgeIntegral_add_wedgeIntegral_eq] at e₁ e₂ ⊢
  have hv : ∀ t ∈ uIcc z.re w.re,
      ContinuousOn (fun y : ℝ => g (t + y * I)) (uIcc z.im w.im) := fun t ht =>
    (hg.mono hzw).comp (by fun_prop) fun y hy => by simp [Rectangle, mem_reProdIm, ht, hy]
  have hsplit : ∀ t ∈ uIcc z.re w.re,
      ((∫ y : ℝ in z.im..(0 : ℝ), g (t + y * I)) + ∫ y : ℝ in (0 : ℝ)..w.im, g (t + y * I)) =
        ∫ y : ℝ in z.im..w.im, g (t + y * I) := fun t ht =>
    intervalIntegral.integral_add_adjacent_intervals
      ((hv t ht).mono (uIcc_subset_uIcc_left h0')).intervalIntegrable
      ((hv t ht).mono (uIcc_subset_uIcc_right h0')).intervalIntegrable
  simp only [smul_eq_mul] at e₁ e₂ ⊢
  rw [← hsplit z.re left_mem_uIcc, ← hsplit w.re right_mem_uIcc]
  linear_combination e₁ + e₂

/-- **Reflection across the real axis.**  A function continuous on the part of a symmetric open
set in the closed upper half-plane, holomorphic off the axis and real on it, agrees there with a
holomorphic function on the whole set that commutes with conjugation. -/
theorem exists_differentiableOn_eqOn_conj_symm {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hsymm : ∀ z ∈ U, conj z ∈ U) (hc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hreal : ∀ z ∈ U, z.im = 0 → (f z).im = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ EqOn g f (U ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ U, g (conj z) = conj (g z) := by
  classical
  refine ⟨fun z => if 0 ≤ z.im then f z else conj (f (conj z)), ?_,
    fun z hz => if_pos hz.2, fun z hz => ?_⟩
  swap
  · rcases lt_trichotomy z.im 0 with h | h | h
    · simp [not_le.2 h, h.le]
    · simp [conj_eq_iff_im.2 h, h, conj_eq_iff_im.2 (hreal z hz h)]
    · simp [not_le.2 h, h.le]
  have hneg : closure {z : ℂ | ¬ 0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
    closure_minimal (fun z (hz : ¬ 0 ≤ z.im) => (not_le.1 hz).le)
      (isClosed_le continuous_im continuous_const)
  have hcont : ContinuousOn (fun z => if 0 ≤ z.im then f z else conj (f (conj z))) U := by
    refine ContinuousOn.if (fun a ha => ?_) ?_ ?_
    · rw [frontier_eq_closure_inter_closure] at ha
      have h0 : a.im = 0 := le_antisymm (hneg ha.2.2)
        ((isClosed_le continuous_const continuous_im).closure_eq.le ha.2.1)
      rw [conj_eq_iff_im.2 h0, conj_eq_iff_im.2 (hreal a ha.1 h0)]
    · rwa [(isClosed_le continuous_const continuous_im).closure_eq]
    · refine (continuous_conj.comp_continuousOn (hc.comp continuous_conj.continuousOn
        fun z hz => ⟨hsymm z hz.1, ?_⟩)).mono (inter_subset_inter_right U hneg)
      simpa using hz.2
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).1
    ⟨isConservativeOn_of_differentiableAt_off_real hcont fun x hx him => ?_, hcont⟩
  rcases lt_or_gt_of_ne him with h | h
  · have hx' : DifferentiableAt ℂ f (conj x) := hd.differentiableAt
      ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
        ⟨hsymm x hx, by simpa using h⟩)
    have := hx'.conj_conj
    rw [conj_conj] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with y hy
    exact if_neg (not_le.2 hy)
  · refine (hd.differentiableAt ((hU.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
      ⟨hx, h⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with y hy
    exact if_pos (le_of_lt hy)

end Complex
