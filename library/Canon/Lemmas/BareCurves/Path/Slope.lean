/-
The almost complex structures with slopes.
-/
import Canon.Lemmas.BareCurves.Phase
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Structures with slopes

The structure `slopeStructure f` of the cotangent bundle of three-space turns the base into the
fibres, with the slope `f`.

## Main results

* `BareCurves.slopeStructure_slopeStructure`, `BareCurves.phaseForm_slopeStructure`,
  `BareCurves.phaseForm_slopeStructure_pos`: for a positive slope it is a complex structure that is
  compatible with the symplectic form.
* `BareCurves.exists_smoothNorm`: a smooth function that is the norm outside a ball.
* `BareCurves.isSmoothFamily_of_contDiff`: smooth families of complex structures of a vector space.
-/

open Bundle Filter KnotContact Manifold Set
open scoped ContDiff

noncomputable section

namespace BareCurves

/-! ### Linear algebra -/

/-- The structure turns the fibres into the base. -/
theorem slopeStructure_apply (f : ℝ) (v : Phase) :
    slopeStructure f v = (f⁻¹ • v.2, -(f • v.1)) :=
  rfl

/-- It is a complex structure. -/
theorem slopeStructure_slopeStructure {f : ℝ} (hf : f ≠ 0) (v : Phase) :
    slopeStructure f (slopeStructure f v) = -v := by
  simp [slopeStructure_apply, hf, Prod.ext_iff]

/-- It preserves the symplectic form. -/
theorem phaseForm_slopeStructure {f : ℝ} (hf : f ≠ 0) (v w : Phase) :
    phaseForm ![slopeStructure f v, slopeStructure f w] = phaseForm ![v, w] := by
  simp only [phaseForm_apply, liouvillePairing, slopeStructure_apply, inner_neg_left,
    inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm v.1, real_inner_comm w.1]
  field_simp
  ring

/-- The values of the symplectic form on its lines. -/
theorem phaseForm_apply_slopeStructure (f : ℝ) (v : Phase) :
    phaseForm ![v, slopeStructure f v] = f⁻¹ * ‖v.2‖ ^ 2 + f * ‖v.1‖ ^ 2 := by
  simp [phaseForm_apply, liouvillePairing, slopeStructure_apply, inner_smul_left,
    inner_smul_right]

/-- The symplectic form is positive on its lines. -/
theorem phaseForm_slopeStructure_pos {f : ℝ} (hf : 0 < f) {v : Phase} (hv : v ≠ 0) :
    0 < phaseForm ![v, slopeStructure f v] := by
  rw [phaseForm_apply_slopeStructure]
  rcases not_and_or.1 (mt Prod.ext_iff.2 hv) with h0 | h0 <;>
  · have := norm_pos_iff.2 h0
    positivity

/-- It depends smoothly on the slope. -/
theorem contDiff_slopeStructure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f x ≠ 0) : ContDiff ℝ ∞ fun x => slopeStructure (f x) := by
  have h : ∀ f : ℝ, slopeStructure f =
      f⁻¹ • (ContinuousLinearMap.snd ℝ Space Space).prod (0 : Phase →L[ℝ] Space) -
        f • (0 : Phase →L[ℝ] Space).prod (ContinuousLinearMap.fst ℝ Space Space) := fun f => by
    ext v <;> simp [slopeStructure_apply]
  simp only [h]
  exact ((hf.inv h0).smul contDiff_const).sub (hf.smul contDiff_const)

/-! ### A smooth function that is the norm outside a ball -/

/-- There is a smooth function that is the norm outside a ball, is not smaller than the norm, and is
not steeper. -/
theorem exists_smoothNorm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {h : ℝ}
    (hh : 0 < h) : ∃ G : V → ℝ, ContDiff ℝ ∞ G ∧ (∀ y, h ≤ ‖y‖ → G y = ‖y‖) ∧ (∀ y, h / 2 ≤ G y) ∧
      (∀ y, ‖y‖ ≤ G y) ∧ ∀ y y', |G y - G y'| ≤ ‖y - y'‖ := by
  let l (s : ℝ) : ℝ := Real.smoothTransition (2 / h * s - 1)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hl0 : ∀ s ≤ h / 2, l s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hh]
    linarith)
  have hl1 : ∀ s, h ≤ s → l s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hh]
    linarith)
  let g (ρ : ℝ) : ℝ := h + ∫ s in h..ρ, l s
  have hg : ContDiff ℝ ∞ g := by
    have hd : ∀ ρ, HasDerivAt g (l ρ) ρ := fun ρ =>
      (hl.continuous.integral_hasStrictDerivAt h ρ).hasDerivAt.const_add h
    exact contDiff_infty_iff_deriv.2 ⟨fun ρ => (hd ρ).differentiableAt,
      (funext fun ρ => (hd ρ).deriv : deriv g = l) ▸ hl⟩
  have hsub : ∀ a b, g a - g b = ∫ s in b..a, l s := fun a b => by
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left] <;>
      exact hl.continuous.intervalIntegrable _ _
  have hlip : ∀ a b, |g a - g b| ≤ |a - b| := fun a b => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) (f := l) (C := 1)
      fun s _ => by
        rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
    rwa [one_mul, ← hsub] at this
  have hgh : g h = h := by simp [g]
  have hg1 : ∀ ρ, h ≤ ρ → g ρ = ρ := fun ρ hρ => by
    have h1 := hsub ρ h
    rw [intervalIntegral.integral_congr (g := fun _ => 1) fun s hs => hl1 s (by
      rw [uIcc_of_le hρ] at hs
      exact hs.1), hgh] at h1
    simpa using h1
  have hg0 : ∀ ρ ≤ h / 2, g ρ = g (h / 2) := fun ρ hρ => by
    rw [← sub_eq_zero, hsub, intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => hl0 s (by
      rw [uIcc_of_ge hρ] at hs
      exact hs.2)]
    simp
  have hgle : ∀ ρ, ρ ≤ g ρ := fun ρ => by
    rcases le_total h ρ with hρ | hρ
    · exact (hg1 ρ hρ).ge
    · have := (abs_le.1 (hlip h ρ)).2
      rw [hgh, abs_of_nonneg (sub_nonneg.2 hρ)] at this
      linarith
  refine ⟨fun y => g ‖y‖, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => hg1 _ hy, fun y => ?_,
    fun y => hgle _, fun y y' => (hlip _ _).trans (abs_norm_sub_norm_le y y')⟩
  · rcases eq_or_ne y 0 with rfl | hy
    · refine contDiffAt_const (c := g (h / 2)) |>.congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : V) (half_pos hh)] with y hy
      exact hg0 _ (mem_closedBall_zero_iff.1 hy)
    · exact hg.contDiffAt.comp y (contDiffAt_norm ℝ hy)
  · rcases le_total (h / 2) ‖y‖ with hy | hy
    · exact hy.trans (hgle _)
    · exact (hgle _).trans (hg0 _ hy).ge

/-! ### Fields of endomorphisms of a vector space -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth map to the endomorphisms of a vector space is a smooth section. -/
theorem contMDiffOn_endoField {J : ℝ × E → E →L[ℝ] E} {O : Set (ℝ × E)} (h : ContDiffOn ℝ ∞ J O) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × E => TotalSpace.mk'
        (E := fun x : E => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J q)) O := fun q hq => by
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [inCoordinates_tangent_bundle_core_model_space]
  exact (h q hq).contMDiffWithinAt.comp q
    (contMDiffWithinAt_fst.prodMk_space contMDiffWithinAt_snd) fun _ h => h

/-- A smooth family of complex structures of a vector space. -/
theorem isSmoothFamily_of_contDiff {J : ℝ × E → E →L[ℝ] E} (h : ContDiff ℝ ∞ J)
    (hJ : ∀ q v, J q (J q v) = -v) (t : ℝ) : IsSmoothFamily (fun t x => J (t, x)) t := by
  have h1 := contMDiffOn_endoField (h.contDiffOn (s := univ))
  refine ⟨univ, univ_mem, fun t _ => ⟨fun x => ContinuousLinearMap.ext (hJ (t, x)), fun x => ?_⟩,
    h1.mono (subset_univ _)⟩
  exact (h1.contMDiffAt (x := (t, x)) univ_mem).comp x
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt

end BareCurves
