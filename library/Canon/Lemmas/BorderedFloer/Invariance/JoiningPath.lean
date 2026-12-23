/-
Two structures split over one region are joined by a smooth path of such structures.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Joining split structures

Scaling a structure of the surface towards the complex structure keeps it compatible with the
orientation and keeps it split where it is split.  So two structures split over one region are
the ends of a path of such structures, smooth in the moment, the strip coordinate and the point.

## Main results

* `BorderedFloer.scaledPath_mem_structuresSplitOver`: scaling keeps split structures.
* `BorderedFloer.exists_joiningPath`: the path.
* `BorderedFloer.exists_joiningPath_of_admissible`: the path between admissible structures.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace BorderedFloer

open AnalyticBorderedDiagram FloerAnalysis FloerAnalysis.Scaling

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V : Set H.Surface} {J₀ J₁ : H.StructureFamily}

/-- A split structure has square `-1` and tames the inner product of the plane. -/
theorem structure_tames (hJ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : H.Surface) :
    modelMap (J₀ s a) * modelMap (J₀ s a) = -1 ∧
      ∀ v : ℂ, v ≠ 0 → 0 < innerSL ℝ (Complex.I • v) (modelMap (J₀ s a) v) := by
  refine ⟨ContinuousLinearMap.ext fun v => hJ.1.1 s hs a v, fun v hv => ?_⟩
  have h : 0 < (starRingEnd ℂ v * modelMap (J₀ s a) v).im := (hJ.2 s hs).1 a v hv
  simp only [innerSL_apply_apply, Complex.inner, smul_eq_mul, map_mul, Complex.conj_I]
  simpa [Complex.mul_re, Complex.mul_im, mul_comm] using h

/-- The inner product of the plane has the properties of a form for scaling. -/
theorem innerSL_plane : (∀ a b : ℂ, innerSL ℝ a b = innerSL ℝ b a) ∧
    (∀ a b : ℂ, innerSL ℝ (Complex.I • a) (Complex.I • b) = innerSL ℝ a b) ∧
    ∀ a : ℂ, a ≠ 0 → 0 < innerSL ℝ a a := by
  refine ⟨fun a b => real_inner_comm b a, fun a b => ?_, fun a ha => ?_⟩
  · simp only [innerSL_apply_apply, Complex.inner, smul_eq_mul, map_mul, Complex.conj_I]
    simp [Complex.mul_re, Complex.mul_im]
  · simpa using real_inner_self_pos.2 ha

/-- The inverses that enter the scaling of a split structure exist. -/
theorem isUnit_scaling (hJ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : H.Surface) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (modelMap (J₀ s a) + mulI ℂ) ∧
      IsUnit (1 + t • deviation (modelMap (J₀ s a))) := by
  obtain ⟨h1, h2, h3⟩ := innerSL_plane
  obtain ⟨hsq, htame⟩ := structure_tames hJ hs a
  exact ⟨isUnit_add_mulI_of_pos (innerSL ℝ) h3 htame,
    isUnit_one_add_smul_deviation (innerSL ℝ) h1 h2 h3 hsq htame ht⟩

/-- **Scaling keeps split structures.** -/
theorem scaledPath_mem_structuresSplitOver
    (hJ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (scaledPath (fun _ _ => t) J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
      H.structuresSplitOver V := by
  refine ⟨isAlmostComplexPath_scaledPath hJ.1 contMDiffOn_const
    fun s hs a => isUnit_scaling hJ hs a ht, fun s hs => ⟨fun a v => ?_, fun a ha v => ?_⟩⟩
  · intro w hv
    obtain ⟨h1, h2, h3⟩ := innerSL_plane
    obtain ⟨hsq, htame⟩ := structure_tames hJ hs a
    have h : 0 < innerSL ℝ (Complex.I • v) (scaleToI t (modelMap (J₀ s a)) v) :=
      scaleToI_pos (innerSL ℝ) h1 h2 h3 hsq htame ht hv
    simp only [innerSL_apply_apply, Complex.inner, smul_eq_mul, map_mul, Complex.conj_I] at h
    have hw : w = scaleToI t (modelMap (J₀ s a)) v := rfl
    rw [hw]
    simpa [Complex.mul_re, Complex.mul_im, mul_comm] using h
  · intro w
    exact scaledPath_apply_of_eq (fun v => (hJ.2 s hs).2 a ha v) v

/-- The coefficients of a scaled split structure are the scaled coefficients. -/
theorem coefficients_scaled
    (hJ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x₀ : H.Surface) {q : ℝ × ℂ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :
    IsUnit (coefficients J₀ x₀ q + mulI ℂ) ∧ IsUnit (1 + t • deviation (coefficients J₀ x₀ q)) ∧
      coefficients (scaledPath (fun _ _ => t) J₀) x₀ q = scaleToI t (coefficients J₀ x₀ q) := by
  obtain ⟨s, y⟩ := q
  obtain ⟨hs, hy⟩ := hq
  obtain ⟨h1, h2⟩ := isUnit_scaling hJ hs ((extChartAt 𝓘(ℝ, ℂ) x₀).symm y) ht
  exact coefficients_scaledPath (ρ := fun _ _ => t) x₀ hy h1 h2

/-- The scaled coefficients are smooth in the scaling, `s` and the coordinates together. -/
theorem contDiffOn_scaled
    (hJ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ01 : ∀ t, ρ t ∈ Icc (0 : ℝ) 1) (x₀ : H.Surface) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℂ) => scaleToI (ρ a.1) (coefficients J₀ x₀ a.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target)) := by
  intro a ha
  obtain ⟨hu₁, hu₂, -⟩ := coefficients_scaled hJ (hρ01 a.1) x₀ ha.2
  exact ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × (ℂ →L[ℝ] ℂ) => scaleToI w.1 w.2)
    (f := fun a : ℝ × (ℝ × ℂ) => (ρ a.1, coefficients J₀ x₀ a.2)) a
    (contDiffAt_scaleToI hu₁ hu₂)
    ((hρ.comp contDiff_fst).contDiffWithinAt.prodMk
      (((contDiffOn_coefficients hJ.1.2 x₀).comp contDiff_snd.contDiffOn
        (fun b hb => hb.2)) a ha))

/-- **A joining path.** Two structures split over a region are the values for `τ ≤ 0` and for
`1 ≤ τ` of a smooth path of structures split over it. -/
theorem exists_joiningPath
    (h₀ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h₁ : (J₁ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ γ : ℝ → H.StructureFamily,
      (∀ τ, (γ τ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) ∧
      (∀ τ ≤ 0, γ τ = J₀) ∧ (∀ τ, 1 ≤ τ → γ τ = J₁) ∧
      ∀ x₀, ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℂ) => coefficients (γ a.1) x₀ a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target)) := by
  classical
  set ρ₀ : ℝ → ℝ := fun t => Real.smoothTransition (1 - 3 * t) with hρ₀
  set ρ₁ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2) with hρ₁
  have h01 : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  set γ : ℝ → H.StructureFamily := fun t =>
    if t ≤ 0 then J₀ else if 1 ≤ t then J₁ else
      if t ≤ 1 / 2 then scaledPath (fun _ _ => ρ₀ t) J₀ else scaledPath (fun _ _ => ρ₁ t) J₁
    with hγ
  refine ⟨γ, fun t => ?_, fun t ht => if_pos ht, fun t ht => ?_, fun x₀ => ?_⟩
  · simp only [hγ]
    split_ifs
    exacts [h₀, h₁, scaledPath_mem_structuresSplitOver h₀ (h01 _),
      scaledPath_mem_structuresSplitOver h₁ (h01 _)]
  · simp only [hγ, if_pos ht, if_neg (by linarith : ¬ t ≤ 0)]
  set T := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target
  have hval : ∀ t, ∀ q ∈ T,
      (t < 2 / 3 → coefficients (γ t) x₀ q = scaleToI (ρ₀ t) (coefficients J₀ x₀ q)) ∧
        (1 / 3 < t → coefficients (γ t) x₀ q = scaleToI (ρ₁ t) (coefficients J₁ x₀ q)) := by
    intro t q hq
    obtain ⟨hu₀, -, he₀⟩ := coefficients_scaled h₀ (h01 (1 - 3 * t)) x₀ hq
    obtain ⟨hu₁, -, he₁⟩ := coefficients_scaled h₁ (h01 (3 * t - 2)) x₀ hq
    have hsq : ∀ {K : H.StructureFamily},
        (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V →
        coefficients K x₀ q * coefficients K x₀ q = -1 := by
      intro K hK
      obtain ⟨u, -, hcoef⟩ := exists_chartUnit x₀ hq.2
      obtain ⟨h, -⟩ := structure_tames hK hq.1 ((extChartAt 𝓘(ℝ, ℂ) x₀).symm q.2)
      rw [show q = (q.1, q.2) from rfl, hcoef]
      simp only [mul_assoc, u.inv_mul_cancel_left]
      rw [← mul_assoc (modelMap _) (modelMap _), h]
      simp
    constructor
    · intro ht
      simp only [hγ]
      by_cases hl : t ≤ 0
      · rw [if_pos hl, hρ₀]
        simp only [Real.smoothTransition.one_of_one_le (x := 1 - 3 * t) (by linarith)]
        rw [scaleToI_one (hsq h₀) hu₀]
      rw [if_neg hl, if_neg (by linarith : ¬ (1 : ℝ) ≤ t)]
      split_ifs with h
      · exact he₀
      · rw [he₁, show ρ₀ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), scaleToI_zero, scaleToI_zero]
    · intro ht
      simp only [hγ]
      rw [if_neg (by linarith : ¬ t ≤ 0)]
      by_cases hl : 1 ≤ t
      · rw [if_pos hl, hρ₁]
        simp only [Real.smoothTransition.one_of_one_le (x := 3 * t - 2) (by linarith)]
        rw [scaleToI_one (hsq h₁) hu₁]
      rw [if_neg hl]
      split_ifs with h
      · rw [he₀, show ρ₁ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), scaleToI_zero, scaleToI_zero]
      · exact he₁
  have hs₀ := contDiffOn_scaled h₀ (ρ := ρ₀)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun t => h01 _) x₀
  have hs₁ := contDiffOn_scaled h₁ (ρ := ρ₁)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun t => h01 _) x₀
  intro a ha
  by_cases hlt : a.1 < 2 / 3
  · refine (hs₀ a ha).congr_of_eventuallyEq_of_mem ?_ ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)] with b hb hb'
    exact (hval b.1 b.2 hb.2).1 hb'
  · refine (hs₁ a ha).congr_of_eventuallyEq_of_mem ?_ ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 3 : ℝ) < a.1 by linarith [not_lt.1 hlt]))] with b hb hb'
    exact (hval b.1 b.2 hb.2).2 hb'

/-- Two admissible structures are joined by a smooth path of structures split over one
neighbourhood of the puncture, constant before `0` and after `1`. -/
theorem exists_joiningPath_of_admissible
    (h₀ : (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.admissibleStructures)
    (h₁ : (J₁ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.admissibleStructures) :
    ∃ W ∈ 𝓝 H.puncture, ∃ γ : ℝ → H.StructureFamily,
      (∀ τ, (γ τ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver W) ∧
      (∀ τ ≤ 0, γ τ = J₀) ∧ (∀ τ, 1 ≤ τ → γ τ = J₁) ∧
      ∀ x₀, ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × ℂ) => coefficients (γ a.1) x₀ a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) x₀).target)) := by
  obtain ⟨V₀, hV₀, hJ₀⟩ := h₀
  obtain ⟨V₁, hV₁, hJ₁⟩ := h₁
  exact ⟨V₀ ∩ V₁, Filter.inter_mem hV₀ hV₁, exists_joiningPath
    ⟨hJ₀.1, fun s hs => ⟨(hJ₀.2 s hs).1, fun a ha => (hJ₀.2 s hs).2 a ha.1⟩⟩
    ⟨hJ₁.1, fun s hs => ⟨(hJ₁.2 s hs).1, fun a ha => (hJ₁.2 s hs).2 a ha.2⟩⟩⟩

end BorderedFloer
