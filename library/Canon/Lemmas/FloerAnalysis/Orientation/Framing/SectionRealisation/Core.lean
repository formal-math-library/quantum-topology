/-
Decaying sections in the space of sections of class `W^{1,p}`, and regularity of solutions of
Fredholm equations with decaying right-hand side.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.Transverse.DecayingPreimage
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Decaying sections realised in `W^{1,p}`

* `FloerAnalysis.Orientation.stripVolume`: Lebesgue measure on the strip.
* `FloerAnalysis.Orientation.exists_section_classicalJet`: a decaying section has a section of class
  `W^{1,p}` with its jet.
* `FloerAnalysis.Orientation.section_ext`: sections of class `W^{1,p}` with the same jet almost
  everywhere are equal.
* `FloerAnalysis.Orientation.indicator_mem_stripTargets`: the restriction to the strip of a smooth
  map with compact support is an admitted right-hand side.
* `FloerAnalysis.Orientation.eq_zero_of_forms`: a map killed by all forms at all points of the strip
  that vanishes off it is zero.
* `FloerAnalysis.Orientation.eq_zero_of_rep`: a section whose representative vanishes is zero.
-/

open Set Filter MeasureTheory Topology SingularInstanton
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip stripTargets stripSections stripForms)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Lebesgue measure on the strip. -/
abbrev stripVolume : Measure (ℝ × ℝ) :=
  Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))

/-- An admitted right-hand side and its derivative decay exponentially at a common rate. -/
theorem exists_decay_one {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    ∃ k > 0, ∃ K : ℝ, ∀ x ∈ strip, ‖f x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ f strip x‖ ≤ K * Real.exp (-k * |x.2|) := by
  obtain ⟨δ, hδ, C, hC⟩ := hf.2.2 0
  obtain ⟨δ', hδ', C', hC'⟩ := hf.2.2 1
  refine ⟨min δ δ', lt_min hδ hδ', max |C| |C'|, fun x hx => ⟨?_, ?_⟩⟩
  · have h := exp_bound_mono (min_le_left δ δ') x.2 (hC x hx)
    rw [norm_iteratedFDerivWithin_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have h := exp_bound_mono (min_le_right δ δ') x.2 (hC' x hx)
    rw [← norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_strip hx,
      norm_iteratedFDerivWithin_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- An admitted right-hand side is in `L^p`. -/
theorem memLp_of_mem_stripTargets (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) : MemLp f p stripVolume := by
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one hf
  refine (TR.memLp_exp_decay (zero_lt_one.trans_le Fact.out).ne' hp' K hk).mono
    (CR.aestronglyMeasurable_strip hf.2.1.continuousOn) ?_
  filter_upwards [CR.ae_mem_strip] with x hx using (hK x hx).1.trans (le_abs_self _)

/-- A decaying section has a section of class `W^{1,p}` with its jet. -/
theorem exists_section_classicalJet (hp' : p ≠ ⊤) (u : sectionSubmodule d) :
    ∃ ξ : TR.StripSections d p, ⇑(CR.jet ξ) =ᵐ[stripVolume]
      TR.classicalJet (u : ℝ × ℝ → Fin d → ℂ) := by
  by_contra hG
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one u.2.1
  refine hG ?_
  exact TR.exists_section_of_decay hp' (u.2.1.2.1.of_le (by exact_mod_cast le_top))
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun t => ⟨fun k => (u.2.2 t).1 k, fun k => (u.2.2 t).2 k⟩) hk hK

/-- Sections of class `W^{1,p}` with the same jet almost everywhere are equal. -/
theorem section_ext {ξ η : TR.StripSections d p} (h : ⇑(CR.jet ξ) =ᵐ[stripVolume] CR.jet η) :
    ξ = η :=
  Subtype.ext (Lp.ext h)

/-- The restriction to the strip of a smooth map with compact support is an admitted right-hand
side. -/
theorem indicator_mem_stripTargets {g : ℝ × ℝ → Fin d → ℂ} (hgc : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) : indicator strip g ∈ stripTargets d := by
  refine ⟨fun x hx => indicator_of_notMem hx _,
    hg.contDiffOn.congr fun x hx => indicator_of_mem hx _, fun n => ⟨1, one_pos, ?_⟩⟩
  have hc : Continuous fun x : ℝ × ℝ => iteratedFDeriv ℝ n g x :=
    hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := Continuous.bounded_above_of_compact_support
    ((hc.norm).mul (Real.continuous_exp.comp continuous_snd.abs))
    (((hgc.iteratedFDeriv n).norm).mul_right)
  refine ⟨C, fun x hx => ?_⟩
  rw [iteratedFDerivWithin_congr (fun y hy => indicator_of_mem hy g) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_strip
      (hg.contDiffAt.of_le (by exact_mod_cast le_top)) hx]
  have h := hC x
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Real.norm_eq_abs, Real.abs_exp,
    abs_norm] at h
  rw [show -(1 : ℝ) * |x.2| = -|x.2| by ring, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  exact h

/-- A map killed by all forms at all points of the strip that vanishes off it is zero. -/
theorem eq_zero_of_forms {u : ℝ × ℝ → Fin d → ℂ} (h0 : ∀ x ∉ strip, u x = 0)
    (h : ∀ x ∈ strip, ∀ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, ℓ (u x) = 0) : u = 0 := by
  funext x k
  by_cases hx : x ∈ strip
  · exact Complex.ext (h x hx (Complex.reCLM.comp (ContinuousLinearMap.proj k)))
      (h x hx (Complex.imCLM.comp (ContinuousLinearMap.proj k)))
  · simp [h0 x hx]

/-- A section whose representative vanishes is zero. -/
theorem eq_zero_of_rep {w : TR.StripSections d p} (h : CR.rep w = 0) : w = 0 := by
  have h0 : (fun x => (CR.jet w x).1) =ᵐ[stripVolume] fun _ => 0 :=
    (CR.rep_ae_eq w).trans (Eventually.of_forall fun x => congrFun h x)
  have hj : TR.classicalJet (fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) = fun _ => 0 := by
    funext x
    simp [TR.classicalJet]
  have h1 := TR.jet_ae_eq (p := p) (f := fun _ : ℝ × ℝ => (0 : Fin d → ℂ)) contDiffOn_const
    (by rw [hj]; exact MemLp.zero) w h0
  rw [hj] at h1
  exact section_ext (h1.trans (Lp.coeFn_zero _ p stripVolume).symm)

end FloerAnalysis.Orientation
