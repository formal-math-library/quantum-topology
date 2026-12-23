/-
Definitions and first lemmas: decaying sections realised in `W^{1,p}`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation.Core

/-!
# Decaying sections realised in `W^{1,p}`: definitions and first lemmas
-/

open Set Filter MeasureTheory Topology SingularInstanton
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip stripTargets stripSections stripForms)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The decaying sections as sections of class `W^{1,p}`. -/
def sectionEmb (hp' : p ≠ ⊤) : sectionSubmodule d →ₗ[ℝ] TR.StripSections d p where
  toFun u := (exists_section_classicalJet hp' u).choose
  map_add' u v := section_ext <| by
    filter_upwards [(exists_section_classicalJet (p := p) hp' (u + v)).choose_spec,
      Lp.coeFn_add (CR.jet (exists_section_classicalJet (p := p) hp' u).choose)
        (CR.jet (exists_section_classicalJet (p := p) hp' v).choose),
      (exists_section_classicalJet (p := p) hp' u).choose_spec,
      (exists_section_classicalJet (p := p) hp' v).choose_spec, CR.ae_mem_strip]
      with x h₁ h₂ h₃ h₄ hx
    rw [h₁]
    refine Eq.trans ?_ h₂.symm
    rw [Pi.add_apply, h₃, h₄]
    have hd : ∀ w : sectionSubmodule d,
        DifferentiableWithinAt ℝ (w : ℝ × ℝ → Fin d → ℂ) strip x := fun w =>
      (w.2.1.2.1 x hx).differentiableWithinAt (by simp)
    simp [TR.classicalJet, fderivWithin_add (uniqueDiffOn_strip x hx) (hd u) (hd v)]
  map_smul' c u := section_ext <| by
    filter_upwards [(exists_section_classicalJet (p := p) hp' (c • u)).choose_spec,
      Lp.coeFn_smul c (CR.jet (exists_section_classicalJet (p := p) hp' u).choose),
      (exists_section_classicalJet (p := p) hp' u).choose_spec, CR.ae_mem_strip]
      with x h₁ h₂ h₃ hx
    rw [h₁]
    refine Eq.trans ?_ h₂.symm
    rw [Pi.smul_apply, h₃]
    simp [TR.classicalJet, fderivWithin_const_smul (uniqueDiffOn_strip x hx)
      ((u.2.1.2.1 x hx).differentiableWithinAt (by simp))]

/-- The jet of a decaying section is classical. -/
theorem jet_sectionEmb (hp' : p ≠ ⊤) (u : sectionSubmodule d) :
    ⇑(CR.jet (sectionEmb (p := p) hp' u)) =ᵐ[stripVolume] TR.classicalJet (u : ℝ × ℝ → Fin d → ℂ) :=
  (exists_section_classicalJet hp' u).choose_spec

/-- The admitted right-hand sides as classes in `L^p`. -/
def targetEmb (hp' : p ≠ ⊤) : targetSubmodule d →ₗ[ℝ] Lp (Fin d → ℂ) p stripVolume where
  toFun f := MemLp.toLp (f : ℝ × ℝ → Fin d → ℂ) (memLp_of_mem_stripTargets hp' f.2)
  map_add' f g := MemLp.toLp_add (memLp_of_mem_stripTargets hp' f.2)
    (memLp_of_mem_stripTargets hp' g.2)
  map_smul' c f := MemLp.toLp_const_smul c (memLp_of_mem_stripTargets hp' f.2)

/-- The class of an admitted right-hand side, almost everywhere. -/
theorem targetEmb_ae_eq (hp' : p ≠ ⊤) (f : targetSubmodule d) :
    ⇑(targetEmb (p := p) hp' f) =ᵐ[stripVolume] (f : ℝ × ℝ → Fin d → ℂ) :=
  (memLp_of_mem_stripTargets hp' f.2).coeFn_toLp

/-- The admitted right-hand sides are dense in `L^p`. -/
theorem denseRange_targetEmb (hp' : p ≠ ⊤) : DenseRange (targetEmb (d := d) (p := p) hp') := by
  refine Metric.dense_iff.2 fun F ε hε => ?_
  obtain ⟨g, hgc, hg, hd⟩ := (Lp.memLp F).exist_eLpNorm_sub_le hp' Fact.out (half_pos hε)
  refine ⟨_, ?_, mem_range_self ⟨indicator strip g, indicator_mem_stripTargets hgc hg⟩⟩
  rw [Metric.mem_ball, dist_comm, Lp.dist_def]
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (ENNReal.toReal_le_of_le_ofReal
    (half_pos hε).le hd)) (half_lt_self hε)
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [targetEmb_ae_eq (p := p) hp'
    ⟨indicator strip g, indicator_mem_stripTargets hgc hg⟩, CR.ae_mem_strip] with x h hx
  rw [Pi.sub_apply, Pi.sub_apply, h]
  exact congrArg (_ - ·) (indicator_of_mem (show x ∈ strip from hx) g)

variable {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator at a decaying section is the formula, when that is an admitted right-hand
side. -/
theorem linOperator_sectionEmb (hp' : p ≠ ⊤) (hA : ContinuousOn A strip) (hB : ContinuousOn B strip)
    (hb : ∃ C, ∀ x ∈ strip, ‖A x‖ ≤ C ∧ ‖B x‖ ≤ C) (u : sectionSubmodule d) (f : targetSubmodule d)
    (h : ∀ x ∈ Transverse.openStrip, fderiv ℝ (u : ℝ × ℝ → Fin d → ℂ) x (1, 0) +
      A x (fderiv ℝ (u : ℝ × ℝ → Fin d → ℂ) x (0, 1)) + B x ((u : ℝ × ℝ → Fin d → ℂ) x) =
        (f : ℝ × ℝ → Fin d → ℂ) x) :
    TR.linOperator A B (sectionEmb (p := p) hp' u) = targetEmb hp' f := by
  refine Lp.ext ?_
  have hae : ∀ᵐ x ∂stripVolume, x ∈ Transverse.openStrip := by
    rw [show stripVolume = Measure.restrict volume Transverse.openStrip by
      rw [Transverse.openStrip, ← CR.interior_strip]; exact TR.restrict_interior_strip.symm]
    exact ae_restrict_mem Transverse.isOpen_openStrip.measurableSet
  filter_upwards [TR.linOperator_ae_eq (p := p) hA hB hb (sectionEmb hp' u),
    jet_sectionEmb (p := p) hp' u, targetEmb_ae_eq (p := p) hp' f, hae] with x h₁ h₂ h₃ hx
  rw [h₁, h₂, h₃, ← h x hx]
  simp only [TR.classicalJet, fderivWithin_of_mem_nhds (mem_of_superset
    (Transverse.isOpen_openStrip.mem_nhds hx) Transverse.openStrip_subset_strip)]

end FloerAnalysis.Orientation
