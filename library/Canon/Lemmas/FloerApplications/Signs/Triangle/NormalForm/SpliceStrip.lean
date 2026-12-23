/-
The Banach spaces of the strip as a strip with no puncture.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingCuts
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece

/-!
# The strip as a strip with no puncture

The normal forms on the strip are read on the sections and right-hand sides of the strip without
punctures, so that they can be moved into the strip without the origin.

## Main definitions

* `FarFloer.Signs.stripTargetEquiv`: the right-hand sides.
* `FarFloer.Signs.spacedStripRealisation`: the Banach spaces of the decaying sections.
* `FarFloer.Signs.spacedStripMap`: the operator of a potential.

## Main results

* `FarFloer.Signs.realises_spacedStripMap`: it realises the normal form.
* `FarFloer.Signs.isModelMap_spacedStripMap`: it has the formula of the normal form.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripForms)
open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The identity carries the measure of the strip without punctures to that of the strip. -/
theorem measurePreserving_id_empty :
    MeasurePreserving id (puncturedMeasure (∅ : Finset ℝ)) stripVolume :=
  ⟨measurable_id, Measure.map_id.trans puncturedMeasure_empty⟩

/-- The identity carries the measure of the strip to that of the strip without punctures. -/
theorem measurePreserving_id_strip :
    MeasurePreserving id stripVolume (puncturedMeasure (∅ : Finset ℝ)) :=
  ⟨measurable_id, Measure.map_id.trans puncturedMeasure_empty.symm⟩

/-- The right-hand sides of the strip as those of the strip without punctures. -/
def stripTargetEquiv :
    Lp (Fin d → ℂ) p stripVolume ≃L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) :=
  ContinuousLinearEquiv.equivOfInverse
    (Lp.compMeasurePreservingₗᵢ ℝ id measurePreserving_id_empty).toContinuousLinearMap
    (Lp.compMeasurePreservingₗᵢ ℝ id measurePreserving_id_strip).toContinuousLinearMap
    (fun f => Lp.ext ((Lp.coeFn_compMeasurePreserving _ measurePreserving_id_strip).trans
      (ae_empty_iff.1 (Lp.coeFn_compMeasurePreserving f measurePreserving_id_empty))))
    (fun f => Lp.ext ((Lp.coeFn_compMeasurePreserving _ measurePreserving_id_empty).trans
      (ae_empty_iff.2 (Lp.coeFn_compMeasurePreserving f measurePreserving_id_strip))))

/-- The values of a right-hand side read without punctures. -/
theorem coeFn_stripTargetEquiv (f : Lp (Fin d → ℂ) p stripVolume) :
    stripTargetEquiv f =ᵐ[puncturedMeasure (∅ : Finset ℝ)] ⇑f :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_id_empty

/-- The Banach spaces of the decaying sections of the strip, read without punctures. -/
def spacedStripRealisation (hp : 2 < p) (hp' : p ≠ ⊤) :
    Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d)
      (PuncturedSections d isSpaced_empty p)
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) where
  emb := (stripEquiv (d := d) (p := p)).symm.toLinearEquiv.toLinearMap.comp
    (stripRealisation hp hp').emb
  tgt := (stripTargetEquiv (d := d) (p := p)).toLinearEquiv.toLinearMap.comp
    (stripRealisation hp hp').tgt
  emb_injective := (stripEquiv (d := d) (p := p)).symm.injective.comp
    (stripRealisation hp hp').emb_injective
  tgt_injective := (stripTargetEquiv (d := d) (p := p)).injective.comp
    (stripRealisation hp hp').tgt_injective
  denseRange_tgt := (stripTargetEquiv (d := d) (p := p)).surjective.denseRange.comp
    (stripRealisation hp hp').denseRange_tgt (stripTargetEquiv (d := d) (p := p)).continuous
  exists_form q hq := by
    obtain ⟨ℓ, hℓ⟩ := (stripRealisation hp hp').exists_form q hq
    exact ⟨ℓ.comp (stripEquiv (d := d) (p := p)).toContinuousLinearMap, fun u => by simp [hℓ]⟩
  forms_separate := (stripRealisation hp hp').forms_separate

/-- A decaying section read without punctures has its own values. -/
theorem rep_spacedStrip_emb (hp : 2 < p) (hp' : p ≠ ⊤) (u : sectionSubmodule d) {x : ℝ × ℝ}
    (hx : x ∈ strip) :
    rep ((spacedStripRealisation hp hp').emb u) x = (u : ℝ × ℝ → Fin d → ℂ) x := by
  rw [rep_eq_rep_stripEquiv _ hx]
  show CR.rep (stripEquiv ((stripEquiv (d := d) (p := p)).symm
    ((stripRealisation hp hp').emb u))) x = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrFun (rep_sectionEmb hp' u) x

/-- The operator of a potential on the strip without punctures. -/
def spacedStripMap (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    PuncturedSections d isSpaced_empty p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) :=
  (stripTargetEquiv (d := d) (p := p)).toContinuousLinearMap.comp
    ((fieldMap (p := p) (fun _ => Gauge.mulI d) B).comp
      (stripEquiv (d := d) (p := p)).toContinuousLinearMap)

/-- Realised operators stay realised when they are read without punctures. -/
theorem realises_spacedStripMap (hp : 2 < p) (hp' : p ≠ ⊤)
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : (stripRealisation (d := d) hp hp').Realises D (fieldMap (p := p)
      (fun _ => Gauge.mulI d) B)) :
    (spacedStripRealisation hp hp').Realises D (spacedStripMap (p := p) B) where
  isLinearMap := h.isLinearMap
  mapsTo := h.mapsTo
  comm u := by
    show stripTargetEquiv (fieldMap (p := p) (fun _ => Gauge.mulI d) B
      (stripEquiv ((stripEquiv (d := d) (p := p)).symm ((stripRealisation hp hp').emb u)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, h.comm]
    rfl
  regular w f hw := by
    obtain ⟨u, hu⟩ := h.regular (stripEquiv w) f
      ((stripTargetEquiv (d := d) (p := p)).injective hw)
    exact ⟨u, (congrArg (stripEquiv (d := d) (p := p)).symm hu).trans
      (ContinuousLinearEquiv.symm_apply_apply _ w)⟩

/-- The operator of a bounded continuous potential has the formula of the normal form. -/
theorem isModelMap_spacedStripMap {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ContinuousOn B strip) {C : ℝ} (hC : ∀ x ∈ strip, ‖B x‖ ≤ C) :
    IsModelMap B (spacedStripMap (p := p) B) := fun η => by
  have h := TR.linOperator_ae_eq (J := fun _ => Gauge.mulI d) (A := B) continuousOn_const hB
    ⟨max ‖Gauge.mulI d‖ C, fun x hx => ⟨le_max_left _ _, (hC x hx).trans (le_max_right _ _)⟩⟩
    (stripEquiv η)
  filter_upwards [coeFn_stripTargetEquiv (fieldMap (p := p) (fun _ => Gauge.mulI d) B
    (stripEquiv η)),
    ae_empty_iff.2 h, ae_empty_iff.2 (coeFn_mainPart_empty η)] with x e₁ e₂ e₃
  rw [scale_empty, one_smul, ← e₃]
  exact e₁.trans e₂

end FarFloer.Signs
