import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Representatives of spliced sections

The continuous representative of a spliced section is the spliced map of the representatives of
the two zeros, the one of the section of a disc in a chart family is its reading in the chart,
and bounds of a jet almost everywhere bound the representative everywhere.

## Main results

* `FloerAnalysis.GLUB.rep_splicedSection`: the representative of the spliced section.
* `FloerAnalysis.GLUB.norm_rep_le_of_ae`: bounds.
* `FloerAnalysis.GLUB.rep_eqOn_chart`: the representative of the section of a disc.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Metric MeasureTheory Filter

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the part of the strip in an open set, a bound of the values almost everywhere bounds the
representative. -/
theorem norm_rep_le_of_ae (ξ : TR.StripSections d p) {O : Set (ℝ × ℝ)} (hO : IsOpen O) {ε : ℝ}
    (h : ∀ᵐ q ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      q ∈ O → ‖(CR.jet ξ q).1‖ ≤ ε) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ O → ‖CR.rep ξ q‖ ≤ ε := by
  intro q hq hqO
  set A := O ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  have hA : A ⊆ closure (interior A) := by
    rw [interior_inter, hO.interior_eq]
    refine Subset.trans ?_ hO.inter_closure
    exact inter_subset_inter_right _ CR.closure_interior_strip.ge
  have he : (fun a => max ‖CR.rep ξ a‖ ε) =ᵐ[volume.restrict A] fun _ => ε := by
    refine (ae_restrict_iff' (hO.measurableSet.inter CR.measurableSet_strip)).2 ?_
    have h' := (ae_restrict_iff' CR.measurableSet_strip).1 (h.and (CR.rep_ae_eq ξ))
    filter_upwards [h'] with a ha haA
    obtain ⟨h₁, h₂⟩ := ha haA.2
    exact max_eq_right (h₂ ▸ h₁ haA.1)
  have hc : ContinuousOn (fun a => max ‖CR.rep ξ a‖ ε) A :=
    (continuous_id.max continuous_const).comp_continuousOn
      ((CR.continuousOn_rep ξ).mono inter_subset_right).norm
  exact (le_max_left _ _).trans
    (Measure.eqOn_of_ae_eq he hc continuousOn_const hA ⟨hqO, hq⟩).le

/-- The representative of a spliced section is the spliced map of the representatives. -/
theorem rep_splicedSection {K : ℝ}
    {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K}
    (P₁ P₂ : GLUA.Piece hW) (T : ℝ) :
    EqOn (CR.rep (GLUA.splicedSection P₁ P₂ T))
      (GLUA.preSection T (CR.rep P₁.sol) (CR.rep P₂.sol))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have hmaps : ∀ c : ℝ, MapsTo (fun q : ℝ × ℝ => q + (0, c)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun c q hq => ⟨by simpa using hq.1, mem_univ _⟩
  refine CR.rep_eqOn _ ?_ ?_
  · exact ((GLUA.isCutoff_leftCutoff.contDiff.continuous.comp continuous_snd).continuousOn.smul
        ((CR.continuousOn_rep P₁.sol).comp (continuous_add_const _).continuousOn (hmaps T))).add
      ((GLUA.isCutoff_rightCutoff.contDiff.continuous.comp continuous_snd).continuousOn.smul
        ((CR.continuousOn_rep P₂.sol).comp (continuous_add_const _).continuousOn (hmaps (-T))))
  filter_upwards [GLUA.coeFn_splicedSection P₁ P₂ T,
    (GLUA.isTimeInvariant_strip T).quasiMeasurePreserving.ae (CR.rep_ae_eq P₁.sol),
    (GLUA.isTimeInvariant_strip (-T)).quasiMeasurePreserving.ae (CR.rep_ae_eq P₂.sol)]
    with q hq h₁ h₂
  have hshift : ∀ c : ℝ, GLUA.timeShift c q = q + (0, c) := fun c => by
    simp [GLUA.timeShift, Prod.ext_iff]
  show (CR.jet (GLUA.splicedSection P₁ P₂ T) q).1 = _
  rw [hq, GLUA.cutField_apply, GLUA.cutField_apply, Prod.fst_add]
  simp only [GLUA.preSection]
  rw [← hshift, ← hshift, ← h₁, ← h₂]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The representative of a section with the values of a disc read in a chart family is that
reading, and the chart gives back the disc. -/
theorem rep_eqOn_chart (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hnear : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, stripForm u q) ∈ W)
    (ξ : TR.StripSections d p)
    (hξ : (fun q => (CR.jet ξ q).1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      CR.rep ξ q = Ψ (q, stripForm u q) ∧ stripForm u q = Φ (q, CR.rep ξ q) := fun q hq => by
  have h := CR.rep_eqOn ξ (hD.contMDiffOn_inverse.continuousOn.comp
    (continuousOn_id.prodMk (StripDisc.continuousOn_stripForm u)) hnear) hξ hq
  exact ⟨h, by rw [h]; exact ((hD.right_inv _ (hnear q hq)).2).symm⟩

end FloerAnalysis.GLUB
