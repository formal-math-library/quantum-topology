/-
Zeros of the equation of a strip against solutions that are smooth inside.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.LocalGain
import Canon.Lemmas.FloerAnalysis.GLUB.GluedClass
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Zeros of the equation of a strip and classical solutions

For coefficients of the equation of the strip, a zero of class `W^{1,p}`, `2 < p < ∞`, is smooth
on the open strip and solves the equation there; conversely a section that is smooth on the open
strip and solves it there is a zero.  A section with values in a smaller ball is a ball section:
it is real on the edges and tends to zero at both ends.

## Main results

* `FloerAnalysis.TR.contDiffOn_rep_of_stripMap_eq_zero`: a zero is a classical solution.
* `FloerAnalysis.TR.stripMap_eq_zero_of_equation`: a classical solution is a zero.
* `FloerAnalysis.TR.isBallSection_rep`: a section in a smaller ball is a ball section.
-/

open scoped ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {P : Type} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section with values in a ball of radius less than `ρ` is a ball section. -/
theorem isBallSection_rep (hp : 2 < p) (hp' : p ≠ ⊤) {ρ : ℝ} {ξ : StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) : GLUB.IsBallSection ρ (CR.rep ξ) := by
  obtain ⟨r, hr, hle⟩ := hξ
  have hlim : ∀ {l : Filter (ℝ × ℝ)}, strip ∈ l → Tendsto (fun q : ℝ × ℝ => |q.2|) l atTop →
      Tendsto (CR.rep ξ) l (𝓝 0) := fun {l} hl habs =>
    Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨T, hT⟩ := exists_norm_rep_le_of_large hp hp' ξ (half_pos hε)
      filter_upwards [hl, habs.eventually (eventually_ge_atTop T)] with q hq hqT
      rw [dist_zero_right]
      linarith [hT q hq hqT]
  exact ⟨CR.continuousOn_rep ξ, fun q _ => mem_ball_zero_iff.2 ((hle q).trans_lt hr),
    CR.rep_mem_left ξ, CR.rep_mem_right ξ,
    hlim (mem_inf_of_right (mem_principal_self _))
      (tendsto_abs_atBot_atTop.comp (tendsto_comap.mono_left inf_le_left)),
    hlim (mem_inf_of_right (mem_principal_self _))
      (tendsto_abs_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left))⟩

/-- **A classical solution is a zero.** -/
theorem stripMap_eq_zero_of_equation {a : LeadCoeff d P} {b : ZeroCoeff d P} {c : P}
    {ξ : StripSections d p} (hξ : ContDiffOn ℝ 1 (CR.rep ξ) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ x : ℝ × ℝ, x.1 ∈ Ioo (0 : ℝ) 1 → fderiv ℝ (CR.rep ξ) x (1, 0) +
      a x (c, CR.rep ξ x) (fderiv ℝ (CR.rep ξ) x (0, 1)) + b x (c, CR.rep ξ x) = 0) :
    stripMap a b (c, ξ) = 0 := by
  unfold stripMap
  split_ifs with h
  · refine Lp.ext ((h.coeFn_toLp).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
    have hio : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x ∈ interior strip := by
      rw [← restrict_interior_strip]
      exact ae_restrict_mem isOpen_interior.measurableSet
    filter_upwards [jet_ae_eq_of_interior ξ (f := CR.rep ξ) (CR.interior_strip ▸ hξ)
      fun _ _ => rfl, hio] with x hx hxi
    simp only [jetExpr, hx, Pi.zero_apply]
    exact heq x (CR.interior_strip.subset hxi).1
  · rfl

/-- **A zero is a classical solution.**  A zero of class `W^{1,p}` of the equation of the strip,
with values in a smaller ball, is smooth on the open strip and solves the equation there. -/
theorem contDiffOn_rep_of_stripMap_eq_zero [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ R : ℝ}
    {a : LeadCoeff d P} {b : ZeroCoeff d P} (hab : IsStripCoeff U ρ R a b) {c : P}
    {ξ : StripSections d p} (hz : (c, ξ) ∈ stripDomain U ρ) (h0 : stripMap a b (c, ξ) = 0) :
    ContDiffOn ℝ ∞ (CR.rep ξ) (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      ∀ x : ℝ × ℝ, x.1 ∈ Ioo (0 : ℝ) 1 → fderiv ℝ (CR.rep ξ) x (1, 0) +
        a x (c, CR.rep ξ x) (fderiv ℝ (CR.rep ξ) x (0, 1)) + b x (c, CR.rep ξ x) = 0 := by
  have hU : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hUs : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨hc, r, hr, hle⟩ := hz
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) := (Ioo (0 : ℝ) 1 ×ˢ univ) ×ˢ ball 0 ρ
  have hσ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2)) O :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2)) O
      (strip ×ˢ U ×ˢ ball 0 ρ) := fun q hq => ⟨hUs hq.1, hc, hq.2⟩
  have hj := Lp.memLp (CR.jet ξ)
  have hloc : ∀ (L : Jet d →L[ℝ] (Fin d → ℂ)) (K : Set (ℝ × ℝ)),
      K ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
        MemLp (fun x => L (CR.jet ξ x)) p (volume.restrict K) := fun L K hK =>
    L.comp_memLp' (hj.mono_measure (Measure.restrict_mono (hK.trans hUs) le_rfl))
  have hae : ∀ᵐ x ∂volume.restrict strip, (CR.jet ξ x).2.1 +
      a x (c, CR.rep ξ x) (CR.jet ξ x).2.2 = -b x (c, CR.rep ξ x) := by
    have h := stripMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, r, hr, hle⟩
    rw [h0] at h
    filter_upwards [(Lp.coeFn_zero _ _ _).symm.trans h, CR.rep_ae_eq ξ] with x hx hx'
    simp only [Pi.zero_apply, jetExpr, hx'] at hx
    exact eq_neg_of_add_eq_zero_left hx.symm
  obtain ⟨hsm, heq⟩ := GLUA.contDiffOn_of_gain (GLUA.localGain hp hp') hU
    (hU.prod isOpen_ball) (A := fun q => a q.1 (c, q.2)) (B := fun q => -b q.1 (c, q.2))
    (hab.contDiffOn_lead.comp hσ hmaps) ((hab.contDiffOn_zero.comp hσ hmaps).neg)
    (fun q hq => hab.sq_lead q.1 (hUs hq.1) (c, q.2) ⟨hc, hq.2⟩)
    ((CR.continuousOn_rep ξ).mono hUs)
    (fun x hx => ⟨hx, mem_ball_zero_iff.2 ((hle x).trans_lt hr)⟩)
    (fun K hK _ => hloc ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) K hK)
    (fun K hK _ => hloc ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) K hK)
    ((ξ.2.1.1.congr (CR.rep_ae_eq ξ) EventuallyEq.rfl).mono hUs)
    ((ξ.2.1.2.congr (CR.rep_ae_eq ξ) EventuallyEq.rfl).mono hUs)
    (ae_mono (Measure.restrict_mono hUs le_rfl) hae)
  exact ⟨hsm, fun x hx => by rw [heq x ⟨hx, trivial⟩, neg_add_cancel]⟩

end FloerAnalysis.TR
