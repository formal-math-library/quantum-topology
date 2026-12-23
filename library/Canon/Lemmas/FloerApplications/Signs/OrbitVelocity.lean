/-
The velocity of translation as a kernel vector, and the stability of the sign of a speed.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The velocity of translation

At a small section the linearised equation kills the velocity of the translates, and the
evaluation of a reading on it is the speed of the reading.  Along the translates the value of a
reading changes by that speed.  Where two readings frame the linearisation the velocity is the
combination, by the two speeds, of the vectors dual to their evaluations, which depend
continuously on the section; over a short time the changes of the two values, continuous in the
disk, then fix the two speeds up to a small error, so a speed keeps its sign near the disk.

## Main results

* `FarFloer.Signs.IsOrbitSetting.exists_velocity`: the velocity.
* `FarFloer.Signs.IsOrbitSetting.hasDerivAt_value_translate`: the change of a value.
* `FarFloer.Signs.exists_mul_pos_of_pair`: numbers fixed by two nearly orthonormal equations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm)

/-- Pairs of numbers seen through two nearly orthonormal systems: if the systems and the right
hand sides are near enough, the first numbers have the same sign. -/
theorem exists_mul_pos_of_pair {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (e₀ : ℝ) :
    ∃ ε > 0, ∃ δ > 0, ∀ {c e A A' B B' A₀ A₀' B₀ B₀' h : ℝ}, 0 < h →
      |A - 1| ≤ ε ∧ |A' - 0| ≤ ε → |B - 0| ≤ ε ∧ |B' - 1| ≤ ε →
      |A₀ - 1| ≤ ε ∧ |A₀' - 0| ≤ ε → |B₀ - 0| ≤ ε ∧ |B₀' - 1| ≤ ε →
      |h * (c * A + e * A') - h * (c₀ * A₀ + e₀ * A₀')| ≤ h * δ →
      |h * (c * B + e * B') - h * (c₀ * B₀ + e₀ * B₀')| ≤ h * δ → 0 < c * c₀ := by
  obtain ⟨ε, hε0, hε4, hεc⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε ≤ |c₀| / (4 * (4 * (|c₀| + |e₀|) + 4)) :=
    ⟨_, lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ0, hδ1, hδc⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ |c₀| / 4 :=
    ⟨_, lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  refine ⟨ε, hε0, δ, hδ0, fun {c e A A' B B' A₀ A₀' B₀ B₀' h} hh hA hB hA₀ hB₀ h₁ h₂ => ?_⟩
  obtain ⟨hA, hA'⟩ := hA
  obtain ⟨hB, hB'⟩ := hB
  obtain ⟨hA₀, hA₀'⟩ := hA₀
  obtain ⟨hB₀, hB₀'⟩ := hB₀
  simp only [sub_zero] at hA' hB hA₀' hB₀
  have key : ∀ {P P' P₀ P₀'}, |h * P - h * P₀| ≤ h * δ → ∀ {v v₀}, |P - v| ≤ P' → |P₀ - v₀| ≤ P₀' →
      |v - v₀| ≤ P' + P₀' + δ := fun {P P' P₀ P₀'} hp {v v₀} hv hv₀ => by
    rw [← mul_sub, abs_mul, abs_of_pos hh] at hp
    have := le_of_mul_le_mul_left hp hh
    obtain ⟨a1, a2⟩ := abs_le.1 hv
    obtain ⟨b1, b2⟩ := abs_le.1 hv₀
    obtain ⟨c1, c2⟩ := abs_le.1 this
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have bound : ∀ {a b X Y : ℝ}, |X| ≤ ε → |Y| ≤ ε → |a * X + b * Y| ≤ ε * (|a| + |b|) :=
    fun {a b X Y} hX hY => (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, mul_add]
      nlinarith [abs_nonneg a, abs_nonneg b])
  set N := |c| + |e|
  set N₀ := |c₀| + |e₀|
  have hc : |c - c₀| ≤ ε * N + ε * N₀ + δ := key h₁
    (show |c * A + e * A' - c| ≤ ε * N by
      rw [show c * A + e * A' - c = c * (A - 1) + e * A' by ring]; exact bound hA hA')
    (show |c₀ * A₀ + e₀ * A₀' - c₀| ≤ ε * N₀ by
      rw [show c₀ * A₀ + e₀ * A₀' - c₀ = c₀ * (A₀ - 1) + e₀ * A₀' by ring]; exact bound hA₀ hA₀')
  have he : |e - e₀| ≤ ε * N + ε * N₀ + δ := key h₂
    (show |c * B + e * B' - e| ≤ ε * N by
      rw [show c * B + e * B' - e = c * B + e * (B' - 1) by ring]; exact bound hB hB')
    (show |c₀ * B₀ + e₀ * B₀' - e₀| ≤ ε * N₀ by
      rw [show c₀ * B₀ + e₀ * B₀' - e₀ = c₀ * B₀ + e₀ * (B₀' - 1) by ring]; exact bound hB₀ hB₀')
  have hN₀ : 0 ≤ N₀ := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hsum : N ≤ N₀ + |c - c₀| + |e - e₀| := by
    have := abs_sub_abs_le_abs_sub c c₀
    have := abs_sub_abs_le_abs_sub e e₀
    simp only [N, N₀]
    linarith
  have hεN : ε * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hε4 hN0
  have hεN₀ : ε * N₀ ≤ 1 / 4 * N₀ := mul_le_mul_of_nonneg_right hε4 hN₀
  have hN : N ≤ 3 * N₀ + 4 * δ := by linarith
  have hε₁ : ε * (4 * N₀ + 4 * δ) ≤ |c₀| / 4 := by
    refine (mul_le_mul hεc (show 4 * N₀ + 4 * δ ≤ 4 * N₀ + 4 by linarith) (by positivity)
      (by positivity)).trans (le_of_eq ?_)
    field_simp [N₀]
  have hlt : |c - c₀| ≤ |c₀| / 2 := by linarith [mul_le_mul_of_nonneg_left hN hε0.le]
  obtain ⟨h3, h4⟩ := abs_le.1 hlt
  rcases lt_or_gt_of_ne hc₀ with hneg | hpos
  · rw [abs_of_neg hneg] at h3 h4
    exact mul_pos_of_neg_of_neg (by linarith) hneg
  · rw [abs_of_pos hpos] at h3 h4
    exact mul_pos (by linarith) hpos

namespace IsOrbitSetting

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ} {ξ : FloerAnalysis.TR.StripSections d p}

/-- **The velocity.**  The linearised equation at a small section kills a vector whose evaluation
by every reading at an interior point is the speed of the reading. -/
theorem exists_velocity (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) :
    ∃ k : FloerAnalysis.TR.StripSections d p,
      fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) ξ k = 0 ∧
      (∀ e : PointReading d X, e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
        stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source →
        e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep k e.point) = e.speed u.1) ∧
      ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        FloerAnalysis.CR.rep k q = FloerAnalysis.GLUB.chartVelocity Ψ (stripForm u.1) q := by
  obtain ⟨-, hw, -, hhol⟩ := id u.2
  set f := stripForm u.1 with hf
  have hstrip : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hin : ∀ q ∈ strip, (q, f q) ∈ W ∧ Ψ (q, f q) = FloerAnalysis.CR.rep ξ q :=
    fun q hq => hξ.eq_inverse hc hq
  obtain ⟨ξ', k, hξ', -, -, hk, hkv⟩ :=
    FloerAnalysis.GLUB.exists_zero_of_disc (P := EuclideanSpace ℝ (Fin 0)) (c := 0) hS.two_lt
      hS.ne_top hc hS.isPath (hS.isStripCoeff hc) hw hhol (hS.discs _ u.2).1 (hS.discs _ u.2).2 hr
      fun q hq => ⟨(hin q hq).1, (hin q hq).2.symm ▸ hsmall q⟩
  obtain rfl : ξ = ξ' := FloerAnalysis.GLUB.eq_of_rep_eqOn hS.two_lt hS.ne_top fun q hq =>
    (hξ.eq_inverse hc hq).2.symm.trans (hξ'.eq_inverse hc hq).2
  suffices h : (∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      FloerAnalysis.CR.rep k q = FloerAnalysis.GLUB.chartVelocity Ψ f q) ∧
      ∀ e : PointReading d X, e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
        f e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source →
        FloerAnalysis.CR.rep k e.point = FloerAnalysis.GLUB.chartVelocity Ψ f e.point →
        e.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
          (FloerAnalysis.CR.rep k e.point) = e.speed u.1 from
    ⟨k, hk, fun e he hz => h.2 e he hz (h.1 _ he), h.1⟩
  have hfs := FloerAnalysis.StripDisc.contMDiffOn_stripForm hhol.1
  have hfW : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, f q) ∈ W :=
    fun q hq => (hin q ⟨Ioo_subset_Icc_self hq, mem_univ _⟩).1
  refine ⟨Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hstrip hkv)
    (isOpen_Ioo.prod isOpen_univ) ((FloerAnalysis.CR.continuousOn_rep k).mono hstrip)
    (FloerAnalysis.GLUB.continuousOn_chartVelocity hc.isOpen_target hc.contMDiffOn_inverse hfs
      hfW), fun e he hz hvel => ?_⟩
  set q := e.point with hq_def
  have hq := hin q (hstrip he)
  have hV : (q, FloerAnalysis.CR.rep ξ q) ∈ V := hc.subset_source ⟨hstrip he, hξ.mem_ball _⟩
  have hsrc : Φ (q, FloerAnalysis.CR.rep ξ q) ∈ (chartAt (Fin d → ℂ) e.centre).source := by
    rw [← hξ.2 q (hstrip he)]
    rwa [extChartAt_source] at hz
  obtain ⟨hU, hgs⟩ := FloerAnalysis.Transverse.contDiffOn_chart_comp hc e.centre
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre ∘ Φ with hg
  have hgd := ((hgs.contDiffAt (hU.mem_nhds ⟨hV, hsrc⟩)).differentiableAt (by simp)).hasFDerivAt
  have hfq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ f q :=
    hfs.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds he)
  have hline : HasDerivAt (fun τ : ℝ => (q.1, τ)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
  have hl : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun τ => f (q.1, τ)) q.2 :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun τ : ℝ => (q.1, τ)) q.2 hfq
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
  have hG : DifferentiableAt ℝ (fun τ => Ψ (q, f (q.1, τ))) q.2 :=
    (contMDiffAt_iff_contDiffAt.1 ((hc.contMDiffOn_inverse.contMDiffAt (x := (q, f (q.1, q.2)))
      (hc.isOpen_target.mem_nhds hq.1)).comp q.2 (contMDiffAt_const.prodMk hl))).differentiableAt
        (by simp)
  have hd₁ : HasDerivAt (fun τ => g (q, Ψ (q, f (q.1, τ))))
      (fderiv ℝ g (q, FloerAnalysis.CR.rep ξ q)
        ((0 : ℝ × ℝ), FloerAnalysis.GLUB.chartVelocity Ψ f q)) q.2 :=
    (hq.2 ▸ hgd : HasFDerivAt g (fderiv ℝ g (q, FloerAnalysis.CR.rep ξ q))
      (q, Ψ (q, f (q.1, q.2)))).comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q).prodMk hG.hasDerivAt)
  have hd₂ : HasDerivAt (fun τ => extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (f (q.1, τ)))
      (fderiv ℝ (fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (f z)) q (0, 1)) q.2 :=
    HasFDerivAt.comp_hasDerivAt (l := fun z => extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (f z)) q.2
      ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (n := ∞)
        (by rwa [extChartAt_source] at hz)).comp q hfq)).differentiableAt (by simp)).hasFDerivAt
      hline
  have hev : (fun τ => g (q, Ψ (q, f (q.1, τ)))) =ᶠ[𝓝 q.2]
      fun τ => extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (f (q.1, τ)) := by
    filter_upwards [(continuousAt_const.prodMk hl.continuousAt).preimage_mem_nhds
      (hc.isOpen_target.mem_nhds (show (q, f (q.1, q.2)) ∈ W from hq.1))] with τ hτ
    simp only [g, Function.comp_apply, (hc.right_inv _ hτ).2]
  have heq := (hd₁.congr_of_eventuallyEq hev.symm).unique hd₂
  rw [PointReading.speed, ← hq_def, ← hf, ← heq, hvel]
  simp [PointReading.inFrame, FloerAnalysis.Transverse.frameInChart_chartRep hc hV hsrc, g,
    ← hq_def]

/-- Along the translates the value of a reading changes by the speed of the reading moved. -/
theorem hasDerivAt_value_translate (e : PointReading d X)
    (he : e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {τ : ℝ}
    (hz : stripForm u.1 (e.shift τ).point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source) :
    HasDerivAt (fun σ => e.value (translate σ u.1)) ((e.shift τ).speed u.1) τ := by
  have hep : e.point ∈ strip := ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩
  have hfq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u.1) (e.shift τ).point :=
    (FloerAnalysis.StripDisc.contMDiffOn_stripForm u.2.2.2.2.1).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨he.1, mem_univ _⟩)
  have hline : HasDerivAt (fun σ : ℝ => (e.point.1, e.point.2 + σ)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ e.point.1).prodMk ((hasDerivAt_id' τ).const_add _)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Eventually.of_forall fun σ => e.value_translate σ hep)
  exact e.form.hasFDerivAt.comp_hasDerivAt τ (HasFDerivAt.comp_hasDerivAt
    (l := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (stripForm u.1 q))
    (f := fun σ : ℝ => (e.point.1, e.point.2 + σ)) τ
    ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (n := ∞)
      (by rwa [extChartAt_source] at hz)).comp _ hfq)).differentiableAt (by simp)).hasFDerivAt
    hline)

end IsOrbitSetting

end FarFloer.Signs
