/-
Positive pairs of readings stay positive at the nearby disks.
-/
import Canon.Lemmas.FloerApplications.Signs.KernelDeterminant
import Canon.Lemmas.FloerApplications.Signs.OrbitSpeed
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate

/-!
# Positivity is open

A fixed border that frames along a segment of sections has one sign there in a coherent system,
and on the dual vectors of the kernel it differs from the border of two readings at an end by a
positive determinant.  With the stability of the speed this makes positive pairs of readings open
in the disks.

## Main results

* `FarFloer.Signs.IsPositiveReading.at_rep`: positivity at the representative of a section.
* `FarFloer.Signs.IsOrbitSetting.sign_segment`: a fixed border along a segment.
* `FarFloer.Signs.IsOrbitSetting.eventually_sign_eq`: the sign of the border is constant.
* `FarFloer.Signs.IsOrbitSetting.eventually_isPositiveReading`: positivity is open.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {φ : WhitneyClass Tα Tβ (x : X) y}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}
  {ξ : FloerAnalysis.TR.StripSections d p}

/-- A pair positive along a disk frames, with positive product, the representative of each of its
sections. -/
theorem IsPositiveReading.at_rep {a b : PointReading d X}
    (h : IsPositiveReading o J φ u.1 a b) (hJ : J ∈ 𝒥) (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) :
    (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a b).IsFraming
        ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
        (stripSections d) (stripTargets d) (stripForms d) ∧
      0 < (o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
        (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a b) : ℝ) *
          a.speed u.1 := by
  have h0 : ∀ e : PointReading d X, e.shift 0 = e := fun e => by simp [PointReading.shift]
  have hu : translate 0 u.1 = u.1 := by
    simp [FloerAnalysis.translate_eq_comp_diskShift, FloerAnalysis.diskShift_zero]
  rw [← hu] at h
  simpa [h0] using h.of_translate hJ hS.isPath (hS.isOver_chartRep hc u.2 hξ)
    (fun q hq => (hξ.2 q hq).symm) (hS.isLinearization_chartRep hc u.2 hξ)

namespace IsOrbitSetting

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **A fixed border along a segment.**  A border that frames at every section of the segment
between the sections of two disks has one sign at its ends. -/
theorem sign_segment [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hS : IsOrbitSetting p F J T φ)
    (hJ : J ∈ 𝒥) (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1)
    {v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}
    {η : FloerAnalysis.TR.StripSections d p} (hη : FloerAnalysis.TR.IsSectionOf Φ ρ η v.1)
    {c : StripBorder d}
    (hfr : ∀ s ∈ Icc (0 : ℝ) 1, c.IsFraming
      ((FloerAnalysis.Transverse.chartRep Φ J fun q =>
        (1 - s) • FloerAnalysis.CR.rep ξ q + s • FloerAnalysis.CR.rep η q).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)) c =
      o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) c := by
  obtain ⟨-, hw, hwφ, -⟩ := id u.2
  have hK := hS.straight
  have hf₀ := hS.isDecayingSection hc u.2 hξ
  have hf₁ := hS.isDecayingSection hc v.2 hη
  set rs := fun s : ℝ => FloerAnalysis.Continuation.memberRep Φ (fun _ => J) fun q =>
    (1 - s) • FloerAnalysis.CR.rep ξ q + s • FloerAnalysis.CR.rep η q with hrs
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (rs s).IsOver φ := fun s hs => by
    rw [← hwφ]
    exact hK.isOver_of_ball hc x.2 y.2 (hf₀.segment hf₁ hs) hf₀.isBallSection hw hξ.2
  have hfam := hK.isContinuousFamily_segment hc hf₀ hf₁
  obtain ⟨hL, hLc⟩ := hK.toIsTamedJoining.realises_scaled_family (S := Icc (0 : ℝ) 1)
    (c := fun _ => 1) (g := fun s => s) hS.extendsLocally isCompact_Icc continuousOn_const
    (fun _ _ => right_mem_Icc.2 zero_le_one) continuousOn_id (fun _ hs => hs) hseg hfam
  have e : ∀ s, FloerAnalysis.Orientation.familyScaling (rs s) (fun _ => J) 1 =
      (rs s).operator J := fun s =>
    (hK.toIsTamedJoining.familyScaling_one (rs s)).trans
      (FloerAnalysis.Orientation.fieldOperator_familyLead_const _ J)
  have hσ := FloerAnalysis.Orientation.transportSign_of_framing
    (FloerAnalysis.Orientation.realisation d)
    (Dt := fun s => FloerAnalysis.Orientation.familyScaling (rs s) (fun _ => J) 1)
    (fun s hs => (hL s hs).1) (fun s hs => (hL s hs).2) hLc (f := c)
    fun s hs => by rw [e]; exact hfr s hs
  have hkey := o.sign_transport φ (fun _ => J) rs c c 1
    (fun s hs => ⟨hJ, hseg s hs⟩) continuousOn_const hfam (hfr 0 (left_mem_Icc.2 zero_le_one))
    (hfr 1 (right_mem_Icc.2 zero_le_one))
    (FloerAnalysis.Orientation.transportSign_congr (fun s _ w _ => by rw [e]) hσ)
  have hr1 : rs 1 = FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η) := by
    simp [rs]
    rfl
  have hr0 : rs 0 = FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ) := by
    simp [rs]
    rfl
  rwa [one_mul, hr1, hr0] at hkey

/-- The forms of a framing pair, held fixed, frame at the sections near the section. -/
theorem eventually_fixed_framing (hS : IsOrbitSetting p F J T φ)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {a b : PointReading d X}
    (ha : a.point ∈ strip) (hb : b.point ∈ strip)
    (hfr : (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a
        b).IsFraming ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) :
    ∀ᶠ η in 𝓝 ξ, FloerAnalysis.Continuation.IsDecayingSection ρ (FloerAnalysis.CR.rep η) →
      (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a b).IsFraming
        ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)).operator J)
        (stripSections d) (stripTargets d) (stripForms d) := by
  have := FloerAnalysis.completeSpace_stripBoundarySpace (V := Fin d → ℂ) (p := p) hS.two_lt
    hS.ne_top (fun _ => FloerAnalysis.CR.realSubspace d) (fun _ => FloerAnalysis.CR.realSubspace d)
  obtain ⟨_, _, -, -, hev⟩ := exists_dual_vectors
    (la := fun _ => FloerAnalysis.Orientation.evalForm hS.two_lt hS.ne_top ⟨a.point, ha⟩
      (a.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))))
    (lb := fun _ => FloerAnalysis.Orientation.evalForm hS.two_lt hS.ne_top ⟨b.point, hb⟩
      (b.inFrame (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))))
    (hS.continuousAt_fderiv_equation hc hξ) continuousAt_const continuousAt_const
    ((hS.isFraming_pairBorder_iff hc u.2 hξ ha hb).1 hfr)
  obtain ⟨-, hw, hwφ, -⟩ := id u.2
  have hf₀ := hS.isDecayingSection hc u.2 hξ
  filter_upwards [hev] with η hη hf
  have hover : (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)).IsOver φ := by
    rw [← hwφ]
    exact hS.straight.isOver_of_ball hc x.2 y.2 hf hf₀.isBallSection hw hξ.2
  obtain ⟨w, hw', hwu⟩ :=
    FloerAnalysis.GLUB.exists_whitneyDisk_of_isBallSection hc x.2 y.2 hf.isBallSection
  refine (Signs.isFraming_pairBorder_iff hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight.toIsTamedJoining hover ha hb).2 ?_
  have h' := hη.1
  rw [hS.straight.fderiv_eq hS.two_lt hS.ne_top hc hw' hf hwu] at h'
  exact h'

/-- **The sign of the border is constant** at the sections near a framed one. -/
theorem eventually_sign_eq (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) {a b : PointReading d X}
    (ha : a.point ∈ strip) (hb : b.point ∈ strip)
    (hza : stripForm u.1 a.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source)
    (hzb : stripForm u.1 b.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) b.centre).source)
    (hfr : (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a
        b).IsFraming ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)).operator J)
      (stripSections d) (stripTargets d) (stripForms d)) :
    ∀ᶠ η in 𝓝 ξ, ∀ v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      FloerAnalysis.TR.IsSectionOf Φ ρ η v.1 →
      (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)) a b).IsFraming
          ((FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)).operator J)
          (stripSections d) (stripTargets d) (stripForms d) ∧
        o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
            (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)) a b) =
          o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ))
            (pairBorder (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)) a b) := by
  set r₀ := FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep ξ)
  obtain ⟨wa, wb, hwa, hwb, -, hdual⟩ := hS.exists_dual_kernel hc hξ ha hb hza hzb hfr
  obtain ⟨-, ⟨-, haa, hba⟩, ⟨-, hab, hbb⟩, -⟩ := hdual.self_of_nhds
  set la₀ := FloerAnalysis.Orientation.evalForm (p := p) hS.two_lt hS.ne_top ⟨a.point, ha⟩
    (a.inFrame r₀)
  set lb₀ := FloerAnalysis.Orientation.evalForm (p := p) hS.two_lt hS.ne_top ⟨b.point, hb⟩
    (b.inFrame r₀)
  have hdet : ∀ᶠ η in 𝓝 ξ, 0 < la₀ (wa η) * lb₀ (wb η) - la₀ (wb η) * lb₀ (wa η) := by
    refine ((((la₀.continuous.continuousAt.comp hwa).mul
      (lb₀.continuous.continuousAt.comp hwb))).sub
      ((la₀.continuous.continuousAt.comp hwb).mul
        (lb₀.continuous.continuousAt.comp hwa))).eventually (eventually_gt_nhds ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    rw [show la₀ (wa ξ) = 1 from haa, show lb₀ (wb ξ) = 1 from hbb,
      show la₀ (wb ξ) = 0 from hab]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hS.eventually_fixed_framing hc hξ ha hb hfr).and (hdual.and hdet))
  filter_upwards [ball_mem_nhds ξ hε] with η hηε v hη
  have hf₀ := hS.isDecayingSection hc u.2 hξ
  have hf₁ := hS.isDecayingSection hc v.2 hη
  have hkey : o.sign φ J (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η))
      (pairBorder r₀ a b) = o.sign φ J r₀ (pairBorder r₀ a b) := by
    refine hS.sign_segment hJ hc hξ hη fun s hs => ?_
    have hrep : FloerAnalysis.CR.rep ((1 - s) • ξ + s • η) =
        fun q => (1 - s) • FloerAnalysis.CR.rep ξ q + s • FloerAnalysis.CR.rep η q := by
      funext q
      simp
    have hmem : (1 - s) • ξ + s • η ∈ ball ξ ε :=
      convex_ball ξ ε (mem_ball_self hε) hηε (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    have h := (hball _ hmem).1 (hrep ▸ hf₀.segment hf₁ hs)
    rwa [hrep] at h
  obtain ⟨hfix, ⟨hbij, ⟨hDa, hlaa, hlba⟩, ⟨hDb, hlab, hlbb⟩, -⟩, hd⟩ := hball η hηε
  have hnew := (hS.isFraming_pairBorder_iff hc v.2 hη ha hb).2 hbij
  refine ⟨hnew, ?_⟩
  -- the two borders on the dual vectors of the kernel
  have hker : ∀ w : FloerAnalysis.TR.StripSections d p,
      fderiv ℝ (FloerAnalysis.Continuation.equation (p := p) Φ fun _ => J) η w = 0 →
      FloerAnalysis.CR.rep w ∈ stripSections d ∧
        (FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η)).operator J
          (FloerAnalysis.CR.rep w) = 0 := fun w hw0 => by
    obtain ⟨h₁, h₂⟩ := kernel_mem_stripSections hS.two_lt hS.ne_top hS.extendsLocally hS.straight
      hc v.2.2.1 hf₁ hη.2 hw0
    rw [FloerAnalysis.Orientation.fieldOperator_familyLead_const] at h₂
    exact ⟨h₁, h₂⟩
  have hdets := sign_mul_sign_det o hJ (hS.isOver_chartRep hc v.2 hη) (hfix hf₁) hnew
    (k := ![FloerAnalysis.CR.rep (wa η), FloerAnalysis.CR.rep (wb η)])
    (fun j => by fin_cases j; exacts [(hker _ hDa).1, (hker _ hDb).1])
    (fun j => by fin_cases j; exacts [(hker _ hDa).2, (hker _ hDb).2])
  rw [← hkey]
  refine Eq.trans ?_ (hdets.trans ?_)
  · have h1 : (valueMatrix (fun ζ => ![a.inFrame (FloerAnalysis.Transverse.chartRep Φ J
        (FloerAnalysis.CR.rep η)) (ζ a.point), b.inFrame (FloerAnalysis.Transverse.chartRep Φ J
        (FloerAnalysis.CR.rep η)) (ζ b.point)])
        ![FloerAnalysis.CR.rep (wa η), FloerAnalysis.CR.rep (wb η)]).det = 1 := by
      simp [valueMatrix, Matrix.det_fin_two, hlaa, hlba, hlab, hlbb]
    erw [h1]
    simp
    rfl
  · have h1 : (valueMatrix (fun ζ => ![a.inFrame r₀ (ζ a.point), b.inFrame r₀ (ζ b.point)])
        ![FloerAnalysis.CR.rep (wa η), FloerAnalysis.CR.rep (wb η)]).det =
        la₀ (wa η) * lb₀ (wb η) - la₀ (wb η) * lb₀ (wa η) := by
      simp [valueMatrix, Matrix.det_fin_two, la₀, lb₀]
    erw [h1, sign_pos hd]
    simp
    rfl

/-- **Positivity is open.**  A pair positive along a disk with a small section is positive along
every nearby disk. -/
theorem eventually_isPositiveReading (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {a b : PointReading d X}
    (h : IsPositiveReading o J φ u.1 a b) :
    ∀ᶠ v in 𝓝 u, IsPositiveReading o J φ v.1 a b := by
  have hap : a.point ∈ strip := ⟨Ioo_subset_Icc_self h.point_fst.1, mem_univ _⟩
  have hbp : b.point ∈ strip := ⟨Ioo_subset_Icc_self h.point_snd.1, mem_univ _⟩
  obtain ⟨hfr, hpos⟩ := h.at_rep hJ hS hc hξ
  have hne : a.speed u.1 ≠ 0 := fun h0 => by simp [h0] at hpos
  obtain ⟨_, _, -, -, ⟨hsurj, hfin⟩, -⟩ :=
    hS.exists_dual_kernel hc hξ hap hbp h.mem_fst h.mem_snd hfr
  filter_upwards [hS.eventually_speed_mul_pos hc hξ hr hsmall h.point_fst h.point_snd h.mem_fst
      h.mem_snd hfr hne,
    (eventually_value_mem hap h.mem_fst).and (eventually_value_mem hbp h.mem_snd),
    hS.eventually_exists_section hc hξ hr hsmall hsurj
      (hS.eventually_sign_eq (o := o) hJ hc hξ hap hbp h.mem_fst h.mem_snd hfr)]
    with v hv hmem hsec
  obtain ⟨η, hη', hη, -⟩ := hsec
  obtain ⟨hfr', hsign⟩ := hη' v hη
  refine ⟨h.point_fst, h.point_snd, hmem.1, hmem.2,
    FloerAnalysis.Transverse.chartRep Φ J (FloerAnalysis.CR.rep η), hS.isOver_chartRep hc v.2 hη,
    fun q hq => (hη.2 q hq).symm, hS.isLinearization_chartRep hc v.2 hη, hfr', ?_⟩
  rw [hsign]
  refine pos_of_mul_pos_left (b := a.speed u.1 * a.speed u.1) ?_ (mul_self_nonneg _)
  have h2 := mul_pos hpos hv
  linarith

end IsOrbitSetting

end FarFloer.Signs
