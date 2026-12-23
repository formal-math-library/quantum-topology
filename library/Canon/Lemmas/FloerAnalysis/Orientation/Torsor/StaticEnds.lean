/-
Representatives whose maps are constant at late times.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Hybrid
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Making maps constant at late times

In a flat chart centred at a common point and with convex image, the late part of a representative
is scaled to the point.  This moves it in its class to one whose map is constant at late times.

## Main results

* `FloerAnalysis.Orientation.exists_rep_constant_ends`: a representative constant at both ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {P : StripRep d X → Prop}

/-- Scaling the late values to the centre of the chart keeps the end. -/
theorem keepsEnd_of_scaled {r : StripRep d X} (hr : r.IsOver φ) {z : X} {σ : ℤˣ}
    (he : r.HasEnd z σ) {χ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X) (hz : z ∈ χ.source) (hz0 : χ z = 0)
    (hconv : Convex ℝ χ.target) {v : ℝ → ℝ × ℝ → X} {T : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hsrc : ∀ p ∈ HeegaardFloer.strip, T < ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ χ.source)
    (hρ : ∀ p, ρ p ∈ Icc (0 : ℝ) 1)
    (hρ1 : ∀ p : ℝ × ℝ, T + 2 ≤ ((σ : ℤ) : ℝ) * p.2 → ρ p = 1)
    (hv : ∀ μ, ∀ p ∈ HeegaardFloer.strip, T < ((σ : ℤ) : ℝ) * p.2 →
      v μ p = χ.symm ((1 - μ * ρ p) • χ (r.map p))) : KeepsEnd r χ v z σ := by
  have h0t : (0 : Fin d → ℂ) ∈ χ.target := hz0 ▸ χ.map_source hz
  have hscale : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, ∀ w ∈ χ.target,
      (1 - μ * ρ p) • w ∈ χ.target := fun μ hμ p w hw =>
    hconv.smul_mem_of_zero_mem h0t hw
      ⟨sub_nonneg.2 (mul_le_one₀ hμ.2 (hρ p).1 (hρ p).2),
        sub_le_self _ (mul_nonneg hμ.1 (hρ p).1)⟩
  have hunif : ∀ U ∈ 𝓝 z, ∃ R : ℝ, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → v μ p ∈ U := by
    intro U hU
    have hU' : χ '' (χ.source ∩ U) ∈ 𝓝 (0 : Fin d → ℂ) :=
      hz0 ▸ χ.image_mem_nhds hz (inter_mem (χ.open_source.mem_nhds hz) hU)
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU'
    have hN : χ.source ∩ χ ⁻¹' Metric.ball 0 η ∈ 𝓝 z := inter_mem (χ.open_source.mem_nhds hz)
      ((χ.continuousAt hz).preimage_mem_nhds (hz0 ▸ Metric.ball_mem_nhds _ hη))
    obtain ⟨R, hR⟩ := exists_mem_of_hasEnd hr he hN
    refine ⟨max (T + 2) R, fun μ hμ p hp hpR => ?_⟩
    have hT : T + 2 ≤ ((σ : ℤ) : ℝ) * p.2 := (le_max_left _ _).trans hpR
    obtain ⟨hm, hball⟩ := hR p hp ((le_max_right _ _).trans hpR)
    rw [hv μ p hp (by linarith)]
    obtain ⟨w, ⟨hws, hwU⟩, hwe⟩ := hηU (show (1 - μ * ρ p) • χ (r.map p) ∈ Metric.ball 0 η by
      rw [mem_preimage, mem_ball_zero_iff] at hball
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (sub_nonneg.2 (mul_le_one₀ hμ.2 (hρ p).1 (hρ p).2))]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (sub_le_self _ (mul_nonneg hμ.1 (hρ p).1))).trans_lt hball)
    rwa [← hwe, χ.left_inv hws]
  suffices h : ∀ μ ∈ Icc (0 : ℝ) 1, ∃ R₁ : ℝ, (∀ p ∈ HeegaardFloer.strip,
      R₁ ≤ ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ χ.source ∧ v μ p ∈ χ.source ∧
        v μ p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (v μ p))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ from
    ⟨fun μ hμ => by
      obtain ⟨R₁, h₁, h₂⟩ := h μ hμ
      exact ⟨hasEnd_moved hχ hr he hz h₁ h₂, fun l hl => endLimit_moved hχ hr he hz h₁ h₂ hl⟩,
    hasUniformEnd_moved hχ hr he hz hunif, hunif⟩
  intro μ hμ
  obtain ⟨R₀, l, hR₀, -, hm, -, -⟩ := exists_rep_end hr he
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hc
  obtain ⟨R₁, hR₁⟩ := hunif c.source (extChartAt_source_mem_nhds z)
  set g : (Fin d → ℂ) → Fin d → ℂ := fun w => (1 - μ) • chartChange χ z w
  set V := changeDomain χ z ∩ g ⁻¹' (χ.target ∩ χ.symm ⁻¹' c.source)
  have hg : ContDiffOn ℝ ∞ g (changeDomain χ z) :=
    (contDiffOn_chartChange hχ z).const_smul (1 - μ)
  have hW : IsOpen (χ.target ∩ χ.symm ⁻¹' c.source) :=
    χ.isOpen_inter_preimage_symm (isOpen_extChartAt_source z)
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage (isOpen_changeDomain z) hW
  have hcz : g (c z) = 0 := by
    show (1 - μ) • χ (c.symm (c z)) = 0
    rw [c.left_inv (mem_extChartAt_source z), hz0, smul_zero]
  have hsymm0 : χ.symm 0 = z := hz0 ▸ χ.left_inv hz
  have hzV : c z ∈ V := ⟨mem_changeDomain hz (mem_extChartAt_source z), by
    rw [mem_preimage, hcz]
    refine ⟨h0t, ?_⟩
    show χ.symm 0 ∈ c.source
    rw [hsymm0]
    exact mem_extChartAt_source z⟩
  have hΦ : ContDiffOn ℝ ∞ (fun w => c (χ.symm (g w))) V :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := z)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left)
      fun w hw => by simpa [hc] using hw.2)).comp (hg.mono inter_subset_left) fun w hw => hw.2
  have hlim := hm.comp (Φ := fun a => c (χ.symm (g a.2)))
    (V := (Prod.snd : ℝ × (Fin d → ℂ) → _) ⁻¹' V) (hV.preimage continuous_snd)
    (hΦ.comp contDiff_snd.contDiffOn fun a ha => ha.2) fun _ _ => hzV
  refine ⟨max R₁ (T + 2), fun p hp hpR => ?_,
    (hlim.congr_limit fun s _ => by rw [hcz, hsymm0]).congr (T₀ := max R₀ (T + 2))
      fun p hp hpR => ?_⟩
  · have hT : T + 2 ≤ ((σ : ℤ) : ℝ) * p.2 := (le_max_right _ _).trans hpR
    have hm' := hsrc p hp (by linarith)
    refine ⟨hm', ?_, hR₁ μ hμ p hp ((le_max_left _ _).trans hpR)⟩
    rw [hv μ p hp (by linarith)]
    exact χ.map_target (hscale μ hμ p _ (χ.map_source hm'))
  · have hT : T + 2 ≤ ((σ : ℤ) : ℝ) * p.2 := (le_max_right _ _).trans hpR
    rw [hv μ p hp (by linarith), hρ1 p hT, mul_one]
    show c _ = c (χ.symm ((1 - μ) • χ (c.symm (c (r.map p)))))
    rw [c.left_inv (hR₀ p hp ((le_max_left _ _).trans hpR))]

/-- **One end.** A representative is moved in its class, with what moves keep, to one whose map is
constant beyond some time at one end and unchanged up to any given time. -/
theorem exists_rep_constant_end (hfl : HasFlatCharts (d := d) Tα Tβ) (hP : IsKeptByFlatMoves φ P)
    {r : StripRep d X} (hr : r.IsOver φ) (h : P r) {σ : ℤˣ} {z : X}
    (hσz : (σ = -1 ∧ z = (x : X)) ∨ (σ = 1 ∧ z = (y : X))) (R₀ : ℝ) :
    ∃ (r' : StripRep d X) (R : ℝ), r'.IsOver φ ∧ P r' ∧
      (∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → r'.map p = z) ∧
      ∀ p ∈ HeegaardFloer.strip, ((σ : ℤ) : ℝ) * p.2 ≤ R₀ → r'.map p = r.map p := by
  classical
  have hzT : z ∈ Tα ∩ Tβ := by rcases hσz with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact Subtype.mem _
  have he : r.HasEnd z σ := by
    rcases hσz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]
  obtain ⟨χ, hχ, hz, hα, hβ, hcentre⟩ := hfl z
  obtain ⟨hz0, hconv⟩ := hcentre hzT
  have h0t : (0 : Fin d → ℂ) ∈ χ.target := hz0 ▸ χ.map_source hz
  obtain ⟨T₁, hT₁⟩ := exists_mem_of_hasEnd hr he (χ.open_source.mem_nhds hz)
  set T := max R₀ T₁
  have hsrc : ∀ p ∈ HeegaardFloer.strip, T < ((σ : ℤ) : ℝ) * p.2 → r.map p ∈ χ.source :=
    fun p hp hpT => hT₁ p hp ((le_max_right _ _).trans hpT.le)
  let ρ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (((σ : ℤ) : ℝ) * p.2 - T - 1)
  have hρ : ∀ p, ρ p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).sub contDiff_const)
  let v : ℝ → ℝ × ℝ → X := fun μ p =>
    if p ∈ HeegaardFloer.strip ∧ T < ((σ : ℤ) : ℝ) * p.2 then
      χ.symm ((1 - μ * ρ p) • χ (r.map p)) else r.map p
  have hvF : ∀ μ, ∀ p ∈ HeegaardFloer.strip, T < ((σ : ℤ) : ℝ) * p.2 →
      v μ p = χ.symm ((1 - μ * ρ p) • χ (r.map p)) := fun μ p hp hpT => if_pos ⟨hp, hpT⟩
  have hvE : ∀ μ p, p ∈ HeegaardFloer.strip → ((σ : ℤ) : ℝ) * p.2 < T + 1 → v μ p = r.map p :=
    fun μ p hp hpT => by
      by_cases hlt : T < ((σ : ℤ) : ℝ) * p.2
      · rw [hvF μ p hp hlt, show ρ p = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
          mul_zero, sub_zero, one_smul, χ.left_inv (hsrc p hp hlt)]
      · exact if_neg fun h' => hlt h'.2
  have hscale : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, ∀ w ∈ χ.target,
      (1 - μ * ρ p) • w ∈ χ.target := fun μ hμ p w hw =>
    hconv.smul_mem_of_zero_mem h0t hw
      ⟨sub_nonneg.2 (mul_le_one₀ hμ.2 (hρ p).1 (hρ p).2),
        sub_le_self _ (mul_nonneg hμ.1 (hρ p).1)⟩
  have hedge : ∀ {S : Set X}, IsFlatIn S χ → z ∈ S → ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ HeegaardFloer.strip, r.map p ∈ S → v μ p ∈ S := by
    intro S hS hzS μ hμ p hp hpS
    by_cases hlt : T < ((σ : ℤ) : ℝ) * p.2
    · obtain hd | ⟨L, hL⟩ := hS
      · exact absurd hz (disjoint_left.1 hd hzS)
      · have hm := hsrc p hp hlt
        have ht := hscale μ hμ p _ (χ.map_source hm)
        rw [hvF μ p hp hlt]
        refine (hL _ (χ.map_target ht)).2 ?_
        rw [χ.right_inv ht]
        exact L.smul_mem _ ((hL _ hm).1 hpS)
    · rw [hvE μ p hp (by linarith [le_of_not_gt hlt])]
      exact hpS
  have hcase : ∀ p : ℝ × ℝ, T < ((σ : ℤ) : ℝ) * p.2 ∨ ((σ : ℤ) : ℝ) * p.2 < T + 1 := fun p =>
    (le_or_gt (T + 1) (((σ : ℤ) : ℝ) * p.2)).imp (fun h' => by linarith) id
  obtain ⟨r', hr', hmap, hpro⟩ := hP hr h (IsFlatMove.mk (v := v) hχ hα hβ
    (funext fun p => by
      by_cases hp : p ∈ HeegaardFloer.strip
      · rcases hcase p with hlt | hgt
        · rw [hvF 0 p hp hlt, zero_mul, sub_zero, one_smul, χ.left_inv (hsrc p hp hlt)]
        · exact hvE 0 p hp hgt
      · exact if_neg fun h' => hp h'.1)
    (by
      intro a ha
      rcases hcase a.2 with hlt | hgt
      · set W : Set (ℝ × ℝ × ℝ) := (Icc 0 1 ×ˢ HeegaardFloer.strip) ∩
          {b | T < ((σ : ℤ) : ℝ) * b.2.2}
        have hc : ContinuousOn (fun b : ℝ × ℝ × ℝ =>
            χ.symm ((1 - b.1 * ρ b.2) • χ (r.map b.2))) W :=
          χ.symm.continuousOn.comp
            (((continuous_const.sub (continuous_fst.mul
              (hρs.continuous.comp continuous_snd))).continuousOn).smul
              (χ.continuousOn.comp ((continuousOn_map hr).comp continuous_snd.continuousOn
                fun b hb => hb.1.2) fun b hb => hsrc _ hb.1.2 hb.2))
            fun b hb => hscale b.1 hb.1.1 b.2 _ (χ.map_source (hsrc _ hb.1.2 hb.2))
        exact ((hc.congr fun b hb => hvF b.1 b.2 hb.1.2 hb.2) a ⟨ha, hlt⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hlt)))
      · have hc : ContinuousOn (fun b : ℝ × ℝ × ℝ => r.map b.2)
            (Icc 0 1 ×ˢ HeegaardFloer.strip) :=
          (continuousOn_map hr).comp continuous_snd.continuousOn fun b hb => hb.2
        refine (hc a ha).congr_of_eventuallyEq ?_ (hvE _ _ ha.2 hgt)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (IsOpen.mem_nhds (isOpen_lt (f := fun b : ℝ × ℝ × ℝ => ((σ : ℤ) : ℝ) * b.2.2)
            (g := fun _ => T + 1)
            (by fun_prop) continuous_const) hgt)] with b hb hb'
        exact hvE b.1 b.2 hb.2 hb')
    (by
      intro μ hμ p hp
      rcases hcase p with hlt | hgt
      · set W : Set (ℝ × ℝ) := HeegaardFloer.strip ∩ {q | T < ((σ : ℤ) : ℝ) * q.2}
        have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
            (fun q => χ.symm ((1 - μ * ρ q) • χ (r.map q))) W :=
          (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
            (((contMDiff_iff_contDiff.2 (contDiff_const.sub (contDiff_const.mul hρs))
              ).contMDiffOn).smul ((contMDiffOn_of_mem_maximalAtlas hχ).comp
                ((contMDiffOn_map hr).mono inter_subset_left) fun q hq => hsrc q hq.1 hq.2))
            fun q hq => hscale μ hμ q _ (χ.map_source (hsrc q hq.1 hq.2))
        exact ((hc.congr fun q hq => hvF μ q hq.1 hq.2) p ⟨hp, hlt⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
            ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hlt)))
      · refine (contMDiffOn_map hr p hp).congr_of_eventuallyEq ?_ (hvE _ _ hp hgt)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (IsOpen.mem_nhds (isOpen_lt (f := fun b : ℝ × ℝ => ((σ : ℤ) : ℝ) * b.2)
            (g := fun _ => T + 1)
            (by fun_prop) continuous_const) hgt)] with q hq hq'
        exact hvE μ q hq hq')
    (fun μ hμ t => ⟨hedge hα hzT.1 μ hμ _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
        (map_edge_mem hr t).1,
      hedge hβ hzT.2 μ hμ _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (map_edge_mem hr t).2⟩)
    (fun a ha => (hcase a.2).imp
      (fun hlt => ⟨hsrc _ ha.2 hlt, by
        rw [hvF a.1 a.2 ha.2 hlt]
        exact χ.map_target (hscale a.1 ha.1 a.2 _ (χ.map_source (hsrc _ ha.2 hlt)))⟩)
      fun hgt => by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (IsOpen.mem_nhds (isOpen_lt (f := fun b : ℝ × ℝ × ℝ => ((σ : ℤ) : ℝ) * b.2.2)
            (g := fun _ => T + 1)
            (by fun_prop) continuous_const) hgt)] with b hb hb'
        exact hvE b.1 b.2 hb.2 hb')
    (by
      rcases hσz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact keepsEnd_of_scaled hr he hχ hz hz0 hconv hsrc hρ
          (fun p hp => Real.smoothTransition.one_of_one_le (by linarith)) hvF
      · refine keepsEnd_of_eq_late hr hr.2.2.2.2.2.1 hχ (R := -T) fun μ _ p hp hpR =>
          hvE μ p hp ?_
        simp at hpR ⊢
        linarith)
    (by
      rcases hσz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine keepsEnd_of_eq_late hr hr.2.2.2.2.2.2 hχ (R := -T) fun μ _ p hp hpR =>
          hvE μ p hp ?_
        simp at hpR ⊢
        linarith
      · exact keepsEnd_of_scaled hr he hχ hz hz0 hconv hsrc hρ
          (fun p hp => Real.smoothTransition.one_of_one_le (by linarith)) hvF))
  refine ⟨r', T + 2, hr', hpro, fun p hp hpR => ?_, fun p hp hpR => ?_⟩
  · rw [hmap, hvF 1 p hp (by linarith),
      show ρ p = 1 from Real.smoothTransition.one_of_one_le (by linarith), mul_one, sub_self,
      zero_smul, ← hz0, χ.left_inv hz]
  · rw [hmap, hvE 1 p hp (by linarith [le_max_left R₀ T₁])]

/-- **Both ends.** A representative is moved in its class, with what moves keep, to one whose map is
constant beyond some time at either end. -/
theorem exists_rep_constant_ends (hfl : HasFlatCharts (d := d) Tα Tβ) (hP : IsKeptByFlatMoves φ P)
    {r : StripRep d X} (hr : r.IsOver φ) (h : P r) :
    ∃ (r' : StripRep d X) (R : ℝ), r'.IsOver φ ∧ P r' ∧
      (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R → r'.map p = x) ∧
      ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 → r'.map p = y := by
  obtain ⟨r₁, R₁, hr₁, h₁, hx₁, -⟩ :=
    exists_rep_constant_end hfl hP hr h (σ := -1) (z := (x : X)) (Or.inl ⟨rfl, rfl⟩) 0
  obtain ⟨r₂, R₂, hr₂, h₂, hy₂, hkeep⟩ :=
    exists_rep_constant_end hfl hP hr₁ h₁ (σ := 1) (z := (y : X)) (Or.inr ⟨rfl, rfl⟩) (|R₁|)
  refine ⟨r₂, max (|R₁|) R₂, hr₂, h₂, fun p hp hpR => ?_, fun p hp hpR => hy₂ p hp ?_⟩
  · have h1 := le_max_left |R₁| R₂
    rw [hkeep p hp (by simp; linarith [abs_nonneg R₁])]
    exact hx₁ p hp (by simp; linarith [le_abs_self R₁])
  · simpa using (le_max_right |R₁| R₂).trans hpR

end FloerAnalysis.Orientation
