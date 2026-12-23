/-
The arc of orbits through the slice of a positive pair of readings.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSignConstant
import Canon.Lemmas.FloerApplications.Signs.SliceCrossing
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# The arc of a positive pair

The translates of the disks near one along which two readings are positive meet the level of the
first reading at small times, and only once.  So the slice of the disks on that level maps onto a
neighbourhood in the orbit space, injectively: its parameter, the value of the second reading, is
a coordinate there, positive along each disk of the slice.

## Main definitions

* `FarFloer.Signs.IsPositiveCoordinate`: the coordinates.

## Main results

* `FarFloer.Signs.IsOrbitSetting.exists_arc`: the arc.
* `FarFloer.Signs.IsOrbitSetting.exists_isPositiveCoordinate`: the coordinate.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton

noncomputable section

namespace FarFloer.Signs

open FloerAnalysis (translate stripForm UnparametrizedModuliSpace)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x y : ↥(Tα ∩ Tβ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
  {u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ}

/-- Translation is continuous in the time and the disk together. -/
theorem continuous_translate : Continuous fun z : ℝ × moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ
    (x : X) y φ => (⟨translate z.1 z.2.1, FloerAnalysis.translate_mem_moduliSpace z.2.2 z.1⟩ :
      moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) :=
  (FloerAnalysis.continuous_comp_diskShift.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- What holds near a disk holds of the short translates of the nearby disks. -/
theorem eventually_translate
    {P : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ → Prop} (h : ∀ᶠ v in 𝓝 u, P v) :
    ∃ η > 0, ∀ᶠ v in 𝓝 u, ∀ τ, |τ| ≤ η →
      P ⟨translate τ v.1, FloerAnalysis.translate_mem_moduliSpace v.2 τ⟩ := by
  have ht := (continuous_translate (φ := φ)).tendsto ((0 : ℝ), u)
  rw [show (⟨translate 0 u.1, FloerAnalysis.translate_mem_moduliSpace u.2 0⟩ :
    moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) = u from
      Subtype.ext (translate_zero_eq u.1)] at ht
  obtain ⟨I, hI, U, hU, hIU⟩ := mem_nhds_prod_iff.1 (ht.eventually h)
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hI
  refine ⟨η, hη, mem_of_superset hU fun v hv τ hτ => hIU (mk_mem_prod (hball ?_) hv)⟩
  simpa using hτ

namespace IsOrbitSetting

/-- **Crossings.**  Where the speed of a reading is not zero the nearby disks have small translates
with the value of the disk. -/
theorem eventually_exists_translate_value_eq {e : PointReading d X}
    (he : e.point ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hz : stripForm u.1 e.point ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source)
    (hne : e.speed u.1 ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ v in 𝓝 u, ∃ τ, |τ| < μ ∧ e.value (translate τ v.1) = e.value u.1 := by
  have hep : e.point ∈ strip := ⟨Ioo_subset_Icc_self he.1, mem_univ _⟩
  obtain ⟨η, hη, hev⟩ := eventually_translate (eventually_value_mem hep hz)
  have hd : HasDerivAt (fun τ => e.value (translate τ u.1)) (e.speed u.1) 0 := by
    have h0 : e.shift 0 = e := by simp [PointReading.shift]
    have h := hasDerivAt_value_translate (u := u) e he (τ := 0) (by rwa [h0])
    rwa [h0] at h
  have hjoint : ∀ v τ,
      stripForm (translate τ (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ).1) e.point ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source →
      ContinuousAt (fun z : ℝ × moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ =>
        e.value (translate z.1 z.2.1)) (τ, v) := fun v τ hv => by
    have h1 : ContinuousAt (fun w : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ =>
        e.value w.1) ⟨translate τ v.1, FloerAnalysis.translate_mem_moduliSpace v.2 τ⟩ :=
      continuousAt_value hep hv
    exact ContinuousAt.comp (g := fun w : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ =>
        e.value w.1) (f := fun z : ℝ × moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ =>
        (⟨translate z.1 z.2.1, FloerAnalysis.translate_mem_moduliSpace z.2.2 z.1⟩ :
          moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)) (x := (τ, v))
      h1 continuous_translate.continuousAt
  have h := eventually_exists_small_time (f := fun (v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ
      (x : X) y φ) τ => e.value (translate τ v.1)) (z₀ := u) hd hne hη
    (fun τ hτ => ContinuousAt.comp
      (f := fun v : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ => (τ, v))
      (hjoint u τ (hev.self_of_nhds τ hτ.le)) (continuousAt_const.prodMk continuousAt_id))
    (hev.mono fun v hv τ hτ => (ContinuousAt.comp (f := fun σ : ℝ => (σ, v))
      (hjoint v τ (hv τ (abs_le.2 ⟨hτ.1.le, hτ.2.le⟩)))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt) hμ
  simpa only [translate_zero_eq] using h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {T : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {o : CoherentOrientation 𝒥 Tα Tβ} {ξ : FloerAnalysis.TR.StripSections d p}
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The arc.**  The slice of a positive pair is a neighbourhood in the orbit space, without
repetitions, and the pair is positive along its disks. -/
theorem exists_arc (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hne : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, ∃ z z', v z ≠ v z')
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {a b : PointReading d X}
    (h : IsPositiveReading o J φ u.1 a b) :
    ∃ (g : ℝ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (δ : ℝ), 0 < δ ∧
      g (b.value u.1) = u ∧
      ContinuousOn g (Icc (b.value u.1 - δ) (b.value u.1 + δ)) ∧
      (∀ t ∈ Icc (b.value u.1 - δ) (b.value u.1 + δ), IsPositiveReading o J φ (g t).1 a b ∧
        a.value (g t).1 = a.value u.1 ∧ b.value (g t).1 = t ∧
        ∀ᶠ v in 𝓝 (g t), a.value v.1 = a.value u.1 → g (b.value v.1) = v) ∧
      InjOn (fun t => UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ (g t))
        (Icc (b.value u.1 - δ) (b.value u.1 + δ)) ∧
      ∀ δ' ∈ Ioc 0 δ,
        (fun t => UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ (g t)) ''
            Ioo (b.value u.1 - δ') (b.value u.1 + δ') ∈
          𝓝 (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u) := by
  obtain ⟨hfr, hpos⟩ := h.at_rep hJ hS hc hξ
  have hspu : a.speed u.1 ≠ 0 := fun h0 => by simp [h0] at hpos
  obtain ⟨γ, w, g, δ₀, hδ₀, -, -, -, -, -, hg0, hgc, hon, huniq⟩ :=
    hS.exists_slice x.2 y.2 hc hξ hr hsmall h.point_fst h.point_snd h.mem_fst h.mem_snd hfr
  set t₀ := b.value u.1
  obtain ⟨N, hN, hNo, huN⟩ := _root_.eventually_nhds_iff.1 huniq
  have hap : a.point ∈ strip := ⟨Ioo_subset_Icc_self h.point_fst.1, mem_univ _⟩
  have hbp : b.point ∈ strip := ⟨Ioo_subset_Icc_self h.point_snd.1, mem_univ _⟩
  -- short translates of the nearby disks move the first value
  obtain ⟨η, hη, hmove⟩ := eventually_translate
    ((eventually_value_mem hap h.mem_fst).and (hS.eventually_speed_mul_pos hc hξ hr hsmall
      h.point_fst h.point_snd h.mem_fst h.mem_snd hfr hspu))
  obtain ⟨U, hU, hUη⟩ := FloerAnalysis.GLUB.exists_nhds_abs_lt hne u hη
  have hgt : ContinuousAt g t₀ :=
    hgc.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have hgood : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - δ₀) (t₀ + δ₀) ∧ IsPositiveReading o J φ (g t).1 a b ∧
      g t ∈ N ∧ g t ∈ U ∧ ∀ τ, |τ| ≤ η →
        (stripForm (translate τ (g t).1) a.point ∈
            (extChartAt 𝓘(ℝ, Fin d → ℂ) a.centre).source ∧
          0 < a.speed (translate τ (g t).1) * a.speed u.1) := by
    have hall := (hS.eventually_isPositiveReading hJ hc hξ hr hsmall h).and
      ((hNo.eventually_mem huN).and ((show ∀ᶠ v in 𝓝 u, v ∈ U from hU).and hmove))
    have ht := hgt.tendsto
    rw [hg0] at ht
    exact (isOpen_Ioo.eventually_mem ⟨by linarith, by linarith⟩).and (ht.eventually hall)
  obtain ⟨δ, hδ, hδgood⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hgood
  rw [Real.closedBall_eq_Icc] at hδgood
  refine ⟨g, δ, hδ, hg0, hgc.mono fun t ht => (hδgood ht).1, fun t ht => ?_, ?_, fun δ' hδ' => ?_⟩
  · obtain ⟨htI, hpt, htN, -, -⟩ := hδgood ht
    exact ⟨hpt, (hon t htI).2.1, (hon t htI).2.2,
      (hNo.eventually_mem htN).mono fun v hv => hN v hv⟩
  · intro s hs t ht he
    obtain ⟨hsI, -, -, hsU, hsm⟩ := hδgood hs
    obtain ⟨htI, -, -, htU, -⟩ := hδgood ht
    obtain ⟨τ, hτ⟩ := FloerAnalysis.GLUB.exists_translate_eq_of_mk_eq he
    have hτη := hUη _ hsU _ htU τ hτ
    obtain rfl : τ = 0 := by
      by_contra hτ0
      have hin : ∀ σ ∈ uIcc 0 τ, |σ| ≤ η := fun σ hσ => by
        have := abs_sub_left_of_mem_uIcc hσ
        simp only [sub_zero] at this
        linarith
      have hd : ∀ σ ∈ uIcc 0 τ, HasDerivAt (fun σ => a.value (translate σ (g s).1))
          (a.speed (translate σ (g s).1)) σ := fun σ hσ => by
        obtain ⟨hsrc, -⟩ := hsm σ (hin σ hσ)
        rw [FloerAnalysis.NICE.stripForm_translate σ _ hap] at hsrc
        rw [a.speed_translate σ h.point_fst]
        exact hasDerivAt_value_translate a h.point_fst hsrc
      obtain ⟨σ, hσ, hσ0⟩ := exists_hasDerivAt_eq_zero
        (f := fun σ => a.value (translate σ (g s).1))
        (f' := fun σ => a.speed (translate σ (g s).1))
        (show min 0 τ < max 0 τ from min_lt_max.2 (Ne.symm hτ0))
        (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
        (by
          have e : a.value (translate τ (g s).1) = a.value (translate 0 (g s).1) := by
            rw [hτ, translate_zero_eq, (hon s hsI).2.1, (hon t htI).2.1]
          rcases le_total 0 τ with h' | h'
          · simp only [min_eq_left h', max_eq_right h', e]
          · simp only [min_eq_right h', max_eq_left h', e])
        fun σ hσ => hd σ (Ioo_subset_Icc_self hσ)
      have := (hsm σ (hin σ (Ioo_subset_Icc_self hσ))).2
      rw [hσ0, zero_mul] at this
      exact lt_irrefl _ this
    rw [translate_zero_eq] at hτ
    rw [← (hon s hsI).2.2, ← (hon t htI).2.2, hτ]
  · obtain ⟨μ, hμ, hmoved⟩ := eventually_translate (u := u)
      ((hNo.eventually_mem huN).and
        ((continuousAt_value hbp h.mem_snd).eventually
          (isOpen_Ioo.mem_nhds ⟨by linarith [hδ'.1], by linarith [hδ'.1]⟩ :
            Ioo (t₀ - δ') (t₀ + δ') ∈ 𝓝 t₀)))
    refine mem_of_superset (FloerAnalysis.GLUB.isOpenQuotientMap_mk.isOpenMap.image_mem_nhds
      ((eventually_exists_translate_value_eq h.point_fst h.mem_fst hspu hμ).and hmoved)) ?_
    rintro _ ⟨v, ⟨⟨τ, hτ, hτa⟩, hv⟩, rfl⟩
    obtain ⟨hvN, hvb⟩ := hv τ hτ.le
    refine ⟨_, hvb, ?_⟩
    show UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ
      (g (b.value (translate τ v.1))) = _
    rw [hN ⟨translate τ v.1, FloerAnalysis.translate_mem_moduliSpace v.2 τ⟩ hvN hτa]
    exact ((FloerAnalysis.GLUB.mk_eq_mk_iff v _).2
      (FloerAnalysis.GLUB.isTranslate_translate τ v.1)).symm

end IsOrbitSetting

/-- The coordinate `c` of the orbit space is positive: at each point of its domain some pair of
readings is positive along a disk of the orbit, and near that disk, on the level of the first
reading, the coordinate is the value of the second. -/
def IsPositiveCoordinate (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (c : Set (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) ×
      (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ → ℝ)) : Prop :=
  IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 ∧
    ∀ m ∈ c.1, ∃ (u : moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (a b : PointReading d X),
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u = m ∧
      IsPositiveReading o J φ u.1 a b ∧
      ∀ᶠ v in 𝓝 u, a.value v.1 = a.value u.1 →
        c.2 (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ v) = b.value v.1

namespace IsOrbitSetting

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : FloerAnalysis.Orientation.FramedTori (d := d) Tα Tβ}
  {T : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {o : CoherentOrientation 𝒥 Tα Tβ} {ξ : FloerAnalysis.TR.StripSections d p}
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The coordinate** of a positive pair, and a chart, at the orbit of the disk. -/
theorem exists_isPositiveCoordinate (hS : IsOrbitSetting p F J T φ) (hJ : J ∈ 𝒥)
    (hne : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, ∃ z z', v z ≠ v z')
    (hc : FloerAnalysis.TR.IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hξ : FloerAnalysis.TR.IsSectionOf Φ ρ ξ u.1) (hr : 2 * r < ρ)
    (hsmall : ∀ q, ‖FloerAnalysis.CR.rep ξ q‖ ≤ r) {a b : PointReading d X}
    (h : IsPositiveReading o J φ u.1 a b) :
    (∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ
      (x : X) y φ) ℝ, UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u ∈
        θ.source) ∧
    ∃ c, IsPositiveCoordinate o J φ c ∧
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u ∈ c.1 := by
  have := FloerAnalysis.GLUB.t2Space_unparametrized hne
  obtain ⟨g, δ, hδ, hg0, hgc, hon, hinj, himg⟩ := hS.exists_arc hJ hne hc hξ hr hsmall h
  set t₀ := b.value u.1
  set G := fun t => UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ (g t) with hG
  have hGc : ContinuousOn G (Icc (t₀ - δ) (t₀ + δ)) :=
    FloerAnalysis.GLUB.isOpenQuotientMap_mk.continuous.comp_continuousOn hgc
  have hG0 : G t₀ = UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ u := by
    simp [G, hg0]
  have hnhds : G '' Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 (G t₀) := hG0 ▸ himg δ ⟨hδ, le_rfl⟩
  refine ⟨hG0 ▸ FloerAnalysis.GLUB.exists_chart_of_arc (γ := G) ⟨by linarith, by linarith⟩ hGc hinj
    (mem_of_superset hnhds (image_mono Ioo_subset_Icc_self)), ?_⟩
  have hleft := hinj.leftInvOn_invFunOn
  refine ⟨(interior (G '' Ioo (t₀ - δ) (t₀ + δ)), Function.invFunOn G (Icc (t₀ - δ) (t₀ + δ))),
    ⟨isOpen_interior, ?_, fun m hm m' hm' he => ?_, fun m hm => ?_⟩,
    hG0 ▸ mem_interior_iff_mem_nhds.2 hnhds⟩
  · dsimp only
    refine ContinuousOn.mono ?_ (interior_subset.trans (image_mono Ioo_subset_Icc_self))
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨G '' (Icc (t₀ - δ) (t₀ + δ) ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        (hGc.mono inter_subset_left)).isClosed, ?_⟩
    ext m
    constructor
    · rintro ⟨hmC, t, ht, rfl⟩
      rw [mem_preimage, hleft ht] at hmC
      exact ⟨mem_image_of_mem G ⟨ht, hmC⟩, mem_image_of_mem G ht⟩
    · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hleft ht], mem_image_of_mem G ht⟩
  · dsimp only at he
    obtain ⟨t, ht, rfl⟩ := interior_subset hm
    obtain ⟨t', ht', rfl⟩ := interior_subset hm'
    exact congrArg G (by rwa [hleft (Ioo_subset_Icc_self ht),
      hleft (Ioo_subset_Icc_self ht')] at he)
  · obtain ⟨t, ht, rfl⟩ := interior_subset hm
    obtain ⟨hpt, hat, hbt, huniq⟩ := hon t (Ioo_subset_Icc_self ht)
    refine ⟨g t, a, b, rfl, hpt, ?_⟩
    have hbI : ∀ᶠ v in 𝓝 (g t), b.value v.1 ∈ Ioo (t₀ - δ) (t₀ + δ) :=
      (continuousAt_value ⟨Ioo_subset_Icc_self hpt.point_snd.1, mem_univ _⟩ hpt.mem_snd).eventually
        (isOpen_Ioo.mem_nhds (show b.value (g t).1 ∈ _ by rwa [hbt]))
    filter_upwards [huniq, hbI] with v hv hvI hva
    have e := congrArg (UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
      (hv (hva.trans hat))
    rw [← e]
    exact hleft (Ioo_subset_Icc_self hvI)

end IsOrbitSetting

end FarFloer.Signs
