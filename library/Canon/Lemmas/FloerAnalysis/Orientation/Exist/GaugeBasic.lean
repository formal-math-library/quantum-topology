/-
Representatives and framed tori read in the charts of a complex manifold.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Reading in charts

On a complex manifold the derivatives of the charts commute with `i`.  Frames of two subsets that
extend smoothly near every point of them give, along the edges of a representative, smooth fields
that have exponential limits at the ends.

## Main definitions

* `FloerAnalysis.Orientation.chartDeriv`: the derivative of a chart.
* `FloerAnalysis.Orientation.FramedTori.ExtendsLocally`: the frames extend smoothly near each
  point.

## Main results

* `FloerAnalysis.Orientation.exists_rep_end`: the limits of a representative in the chart at an
  end.
* `FloerAnalysis.Orientation.contDiffWithinAt_chart_frame`,
  `FloerAnalysis.Orientation.endLimit_chart_frame`: the frames along the edges.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative at `q` of the chart at `z`, on the model space. -/
def chartDeriv (z q : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) q

/-- The frame in a chart is the derivative of the chart after the frame. -/
theorem frameInChart_eq (r : StripRep d X) (z : X) (p : ℝ × ℝ) :
    r.frameInChart z p = (chartDeriv (d := d) z (r.map p)).comp (r.frame p) :=
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The derivative of a chart is invertible. -/
theorem isUnit_chartDeriv {z q : X} (hq : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    IsUnit (chartDeriv (d := d) z q) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hq
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have h : ⇑(chartDeriv z q) = ⇑(mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z) q) := rfl
  rw [h, ← he]
  exact e.bijective

/-- A change of charts is smooth at the image of a point of both domains and its derivative
carries the one derivative of the charts to the other. -/
theorem exists_coordChange {w z q : X} (hw : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source)
    (hz : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).symm)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) w q) ∧
      chartDeriv z q = (fderiv ℝ
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).symm)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) w q)).comp (chartDeriv w q) := by
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) w with hew
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  have hs : ew q ∈ (ew.symm ≫ ez).source := by
    simp [hew, hez, PartialEquiv.trans_source] at hw hz ⊢
    exact ⟨(chartAt (Fin d → ℂ) w).map_source hw, by
      rwa [(chartAt (Fin d → ℂ) w).left_inv hw]⟩
  have hc : ContDiffAt ℝ ∞ (ez ∘ ew.symm) (ew q) := by
    have := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) z w hs
    rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at this
  refine ⟨hc, ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (ez ∘ ew.symm) (ew q) :=
    (hc.differentiableAt (by simp)).mdifferentiableAt
  have hwd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ew q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  have hev : (ez : X → Fin d → ℂ) =ᶠ[𝓝 q] (ez ∘ ew.symm) ∘ ew := by
    filter_upwards [(isOpen_extChartAt_source w).mem_nhds hw] with u hu
    exact (congrArg ez (ew.left_inv hu)).symm
  show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ez q = _
  rw [hev.mfderiv_eq, mfderiv_comp q hd hwd, mfderiv_eq_fderiv]
  rfl

/-- The derivative of a chart of a complex manifold commutes with `i`. -/
theorem chartDeriv_smul_I [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {z q : X}
    (hq : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (v : Fin d → ℂ) :
    chartDeriv z q (Complex.I • v) = Complex.I • chartDeriv z q v := by
  have h := HeegaardFloer.ComplexStructurePath.trivializationAt_smul_I
    (show q ∈ (chartAt (Fin d → ℂ) z).source by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]) v
  rw [trivializationAt_snd_eq hq, trivializationAt_snd_eq hq] at h
  exact h

/-- The frames `frame` of the points of `T` extend smoothly near each of them, in its chart. -/
def ExtendsLocallyAlong (T : Set X) (frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : Prop :=
  ∀ x ∈ T, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source ∧
    ∃ f : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ f (extChartAt 𝓘(ℝ, Fin d → ℂ) x '' O) ∧
      ∀ z ∈ T ∩ O, (chartDeriv x z).comp ((frame z).restrictScalars ℝ) =
        f (extChartAt 𝓘(ℝ, Fin d → ℂ) x z)

/-- The frames along both subsets extend smoothly near each point. -/
def FramedTori.ExtendsLocally {Tα Tβ : Set X} (F : FramedTori (d := d) Tα Tβ) : Prop :=
  ExtendsLocallyAlong Tα F.frameα ∧ ExtendsLocallyAlong Tβ F.frameβ

section Rep

variable {Tα Tβ : Set X} {x y : X} {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}

/-- The edges of a representative lie on the subsets. -/
theorem map_edge_mem (hr : r.IsOver φ) (t : ℝ) : r.map (1, t) ∈ Tα ∧ r.map (0, t) ∈ Tβ := by
  obtain ⟨h1, h0⟩ := hr.2.2.2.2.1 t
  have key : ∀ {T : Set X} {p : ℝ × ℝ}, r.frame p '' realVectors d = tangentVectors T (r.map p) →
      r.map p ∈ T := fun {T p} h => by
    obtain ⟨c, -, hc, hc0, -⟩ : r.frame p 0 ∈ tangentVectors T (r.map p) :=
      h ▸ mem_image_of_mem _ (show (0 : Fin d → ℂ) ∈ realVectors d from fun k => rfl)
    exact hc0 ▸ hc (mem_range_self 0)
  exact ⟨key h1, key h0⟩

/-- A representative is continuous on the strip. -/
theorem continuousOn_map (hr : r.IsOver φ) : ContinuousOn r.map HeegaardFloer.strip := by
  intro p hp
  have h3 : ContinuousWithinAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1)
      (HeegaardFloer.strip ×ˢ univ) (p, 0) :=
    (FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).continuousAt.comp_continuousWithinAt
      (hr.2.2.1.continuousOn (p, 0) ⟨hp, mem_univ _⟩)
  exact h3.comp (f := fun q => (q, (0 : Fin d → ℂ)))
    (continuous_id.prodMk continuous_const).continuousWithinAt fun q hq => ⟨hq, mem_univ _⟩

/-- A representative read in a chart is smooth. -/
theorem contDiffWithinAt_chart_map (hr : r.IsOver φ) {z : X} {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
      HeegaardFloer.strip p := by
  have h1 := hr.2.2.1 (p, 0) ⟨hp, mem_univ _⟩
  have h2 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => r.map a.1) (HeegaardFloer.strip ×ˢ univ) (p, 0) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ))).contMDiffAt.comp_contMDiffWithinAt
      (p, 0) h1
  have h3 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : (ℝ × ℝ) × (Fin d → ℂ) => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map a.1))
      (HeegaardFloer.strip ×ˢ univ) (p, 0) :=
    ContMDiffAt.comp_contMDiffWithinAt (g := extChartAt 𝓘(ℝ, Fin d → ℂ) z) (p, 0)
      (contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])) h2
  exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h3).comp (f := fun q => (q, (0 : Fin d → ℂ))) p
    (contDiffWithinAt_id.prodMk contDiffWithinAt_const) fun q hq => ⟨hq, mem_univ _⟩

/-- **The ends in the chart.** Beyond a time the representative stays in the chart at the end;
its map, frame and potential have limits there, that of the frame being invertible. -/
theorem exists_rep_end (hr : r.IsOver φ) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) :
    ∃ (R : ℝ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ p ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧
      EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ ∧
      EndLimit (r.frameInChart z) l σ ∧
      EndLimit r.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ := by
  obtain ⟨l, l', hinv, hl, ⟨R, hR⟩, hm, hf, hp⟩ := he
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) ∧ l' s = Ring.inverse (l s) := fun s hs => by
    let u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ := ⟨l s, l' s, (hinv s hs).1, (hinv s hs).2⟩
    exact ⟨u.isUnit, (Ring.inverse_unit u).symm⟩
  have hpl : ContDiffOn ℝ ∞ (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s)
      (Icc 0 1) := by
    refine ContDiffOn.clm_comp (fun s hs => ?_)
      (hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    obtain ⟨u, hu⟩ := (hu s hs).1
    have hd := u.contDiffAt_ringInverse (n := ∞)
    rw [hu] at hd
    exact hd.comp_contDiffWithinAt s (hl s hs)
  have hsrc : ∀ p ∈ endRegion σ R, r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp =>
    hR p hp.1 (le_of_lt hp.2)
  refine ⟨R, l, hR, fun s hs => (hu s hs).1,
    endLimit_of_convergesAtEnd (R := R) (fun p hp => (contDiffWithinAt_chart_map hr hp.1
      (hsrc p hp)).mono inter_subset_left) contDiffOn_const hm,
    endLimit_of_convergesAtEnd (R := R) (fun p hp => ((contDiffWithinAt_frameInChart hr hp.1
      (hsrc p hp)).1).mono inter_subset_left) hl hf,
    endLimit_of_convergesAtEnd (R := R) (hr.2.2.2.1.mono inter_subset_left) hpl ?_⟩
  intro n
  obtain ⟨δ, hδ, C, R', h⟩ := hp n
  refine ⟨δ, hδ, C, R', fun p hp hpR => ?_⟩
  refine le_of_eq_of_le (congrArg _ (iteratedFDerivWithin_congr (fun q hq => ?_) hp n)) (h p hp hpR)
  show _ = r.potential q - (l' q.1).comp (derivWithin l (Icc 0 1) q.1)
  rw [(hu q.1 hq.1).2]
  rfl

variable {T : Set X} {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- Frames that extend locally, along an edge on their subset, are smooth in every chart. -/
theorem contDiffWithinAt_chart_frame (hF : ExtendsLocallyAlong T frame) (hr : r.IsOver φ)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hT : ∀ t, r.map (c, t) ∈ T) {z : X} {p : ℝ × ℝ}
    (hz : r.map (c, p.2) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      (chartDeriv z (r.map (c, q.2))).comp ((frame (r.map (c, q.2))).restrictScalars ℝ)) p := by
  set w := r.map (c, p.2) with hw
  obtain ⟨O, hO, hwO, hOs, f, hf, hfF⟩ := hF w (hT p.2)
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) w with hew
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  have hmaps : MapsTo (fun q : ℝ × ℝ => (c, q.2)) univ HeegaardFloer.strip := fun q _ =>
    ⟨hc, mem_univ _⟩
  have hpoint : ContDiff ℝ ∞ fun q : ℝ × ℝ => (c, q.2) := contDiff_const.prodMk contDiff_snd
  have hu : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ew (r.map (c, q.2))) p :=
    contDiffWithinAt_univ.1 ((contDiffWithinAt_chart_map hr (p := (c, p.2)) (z := w)
      ⟨hc, mem_univ p.2⟩ (hOs hwO)).comp
      (f := fun q : ℝ × ℝ => (c, q.2)) p hpoint.contDiffAt.contDiffWithinAt hmaps)
  have hcont : ContinuousAt (fun q : ℝ × ℝ => r.map (c, q.2)) p :=
    (continuousWithinAt_univ _ _).1 ((continuousOn_map hr (c, p.2) ⟨hc, mem_univ _⟩).comp
      (f := fun q : ℝ × ℝ => (c, q.2)) hpoint.continuous.continuousWithinAt hmaps)
  have himg : ew '' O ∈ 𝓝 (ew w) := by
    refine Filter.mem_of_superset (((chartAt (Fin d → ℂ) w).isOpen_image_of_subset_source hO
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact hOs)).mem_nhds
        (mem_image_of_mem _ hwO)) ?_
    simp [hew]
  have hfd : ContDiffAt ℝ ∞ f (ew w) := hf.contDiffAt himg
  obtain ⟨hτ, -⟩ := exists_coordChange (w := w) (z := z) (hOs hwO) hz
  have hτ' : ContDiffAt ℝ ∞ (fderiv ℝ (ez ∘ ew.symm)) (ew w) := hτ.fderiv_right le_rfl
  have hev : ∀ᶠ q in 𝓝 p, (chartDeriv z (r.map (c, q.2))).comp
      ((frame (r.map (c, q.2))).restrictScalars ℝ) =
      (fderiv ℝ (ez ∘ ew.symm) (ew (r.map (c, q.2)))).comp (f (ew (r.map (c, q.2)))) := by
    filter_upwards [hcont.eventually_mem (hO.mem_nhds hwO),
      hcont.eventually_mem ((isOpen_extChartAt_source z).mem_nhds hz)] with q hq hqz
    rw [(exists_coordChange (w := w) (hOs hq) hqz).2, ContinuousLinearMap.comp_assoc,
      hfF _ ⟨hT q.2, hq⟩]
  exact ((hτ'.comp p hu).clm_comp (hfd.comp p hu)).congr_of_eventuallyEq hev

/-- At an end the frames along an edge tend to the frame at the point. -/
theorem endLimit_chart_frame (hF : ExtendsLocallyAlong T frame) (hr : r.IsOver φ)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hT : ∀ t, r.map (c, t) ∈ T) {z : X} (hzT : z ∈ T) {σ : ℤˣ}
    (he : r.HasEnd z σ) :
    EndLimit (fun p : ℝ × ℝ =>
        (chartDeriv z (r.map (c, p.2))).comp ((frame (r.map (c, p.2))).restrictScalars ℝ))
      (fun _ => (chartDeriv z z).comp ((frame z).restrictScalars ℝ)) σ := by
  obtain ⟨R, l, hR, -, hm, -, -⟩ := exists_rep_end hr he
  obtain ⟨O, hO, hzO, hOs, f, hf, hfF⟩ := hF z hzT
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z
  have himg : IsOpen (ez '' O) := by
    have := (chartAt (Fin d → ℂ) z).isOpen_image_of_subset_source hO
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact hOs)
    simpa [ez] using this
  have h1 : EndLimit (fun p : ℝ × ℝ => f (ez (r.map p))) (fun _ => f (ez z)) σ :=
    hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => f a.2) (V := univ ×ˢ (ez '' O))
      (isOpen_univ.prod himg) (hf.comp contDiff_snd.contDiffOn fun a ha => ha.2.2)
      fun s _ => ⟨mem_univ _, mem_image_of_mem _ hzO⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 himg (ez z) (mem_image_of_mem _ hzO)
  obtain ⟨T₁, δ, C, -, hT1, -, hδ, -, hd⟩ := hm.exists_bounds_ge 0
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.Tendsto.eventually
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hδ)).const_mul C)
    (gt_mem_nhds (show C * 0 < ρ by simpa using hρ)))
  rw [show (chartDeriv z z).comp ((frame z).restrictScalars ℝ) = f (ez z) from
    hfF z ⟨hzT, hzO⟩]
  refine (h1.atEdge hc).congr (T₀ := max R (max T₁ M)) fun p _ hpR => ?_
  have hcp : ((c, p.2) : ℝ × ℝ) ∈ HeegaardFloer.strip := ⟨hc, mem_univ _⟩
  have hsrc := hR (c, p.2) hcp ((le_max_left _ _).trans hpR)
  have hnear : ez (r.map (c, p.2)) ∈ ez '' O := by
    refine hball (mem_ball_iff_norm.2 ?_)
    have h2 := hd (Transverse.endMap σ (c, p.2))
      ⟨by simpa [endMap_fst] using hc,
        show T₁ ≤ _ by
          rw [Transverse.endMap_apply]
          exact ((le_max_left _ _).trans (le_max_right _ _)).trans hpR⟩
    rw [Transverse.endMap_endMap] at h2
    refine h2.trans_lt ?_
    simpa [neg_mul, Transverse.endMap_apply] using
      hM _ (((le_max_right _ _).trans (le_max_right _ _)).trans hpR)
  obtain ⟨u, huO, hu⟩ := hnear
  have hue : r.map (c, p.2) ∈ O := by
    rwa [← (extChartAt 𝓘(ℝ, Fin d → ℂ) z).injOn (hOs huO) hsrc hu]
  exact hfF _ ⟨hT p.2, hue⟩

end Rep

end FloerAnalysis.Orientation
