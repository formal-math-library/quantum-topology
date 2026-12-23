/-
The frames of a cover of the source along a map to the surface.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Frames
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.SourceCharts

/-!
# Reading charts and their frames

A chart of a cover of the source is read in a flat chart of the surface, or in the chart at the
puncture when it reaches east infinity.  Along a map `u₀` the differences of nearby points are
turned to real ones on both edges by the frame, at east infinity by dividing through the value of
the chart there.  Two such readings differ by a cocycle of linear maps, smooth off east infinity
and real on the boundary.

## Main definitions

* `BorderedFloer.Strips.SourceCover.readingChart`,
  `BorderedFloer.Strips.SourceCover.readingFactor`: the chart and the factor of a chart.
* `BorderedFloer.Strips.SourceCover.fibreReading`: the coordinate of a nearby point.
* `BorderedFloer.Strips.SourceCover.frameChange`: the cocycle.

## Main results

* `BorderedFloer.Strips.SourceCover.frameChange_comp`,
  `BorderedFloer.Strips.SourceCover.frameChange_fibreReading`: the cocycle and what it changes.
* `BorderedFloer.Strips.SourceCover.frameChange_real`,
  `BorderedFloer.Strips.SourceCover.fibreReading_real`: the boundary values.
* `BorderedFloer.Strips.SourceCover.contMDiffOn_frameChange`: smoothness.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

section Changes

variable {b c : OpenPartialHomeomorph H.Surface ℂ} {a : H.Surface}

/-- The change of a chart to itself has the identity as derivative. -/
theorem fderiv_change_self (hab : a ∈ b.source) :
    fderiv ℝ (b ∘ b.symm) (b a) = ContinuousLinearMap.id ℝ ℂ := by
  have h : b ∘ b.symm =ᶠ[𝓝 (b a)] id := by
    filter_upwards [b.open_target.mem_nhds (b.map_source hab)] with z hz using b.right_inv hz
  rw [h.fderiv_eq, fderiv_id]

/-- A change between flat charts keeps the real line at a point of the lower set. -/
theorem IsFlatChart.im_change_eq_zero (hb : IsFlatChart H b) (hc : IsFlatChart H c)
    (hab : a ∈ b.source) (hac : a ∈ c.source) (hα : a ∈ H.alphaSet) {w : ℂ} (hw : w.im = 0) :
    (fderiv ℝ (c ∘ b.symm) (b a) w).im = 0 := by
  have hbα := hb.alpha.resolve_left (not_disjoint_iff.2 ⟨a, hab, hα⟩)
  have hcα := hc.alpha.resolve_left (not_disjoint_iff.2 ⟨a, hac, hα⟩)
  refine FlatSystem.apply_change_eq_zero Complex.imCLM hb.smooth_symm hc.smooth hab hac
    (fun q hq hqα => (hcα q hq).1 hqα) ?_
  have hcont : Continuous fun t : ℝ => b a + t • w := by fun_prop
  filter_upwards [hcont.continuousAt.eventually_mem (b.open_target.mem_nhds
    (by simpa using b.map_source hab))] with t ht
  refine (hbα _ (b.map_target ht)).2 ?_
  rw [b.right_inv ht]
  simp [(hbα a hab).1 hα, hw]

/-- A change between flat charts keeps the imaginary line at a point of the upper set. -/
theorem IsFlatChart.re_change_eq_zero (hb : IsFlatChart H b) (hc : IsFlatChart H c)
    (hab : a ∈ b.source) (hac : a ∈ c.source) (hβ : a ∈ H.betaSet) {w : ℂ} (hw : w.re = 0) :
    (fderiv ℝ (c ∘ b.symm) (b a) w).re = 0 := by
  have hbβ := hb.beta.resolve_left (not_disjoint_iff.2 ⟨a, hab, hβ⟩)
  have hcβ := hc.beta.resolve_left (not_disjoint_iff.2 ⟨a, hac, hβ⟩)
  refine FlatSystem.apply_change_eq_zero Complex.reCLM hb.smooth_symm hc.smooth hab hac
    (fun q hq hqβ => (hcβ q hq).1 hqβ) ?_
  have hcont : Continuous fun t : ℝ => b a + t • w := by fun_prop
  filter_upwards [hcont.continuousAt.eventually_mem (b.open_target.mem_nhds
    (by simpa using b.map_source hab))] with t ht
  refine (hbβ _ (b.map_target ht)).2 ?_
  rw [b.right_inv ht]
  simp [(hbβ a hab).1 hβ, hw]

/-- At a point of the lower set a change from the chart at the puncture to a flat chart carries
the ray to the real line. -/
theorem IsFlatChart.im_change_endChart_eq_zero (hc : IsFlatChart H c) (hah : a ∈ H.endChart.source)
    (hac : a ∈ c.source) (hα : a ∈ H.alphaSet) {l : ℂ} (hl : l.im = 0) :
    (fderiv ℝ (c ∘ H.endChart.symm) (H.endChart a) (H.endChart a * l)).im = 0 :=
  FlatSystem.apply_change_eq_zero Complex.imCLM (contMDiffOn_endChart H).2 hc.smooth hah hac
    (fun q hq hqα => ((hc.alpha.resolve_left (not_disjoint_iff.2 ⟨a, hac, hα⟩)) q hq).1 hqα)
    (FlatSystem.eventually_add_smul_mem_alphaSet hah (fun h => hc.puncture_notMem (h ▸ hac)) hα hl)

/-- At a point of the lower set a change from a flat chart to the chart at the puncture carries
the real line to the ray. -/
theorem IsFlatChart.im_div_change_endChart_eq_zero (hb : IsFlatChart H b)
    (hah : a ∈ H.endChart.source) (hab : a ∈ b.source) (hα : a ∈ H.alphaSet) {w : ℂ}
    (hw : w.im = 0) :
    ((H.endChart a)⁻¹ * fderiv ℝ (H.endChart ∘ b.symm) (b a) w).im = 0 := by
  have h0 := FlatSystem.endChart_ne_zero hah (fun h => hb.puncture_notMem (h ▸ hab))
  set M := fderiv ℝ (b ∘ H.endChart.symm) (H.endChart a)
  set N := fderiv ℝ (H.endChart ∘ b.symm) (b a)
  obtain ⟨hh, hh'⟩ := contMDiffOn_endChart H
  have hNM : ∀ v, N (M v) = v := fun v => by
    rw [← FlatSystem.fderiv_change hh' hb.smooth hb.smooth_symm hh hah hab hah,
      fderiv_change_self hah]
    rfl
  have hr : (M (H.endChart a)).im = 0 := by
    simpa using hb.im_change_endChart_eq_zero hah hab hα (l := 1) Complex.one_im
  have hne : (M (H.endChart a)).re ≠ 0 := fun h => h0 (by
    rw [← hNM (H.endChart a), show M (H.endChart a) = 0 from Complex.ext h hr, map_zero])
  have key : N w = (w.re / (M (H.endChart a)).re) • H.endChart a := by
    rw [← hNM (H.endChart a), ← map_smul]
    refine congrArg N (Complex.ext ?_ ?_) <;> simp [hw, hr, hNM, div_mul_cancel₀ _ hne]
  rw [key, Complex.real_smul, ← mul_assoc, mul_comm (H.endChart a)⁻¹, mul_assoc,
    inv_mul_cancel₀ h0, mul_one]
  exact Complex.ofReal_im _

end Changes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

namespace SourceCover

variable (C : SourceCover H u v Pm Pp E r) (e : FlatSystem H) (u₀ : X → H.Surface)

open scoped Classical in
/-- The chart of the surface in which a chart of the cover is read. -/
def readingChart (i : Fin C.size) : OpenPartialHomeomorph H.Surface ℂ :=
  if Disjoint (C.nbhd i) E then C.flat i else H.endChart

open scoped Classical in
/-- The factor of a reading along `u₀`: the frame, at east infinity the value of `u₀`. -/
def readingFactor (i : Fin C.size) (p : X) : ℂ :=
  if Disjoint (C.nbhd i) E then frame ((C.chart i).toFun p).re else H.endChart (u₀ p)

/-- The coordinate along `u₀` of a point near its value. -/
def fibreReading (i : Fin C.size) (p : X) (z : H.Surface) : Fin 1 → ℂ :=
  scalarEquiv.symm
    ((C.readingFactor u₀ i p)⁻¹ * flatDifference e (C.readingChart i) (u₀ p) z)

/-- The change from the coordinates of the chart `i` to those of the chart `j`. -/
def frameChange (j i : Fin C.size) (p : X) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  if j = i then ContinuousLinearMap.id ℝ _ else
    scalarEquiv.symm.toContinuousLinearMap.comp
      ((((C.readingFactor u₀ j p)⁻¹ • ContinuousLinearMap.id ℝ ℂ).comp
        ((fderiv ℝ (C.readingChart j ∘ (C.readingChart i).symm)
          (C.readingChart i (u₀ p))).comp
          (C.readingFactor u₀ i p • ContinuousLinearMap.id ℝ ℂ))).comp
            scalarEquiv.toContinuousLinearMap)

/-- Away from east infinity the reading chart is flat. -/
theorem isFlatChart_readingChart {i : Fin C.size} (hi : Disjoint (C.nbhd i) E) :
    IsFlatChart H (C.readingChart i) := by
  rw [readingChart, if_pos hi]
  obtain ⟨K, hflat, -⟩ := C.image i hi
  exact hflat

/-- A compact part of the reading chart holds the image. -/
theorem exists_readingCompact {i : Fin C.size} (hi : Disjoint (C.nbhd i) E) :
    ∃ K, IsCompact K ∧ K ⊆ (C.readingChart i).source ∧ MapsTo u (C.nbhd i) K := by
  rw [readingChart, if_pos hi]
  obtain ⟨K, -, hK, hsub, hu, -⟩ := C.image i hi
  exact ⟨K, hK, hsub, hu⟩

/-- Away from east infinity the reading chart keeps the orientation. -/
theorem oriented_readingChart {i : Fin C.size} (hi : Disjoint (C.nbhd i) E) :
    ∀ q ∈ (C.readingChart i).source,
      0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.readingChart i) q) := by
  rw [readingChart, if_pos hi]
  obtain ⟨K, -, -, -, -, hdet⟩ := C.image i hi
  exact hdet

/-- At east infinity the reading chart is the chart at the puncture. -/
theorem readingChart_east {i : Fin C.size} (hi : ¬ Disjoint (C.nbhd i) E) :
    C.readingChart i = H.endChart := if_neg hi

/-- The reading charts are smooth with smooth inverses. -/
theorem contMDiffOn_readingChart (i : Fin C.size) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (C.readingChart i) (C.readingChart i).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (C.readingChart i).symm (C.readingChart i).target := by
  by_cases hi : Disjoint (C.nbhd i) E
  · exact ⟨(C.isFlatChart_readingChart hi).smooth, (C.isFlatChart_readingChart hi).smooth_symm⟩
  · rw [C.readingChart_east hi]
    exact contMDiffOn_endChart H

/-- The image of a domain lies in its reading chart. -/
theorem mapsTo_readingChart (i : Fin C.size) :
    MapsTo u (C.nbhd i) (C.readingChart i).source := by
  by_cases hi : Disjoint (C.nbhd i) E
  · obtain ⟨K, -, hK, hu⟩ := C.exists_readingCompact hi
    exact hu.mono_right hK
  · rw [C.readingChart_east hi]
    exact fun p hp => (C.image_east i (not_disjoint_iff_nonempty_inter.1 hi) hp).1

variable {C e u₀}

/-- The factor does not vanish off the puncture. -/
theorem readingFactor_ne_zero {i : Fin C.size} {p : X}
    (hi : u₀ p ∈ (C.readingChart i).source) (hp : u₀ p ≠ H.puncture) :
    C.readingFactor u₀ i p ≠ 0 := by
  by_cases h : Disjoint (C.nbhd i) E
  · rw [readingFactor, if_pos h]
    exact frame_ne_zero _
  · rw [readingFactor, if_neg h]
    exact FlatSystem.endChart_ne_zero (C.readingChart_east h ▸ hi) hp

/-- The change from a chart to itself. -/
@[simp]
theorem frameChange_self (i : Fin C.size) (p : X) :
    C.frameChange u₀ i i p = ContinuousLinearMap.id ℝ _ := if_pos rfl

/-- The change in formulas. -/
theorem frameChange_apply {j i : Fin C.size} {p : X} (hi : u₀ p ∈ (C.readingChart i).source)
    (hp : u₀ p ≠ H.puncture) (w : Fin 1 → ℂ) :
    C.frameChange u₀ j i p w = scalarEquiv.symm ((C.readingFactor u₀ j p)⁻¹ *
      fderiv ℝ (C.readingChart j ∘ (C.readingChart i).symm) (C.readingChart i (u₀ p))
        (C.readingFactor u₀ i p * scalarEquiv w)) := by
  by_cases h : j = i
  · subst h
    rw [frameChange_self, fderiv_change_self hi]
    simp [readingFactor_ne_zero hi hp]
  · simp [frameChange, if_neg h]

/-- **The cocycle.** -/
theorem frameChange_comp {j i m : Fin C.size} {p : X} (hj : u₀ p ∈ (C.readingChart j).source)
    (hi : u₀ p ∈ (C.readingChart i).source) (hm : u₀ p ∈ (C.readingChart m).source)
    (hp : u₀ p ≠ H.puncture) :
    (C.frameChange u₀ j i p).comp (C.frameChange u₀ i m p) = C.frameChange u₀ j m p := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, frameChange_apply hm hp, frameChange_apply hi hp,
    frameChange_apply hm hp]
  congr 2
  rw [ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc,
    mul_inv_cancel₀ (readingFactor_ne_zero hi hp), one_mul,
    ← FlatSystem.fderiv_change (C.contMDiffOn_readingChart m).2 (C.contMDiffOn_readingChart i).1
      (C.contMDiffOn_readingChart i).2 (C.contMDiffOn_readingChart j).1 hm hi hj]

/-- **The change of readings.** -/
theorem frameChange_fibreReading {j i : Fin C.size} {p : X}
    (hj : u₀ p ∈ (C.readingChart j).source) (hi : u₀ p ∈ (C.readingChart i).source)
    (hp : u₀ p ≠ H.puncture) (z : H.Surface) :
    C.frameChange u₀ j i p (C.fibreReading e u₀ i p z) = C.fibreReading e u₀ j p z := by
  simp only [frameChange_apply hi hp, fibreReading, ContinuousLinearEquiv.apply_symm_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (readingFactor_ne_zero hi hp), one_mul,
    ← e.flatDifference_change (C.contMDiffOn_readingChart i).1 (C.contMDiffOn_readingChart i).2
      (C.contMDiffOn_readingChart j).1 hi hj]

/-- The reading of the value itself vanishes. -/
theorem fibreReading_self (i : Fin C.size) (p : X) :
    C.fibreReading e u₀ i p (u₀ p) = 0 := by
  simp [fibreReading, e.flatDifference_self]

/-- On the right edge a chart reads with the factor one, at east infinity with the value of `u₀`;
on the left edge no chart reaches east infinity and the factor is `i`. -/
theorem readingFactor_boundary {i : Fin C.size} {p : X} (hb : p ∈ (𝓡∂ 2).boundary X)
    (hpi : p ∈ (C.chart i).source) (hi : u₀ p ∈ (C.readingChart i).source) :
    ((v p).re = 1 → Disjoint (C.nbhd i) E → C.readingFactor u₀ i p = 1) ∧
      ((v p).re = 0 → u₀ p ∈ H.betaSet →
        Disjoint (C.nbhd i) E ∧ C.readingFactor u₀ i p = Complex.I) := by
  have hco : (C.chart i).toFun p = v p :=
    C.coord_eq i ⟨p, ((C.source_eq i).subset hpi).1, hb⟩ hpi
  refine ⟨fun h1 hd => by rw [readingFactor, if_pos hd, hco, h1, frame_one], fun h0 hβ => ?_⟩
  have hd : Disjoint (C.nbhd i) E := by_contra fun hd => by
    rw [C.readingChart_east hd] at hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj hi
  exact ⟨hd, by rw [readingFactor, if_pos hd, hco, h0, frame_zero]⟩

/-- **The cocycle is real on the boundary.** -/
theorem frameChange_real {j i : Fin C.size} {p : X} (hb : p ∈ (𝓡∂ 2).boundary X)
    (hpi : p ∈ (C.chart i).source) (hpj : p ∈ (C.chart j).source)
    (hj : u₀ p ∈ (C.readingChart j).source) (hi : u₀ p ∈ (C.readingChart i).source)
    (hp : u₀ p ≠ H.puncture)
    (hbd : ((v p).re = 1 ∧ u₀ p ∈ H.alphaSet) ∨ ((v p).re = 0 ∧ u₀ p ∈ H.betaSet))
    {w : Fin 1 → ℂ} (hw : w ∈ CR.realSubspace 1) :
    C.frameChange u₀ j i p w ∈ CR.realSubspace 1 := by
  intro l
  have h0 : (scalarEquiv w).im = 0 := hw 0
  rw [frameChange_apply hi hp, scalarEquiv_symm_apply]
  rcases hbd with ⟨h1, hα⟩ | ⟨h1, hβ⟩
  · have hfi := (readingFactor_boundary (u₀ := u₀) hb hpi hi).1 h1
    have hfj := (readingFactor_boundary (u₀ := u₀) hb hpj hj).1 h1
    by_cases hdi : Disjoint (C.nbhd i) E <;> by_cases hdj : Disjoint (C.nbhd j) E
    · rw [hfi hdi, hfj hdj, inv_one, one_mul, one_mul]
      exact (C.isFlatChart_readingChart hdi).im_change_eq_zero
        (C.isFlatChart_readingChart hdj) hi hj hα h0
    · rw [hfi hdi, one_mul, readingFactor, if_neg hdj, C.readingChart_east hdj]
      exact (C.isFlatChart_readingChart hdi).im_div_change_endChart_eq_zero
        (C.readingChart_east hdj ▸ hj) hi hα h0
    · rw [hfj hdj, inv_one, one_mul, readingFactor, if_neg hdi, C.readingChart_east hdi]
      exact (C.isFlatChart_readingChart hdj).im_change_endChart_eq_zero
        (C.readingChart_east hdi ▸ hi) hj hα h0
    · have hs := C.readingChart_east hdi ▸ hi
      rw [readingFactor, if_neg hdj, readingFactor, if_neg hdi, C.readingChart_east hdi,
        C.readingChart_east hdj, fderiv_change_self hs, ContinuousLinearMap.id_apply, ← mul_assoc,
        inv_mul_cancel₀ (FlatSystem.endChart_ne_zero hs hp), one_mul]
      exact h0
  · obtain ⟨hdi, hfi⟩ := (readingFactor_boundary (u₀ := u₀) hb hpi hi).2 h1 hβ
    obtain ⟨hdj, hfj⟩ := (readingFactor_boundary (u₀ := u₀) hb hpj hj).2 h1 hβ
    have h := (C.isFlatChart_readingChart hdi).re_change_eq_zero
      (C.isFlatChart_readingChart hdj) hi hj hβ (w := Complex.I * scalarEquiv w) (by simp [h0])
    simpa [hfi, hfj, Complex.inv_I] using h

/-- **Boundary values.**  A reading of a point on the same set is real. -/
theorem fibreReading_real {i : Fin C.size} {p : X} (hb : p ∈ (𝓡∂ 2).boundary X)
    (hpi : p ∈ (C.chart i).source) (hi : u₀ p ∈ (C.readingChart i).source) {z : H.Surface}
    (hz : (u₀ p, z) ∈ e.domain)
    (hbd : ((v p).re = 1 ∧ u₀ p ∈ H.alphaSet ∧ z ∈ H.alphaSet) ∨
      ((v p).re = 0 ∧ u₀ p ∈ H.betaSet ∧ z ∈ H.betaSet)) :
    C.fibreReading e u₀ i p z ∈ CR.realSubspace 1 := by
  intro l
  rw [fibreReading, scalarEquiv_symm_apply]
  rcases hbd with ⟨h1, hα, hzα⟩ | ⟨h1, hβ, hzβ⟩
  · by_cases hd : Disjoint (C.nbhd i) E
    · rw [(readingFactor_boundary (u₀ := u₀) hb hpi hi).1 h1 hd, inv_one, one_mul]
      exact e.im_flatDifference (C.isFlatChart_readingChart hd) hi hα hzα hz
    · rw [readingFactor, if_neg hd, C.readingChart_east hd] at *
      obtain ⟨b, hab, -, hfb⟩ := exists_isFlatChart hz.1 isOpen_univ (mem_univ (u₀ p))
      rw [e.flatDifference_change hfb.smooth hfb.smooth_symm (contMDiffOn_endChart H).1 hab
        (C.readingChart_east hd ▸ hi)]
      exact hfb.im_div_change_endChart_eq_zero (C.readingChart_east hd ▸ hi) hab hα
        (e.im_flatDifference hfb hab hα hzα hz)
  · obtain ⟨hd, hf⟩ := (readingFactor_boundary (u₀ := u₀) hb hpi hi).2 h1 hβ
    have h := e.re_flatDifference (C.isFlatChart_readingChart hd) hi hβ hzβ hz
    simpa [hf, Complex.inv_I] using h

variable [BorderedRiemannSurface X]

/-- The factor is smooth where `u₀` is. -/
theorem contMDiffOn_readingFactor (hv : StripCover.IsStripMap v Pm Pp) {i : Fin C.size}
    {S : Set X} (hS : S ⊆ (C.chart i).source)
    (hu₀ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u₀ S) (hmap : MapsTo u₀ S (C.readingChart i).source) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (C.readingFactor u₀ i) S := by
  by_cases hi : Disjoint (C.nbhd i) E
  · rw [show C.readingFactor u₀ i = (frame ∘ Complex.re) ∘ (C.chart i).toFun from
      funext fun p => if_pos hi]
    exact (contDiff_frame.comp Complex.reCLM.contDiff).contMDiff.comp_contMDiffOn
      ((contMDiffOn_stripChart hv (C.chart i) (by
        rw [C.source_eq i]; exact disjoint_sdiff_left)).mono hS)
  · rw [show C.readingFactor u₀ i = H.endChart ∘ u₀ from funext fun p => if_neg hi]
    exact (contMDiffOn_endChart H).1.comp hu₀ fun p hp => C.readingChart_east hi ▸ hmap hp

/-- **The cocycle is smooth off east infinity.** -/
theorem contMDiffOn_frameChange (hv : StripCover.IsStripMap v Pm Pp) {j i : Fin C.size}
    {S : Set X} (hSj : S ⊆ (C.chart j).source) (hSi : S ⊆ (C.chart i).source)
    (hu₀ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u₀ S) (hj : MapsTo u₀ S (C.readingChart j).source)
    (hi : MapsTo u₀ S (C.readingChart i).source) (hne : ∀ p ∈ S, u₀ p ≠ H.puncture) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) ∞ (C.frameChange u₀ j i) S := by
  by_cases hji : j = i
  · subst hji
    exact contMDiffOn_const.congr fun p _ => frameChange_self j p
  set φ := C.readingChart i
  set ψ := C.readingChart j
  have hD : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (ψ ∘ φ.symm) z) (φ.symm.trans ψ).source :=
    (FlatSystem.contDiffOn_change (C.contMDiffOn_readingChart i).2
      (C.contMDiffOn_readingChart j).1).fderiv_of_isOpen (φ.symm.trans ψ).open_source (by simp)
  have hM := (contMDiffOn_iff_contDiffOn.2 hD).comp
    ((C.contMDiffOn_readingChart i).1.comp hu₀ hi) fun p hp =>
      (⟨φ.map_source (hi hp), by simpa [φ, φ.left_inv (hi hp)] using hj hp⟩ :
        φ (u₀ p) ∈ (φ.symm.trans ψ).source)
  have hsmul : ContDiff ℝ ∞ fun c : ℂ => c • ContinuousLinearMap.id ℝ ℂ :=
    contDiff_id.smul contDiff_const
  have hinv : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => (C.readingFactor u₀ j p)⁻¹) S :=
    ((contDiffOn_inv ℝ (𝕜' := ℂ)).contMDiffOn).comp (contMDiffOn_readingFactor hv hSj hu₀ hj)
      fun p hp => readingFactor_ne_zero (hj hp) (hne p hp)
  exact ((contMDiffOn_const.clm_comp (((hsmul.contMDiff.comp_contMDiffOn hinv).clm_comp
    (hM.clm_comp (hsmul.contMDiff.comp_contMDiffOn
      (contMDiffOn_readingFactor hv hSi hu₀ hi)))).clm_comp contMDiffOn_const)).congr
        fun p _ => if_neg hji)

end SourceCover

end BorderedFloer.Strips
