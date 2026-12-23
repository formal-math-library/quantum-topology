/-
Generic sections of the contact planes along a map of a surface.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.Move
import Canon.Lemmas.EmbeddedContact.ZeroCount.Puncture

/-!
# Generic sections

A section of the contact planes along a map of a surface is in a local frame a complex-valued
function.  By Sard's theorem almost every small constant makes the zeros of this function
transverse, and zeros which are transverse already stay so.  With finitely many such changes all
zeros become transverse.

## Main results

* `EmbeddedContact.exists_isTransverseSection`: a section without zeros outside a compact set can be
  changed in a compact set so that its zeros are transverse and finite in number.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f : D → M}
  {s : D → EuclideanSpace ℝ (Fin 3)} {z₀ : D} {v v' : D → EuclideanSpace ℝ (Fin 3)} {X : D → ℂ}

/-- The derivative of a smooth function in a chart. -/
theorem contDiffAt_comp_chart_symm [IsManifold 𝓘(ℂ) ω D] {p z : D} (hz : z ∈ (chartAt ℂ p).source)
    (hX : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ X z) :
    ContDiffAt ℝ ∞ (fun ζ => X ((chartAt ℂ p).symm ζ)) (chartAt ℂ p z) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p).symm (chartAt ℂ p z) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt
      ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hz))
  rw [← contMDiffAt_iff_contDiffAt]
  refine ContMDiffAt.comp (chartAt ℂ p z) (g := X) ?_ h1
  rwa [(chartAt ℂ p).left_inv hz]

/-- The sign of a zero in a frame and a chart. -/
theorem zeroSign_eq_sign_det [IsManifold 𝓘(ℂ) ω D] (hα : Manifold3.IsContactForm o α) {p z : D}
    (hz : z ∈ (chartAt ℂ p).source)
    (hv : ∀ᶠ z in 𝓝 z, IsSmoothSectionAt f v z ∧ IsSmoothSectionAt f v' z ∧
      GaugeAnalysis.formAt α (f z) (v z) = 0 ∧ GaugeAnalysis.formAt α (f z) (v' z) = 0 ∧
        0 < GaugeAnalysis.curvatureAt α (f z) (v z) (v' z))
    (hX : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ X z) (hs : ∀ᶠ z in 𝓝 z, s z = frameSection v v' X z)
    (h0 : X z = 0) : zeroSign α f s z =
      SignType.sign (fderiv ℝ (fun ζ => X ((chartAt ℂ p).symm ζ)) (chartAt ℂ p z)).det := by
  obtain ⟨w', hw', hsign⟩ := exists_hasMFDerivAt_comp_chart hz
    ((contDiffAt_comp_chart_symm hz hX).differentiableAt (by simp)).hasFDerivAt
  have hw : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X z w' := by
    refine hw'.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds hz] with y hy
    rw [(chartAt ℂ p).left_inv hy]
  rw [zeroSign_congr hs, zeroSign_frameSection hα hv hX hw h0,
    hsign]

omit [TopologicalSpace D] [ChartedSpace ℂ D] in
/-- A section in a frame vanishes where its coordinates do. -/
theorem frameSection_eq_zero_iff (hα : Manifold3.IsContactForm o α) {z : D}
    (h : 0 < GaugeAnalysis.curvatureAt α (f z) (v z) (v' z)) :
    frameSection v v' X z = 0 ↔ X z = 0 := by
  have h1 := frameMap_frameSection (f := f) (v := v) (v' := v') (X := X) hα z
  refine ⟨fun h3 => ?_, fun h3 => by simp [frameSection, h3]⟩
  rw [h3, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left h.ne'

/-- **Transversality is open.** -/
theorem eventually_zeroSign_ne_zero [IsManifold 𝓘(ℂ) ω D] (hα : Manifold3.IsContactForm o α)
    {U : Set D} (hU : IsOpen U) {a b : D → EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ z ∈ U, IsSmoothSectionAt f s z ∧ GaugeAnalysis.formAt α (f z) (s z) = 0)
    (ha : ∀ z ∈ U, IsSmoothSectionAt f a z ∧ GaugeAnalysis.formAt α (f z) (a z) = 0)
    (hb : ∀ z ∈ U, IsSmoothSectionAt f b z ∧ GaugeAnalysis.formAt α (f z) (b z) = 0)
    (hz₀ : z₀ ∈ U) (h : s z₀ = 0 → zeroSign α f s z₀ ≠ 0) :
    ∀ᶠ q : ℂ × D in 𝓝 (0, z₀), s q.2 + frameSection a b (fun _ => q.1) q.2 = 0 →
      zeroSign α f (fun z => s z + frameSection a b (fun _ => q.1) z) q.2 ≠ 0 := by
  obtain ⟨v, v', hv⟩ := exists_frame hα (f := f) (z₀ := z₀) (by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    exact (hs z hz).1.contMDiffAt)
  obtain ⟨N, hN, hNo, hz₀N⟩ := eventually_nhds_iff.1 (hv.and ((hU.eventually_mem hz₀).and
    ((chartAt ℂ z₀).open_source.eventually_mem (mem_chart_source ℂ z₀))))
  obtain ⟨X, hX⟩ := exists_coordinates hα (fun z hz => (hN z hz).1) fun z hz => hs z (hN z hz).2.1
  obtain ⟨A, hA⟩ := exists_coordinates hα (fun z hz => (hN z hz).1) fun z hz => ha z (hN z hz).2.1
  obtain ⟨B, hB⟩ := exists_coordinates hα (fun z hz => (hN z hz).1) fun z hz => hb z (hN z hz).2.1
  let Y : ℂ → D → ℂ := fun c z => X z + (c.re • A z + c.im • B z)
  have hY : ∀ c, ∀ z ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y c) z := fun c z hz =>
    (hX z hz).1.add (((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := c.re)).smul (hA z hz).1).add
      ((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := c.im)).smul (hB z hz).1))
  have hsec : ∀ c, ∀ z ∈ N, s z + frameSection a b (fun _ => c) z = frameSection v v' (Y c) z :=
    fun c z hz => by
      simp only [frameSection, Y, (hX z hz).2, (hA z hz).2, (hB z hz).2]
      simp
      module
  have hzero : ∀ c, ∀ z ∈ N, s z + frameSection a b (fun _ => c) z = 0 ↔ Y c z = 0 :=
    fun c z hz => by rw [hsec c z hz, frameSection_eq_zero_iff hα (hN z hz).1.2.2.2.2]
  have hN₀ : ∀ᶠ q : ℂ × D in 𝓝 (0, z₀), q.2 ∈ N :=
    continuous_snd.continuousAt.eventually (hNo.mem_nhds hz₀N)
  by_cases h0 : X z₀ = 0
  · let φ := chartAt ℂ z₀
    have hd : ∀ {W : D → ℂ}, (∀ z ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ W z) → ∀ z ∈ N,
        ContDiffAt ℝ ∞ (fun ζ => W (φ.symm ζ)) (φ z) := fun hW z hz =>
      contDiffAt_comp_chart_symm (hN z hz).2.2 (hW z hz)
    have hdX := hd fun z hz => (hX z hz).1
    have hdA := hd fun z hz => (hA z hz).1
    have hdB := hd fun z hz => (hB z hz).1
    have hfd : ∀ c, ∀ z ∈ N, fderiv ℝ (fun ζ => Y c (φ.symm ζ)) (φ z) =
        fderiv ℝ (fun ζ => X (φ.symm ζ)) (φ z) + (c.re • fderiv ℝ (fun ζ => A (φ.symm ζ)) (φ z) +
          c.im • fderiv ℝ (fun ζ => B (φ.symm ζ)) (φ z)) := fun c z hz =>
      (((hdX z hz).differentiableAt (by simp)).hasFDerivAt.add
        ((((hdA z hz).differentiableAt (by simp)).hasFDerivAt.const_smul c.re).add
          (((hdB z hz).differentiableAt (by simp)).hasFDerivAt.const_smul c.im))).fderiv
    have hfr := fun z (hz : z ∈ N) => eventually_of_mem (hNo.mem_nhds hz) fun y hy => (hN y hy).1
    have hdet : (fderiv ℝ (fun ζ => X (φ.symm ζ)) (φ z₀)).det ≠ 0 := by
      have h1 := h (by rw [(hX z₀ hz₀N).2, frameSection_eq_zero_iff hα (hN z₀ hz₀N).1.2.2.2.2, h0])
      rwa [zeroSign_eq_sign_det hα (mem_chart_source ℂ z₀) (hfr z₀ hz₀N) (hX z₀ hz₀N).1
        (eventually_of_mem (hNo.mem_nhds hz₀N) fun y hy => (hX y hy).2) h0, cast_sign_ne_zero] at h1
    have hφ : ContinuousAt (fun q : ℂ × D => φ q.2) (0, z₀) :=
      ((chartAt ℂ z₀).continuousAt (mem_chart_source ℂ z₀)).comp (f := Prod.snd) (x := (0, z₀))
        continuous_snd.continuousAt
    have hcont : ∀ {W : D → ℂ}, ContDiffAt ℝ ∞ (fun ζ => W (φ.symm ζ)) (φ z₀) →
        ContinuousAt (fun q : ℂ × D => fderiv ℝ (fun ζ => W (φ.symm ζ)) (φ q.2)) (0, z₀) :=
      fun {W} hW => ContinuousAt.comp (f := fun q : ℂ × D => φ q.2) (x := (0, z₀))
        (hW.fderiv_right (m := 0) (by simp)).continuousAt hφ
    have hc : ContinuousAt (fun q : ℂ × D => (fderiv ℝ (fun ζ => X (φ.symm ζ)) (φ q.2) +
        (q.1.re • fderiv ℝ (fun ζ => A (φ.symm ζ)) (φ q.2) +
          q.1.im • fderiv ℝ (fun ζ => B (φ.symm ζ)) (φ q.2))).det) (0, z₀) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp ((hcont (hdX z₀ hz₀N)).add
        (((Complex.continuous_re.comp continuous_fst).continuousAt.smul (hcont (hdA z₀ hz₀N))).add
          ((Complex.continuous_im.comp continuous_fst).continuousAt.smul (hcont (hdB z₀ hz₀N)))))
    filter_upwards [hN₀, hc.eventually_ne (y := 0) (by simpa using hdet)] with q hq hq0 hqz
    rw [zeroSign_eq_sign_det hα (hN q.2 hq).2.2 (hfr q.2 hq) (hY q.1 q.2 hq)
      (eventually_of_mem (hNo.mem_nhds hq) fun y hy => hsec q.1 y hy) ((hzero q.1 q.2 hq).1 hqz),
      cast_sign_ne_zero, hfd q.1 q.2 hq]
    exact hq0
  · have hcont : ∀ {W : D → ℂ}, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ W z₀ →
        ContinuousAt (fun q : ℂ × D => W q.2) (0, z₀) := fun {W} hW =>
      hW.continuousAt.comp (f := Prod.snd) (x := ((0 : ℂ), z₀)) continuous_snd.continuousAt
    have hc : ContinuousAt (fun q : ℂ × D => Y q.1 q.2) (0, z₀) :=
      (hcont (hX z₀ hz₀N).1).add
        (((Complex.continuous_re.comp continuous_fst).continuousAt.smul (hcont (hA z₀ hz₀N).1)).add
          ((Complex.continuous_im.comp continuous_fst).continuousAt.smul (hcont (hB z₀ hz₀N).1)))
    filter_upwards [hN₀, hc.eventually_ne (y := 0) (by simpa [Y] using h0)] with q hq hq0 hqz
    exact absurd ((hzero q.1 q.2 hq).1 hqz) hq0

/-- **Generic constants**: near each point small constant changes in a frame make the zeros of a
section transverse. -/
theorem exists_frequently_zeroSign_ne_zero [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D]
    (hα : Manifold3.IsContactForm o α) {U : Set D} (hU : IsOpen U)
    (hf : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z) (hz₀ : z₀ ∈ U) :
    ∃ B ∈ 𝓝 z₀, B ⊆ U ∧ IsCompact B ∧ ∃ C ⊆ U, IsCompact C ∧ ∃ a b : D → EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ U, IsSmoothSectionAt f a z ∧ GaugeAnalysis.formAt α (f z) (a z) = 0) ∧
      (∀ z ∈ U, IsSmoothSectionAt f b z ∧ GaugeAnalysis.formAt α (f z) (b z) = 0) ∧
      (∀ z ∉ C, a z = 0 ∧ b z = 0) ∧ ∀ s : D → EuclideanSpace ℝ (Fin 3),
        (∀ z ∈ U, IsSmoothSectionAt f s z ∧ GaugeAnalysis.formAt α (f z) (s z) = 0) →
        ∃ᶠ c in 𝓝 (0 : ℂ), ∀ z ∈ B, s z + frameSection a b (fun _ => c) z = 0 →
          zeroSign α f (fun z => s z + frameSection a b (fun _ => c) z) z ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  obtain ⟨v, v', hv⟩ := exists_frame hα (f := f) (z₀ := z₀) (by
    filter_upwards [hU.mem_nhds hz₀] with z hz using hf z hz)
  obtain ⟨N, hN, hNo, hz₀N⟩ := eventually_nhds_iff.1 (hv.and ((hU.eventually_mem hz₀).and
    ((chartAt ℂ z₀).open_source.eventually_mem (mem_chart_source ℂ z₀))))
  obtain ⟨C, hC, hCN, hCc⟩ := local_compact_nhds (hNo.mem_nhds hz₀N)
  obtain ⟨B, hB, hBC, hBc⟩ := local_compact_nhds
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hC))
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ)
    hBc.isClosed hBC
  have hsec : ∀ X : D → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ X → (∀ z ∉ C, X z = 0) → ∀ z ∈ U,
      IsSmoothSectionAt f (frameSection v v' X) z ∧
        GaugeAnalysis.formAt α (f z) (frameSection v v' X z) = 0 := fun X hX hX0 z hz => by
    by_cases hzN : z ∈ N
    · have h := (hN z hzN).1
      exact ⟨isSmoothSectionAt_frameSection h.1 h.2.1 (hX z), formAt_frameSection h.2.2.1 h.2.2.2.1⟩
    · have h0 : ∀ y ∉ C, frameSection v v' X y = 0 := fun y hy => by simp [frameSection, hX0 y hy]
      have hzC : z ∉ C := fun h => hzN (hCN h)
      have h1 : IsSmoothSectionAt f (fun _ => 0) z := by
        refine (isSmoothSectionAt_iff (mem_extChartAt_source (f z))).2 ⟨hf z hz, ?_⟩
        simp only [map_zero]
        exact contMDiffAt_const
      exact ⟨h1.congr (eventually_of_mem (hCc.isClosed.isOpen_compl.mem_nhds hzC) h0),
        by rw [h0 z hzC, map_zero]⟩
  have hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => (χ z : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp χ.contMDiff
  have hχ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z => χ z • Complex.I :=
    (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).contDiff.contMDiff.comp χ.contMDiff
  refine ⟨B, hB, fun z hz => (hN z (hCN (interior_subset (hBC hz)))).2.1, hBc, C,
    fun z hz => (hN z (hCN hz)).2.1, hCc, frameSection v v' fun z => (χ z : ℂ),
    frameSection v v' fun z => χ z • Complex.I, hsec _ hχ fun z hz => by simp [hχ0 z hz],
    hsec _ hχ' fun z hz => by simp [hχ0 z hz],
    fun z hz => by simp [frameSection, hχ0 z hz], fun s hs => ?_⟩
  obtain ⟨X, hX⟩ := exists_coordinates hα (fun z hz => (hN z hz).1) fun z hz => hs z (hN z hz).2.1
  let φ := chartAt ℂ z₀
  let F : ℂ → ℂ := fun ζ => X (φ.symm ζ)
  have hF : ∀ z ∈ N, HasFDerivAt F (fderiv ℝ F (φ z)) (φ z) := fun z hz =>
    ((contDiffAt_comp_chart_symm (hN z hz).2.2 (hX z hz).1).differentiableAt (by simp)).hasFDerivAt
  let S : Set ℂ := φ '' {z ∈ N | (fderiv ℝ F (φ z)).det = 0}
  have hS : MeasureTheory.volume (F '' S) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun ζ => fderiv ℝ F ζ) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hF z hz.1).hasFDerivWithinAt
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.2
  have hd : Dense {c : ℂ | -c ∉ F '' S} := MeasureTheory.Measure.dense_of_ae
    (μ := MeasureTheory.volume) (MeasureTheory.measure_eq_zero_iff_ae_notMem.1
      ((MeasureTheory.Measure.measure_preimage_neg MeasureTheory.volume (F '' S)).trans hS))
  refine (mem_closure_iff_frequently.1 (hd 0)).mono fun c hc z hz h0 => ?_
  have hzN : z ∈ N := hCN (interior_subset (hBC hz))
  have hev : ∀ᶠ y in 𝓝 z, s y + frameSection (frameSection v v' fun z => (χ z : ℂ))
      (frameSection v v' fun z => χ z • Complex.I) (fun _ => c) y =
        frameSection v v' (fun y => X y + c) y := by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) z hz, hNo.mem_nhds hzN] with y hy hyN
    rw [(hX y hyN).2]
    simp only [frameSection, hy]
    simp
    module
  have h1 : X z + c = 0 := (frameSection_eq_zero_iff hα (hN z hzN).1.2.2.2.2).1
    (hev.self_of_nhds.symm.trans h0)
  rw [zeroSign_eq_sign_det hα (hN z hzN).2.2 (eventually_of_mem (hNo.mem_nhds hzN)
    fun y hy => (hN y hy).1) ((hX z hzN).1.add contMDiffAt_const) hev h1, cast_sign_ne_zero]
  intro h2
  refine hc ⟨φ z, ⟨z, ⟨hzN, ?_⟩, rfl⟩, ?_⟩
  · rw [← h2]
    simp [F, φ]
  · rw [← eq_neg_of_add_eq_zero_left h1]
    exact congrArg X ((chartAt ℂ z₀).left_inv (hN z hzN).2.2)

/-- Transverse zeros are isolated. -/
theorem eventually_ne_zero_of_zeroSign [IsManifold 𝓘(ℂ) ω D] (hα : Manifold3.IsContactForm o α)
    {U : Set D} (hU : IsOpen U)
    (hs : ∀ z ∈ U, IsSmoothSectionAt f s z ∧ GaugeAnalysis.formAt α (f z) (s z) = 0) (hz₀ : z₀ ∈ U)
    (h : s z₀ = 0 → zeroSign α f s z₀ ≠ 0) : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → s z ≠ 0 := by
  obtain ⟨v, v', hv⟩ := exists_frame hα (f := f) (z₀ := z₀) (by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    exact (hs z hz).1.contMDiffAt)
  obtain ⟨N, hN, hNo, hz₀N⟩ := eventually_nhds_iff.1 (hv.and ((hU.eventually_mem hz₀).and
    ((chartAt ℂ z₀).open_source.eventually_mem (mem_chart_source ℂ z₀))))
  obtain ⟨X, hX⟩ := exists_coordinates hα (fun z hz => (hN z hz).1) fun z hz => hs z (hN z hz).2.1
  have hzero : ∀ z ∈ N, s z = 0 ↔ X z = 0 := fun z hz => by
    rw [(hX z hz).2, frameSection_eq_zero_iff hα (hN z hz).1.2.2.2.2]
  by_cases h0 : X z₀ = 0
  · have h1 := h ((hzero z₀ hz₀N).2 h0)
    rw [zeroSign_eq_sign_det hα (mem_chart_source ℂ z₀) (eventually_of_mem (hNo.mem_nhds hz₀N)
      fun y hy => (hN y hy).1) (hX z₀ hz₀N).1 (eventually_of_mem (hNo.mem_nhds hz₀N)
        fun y hy => (hX y hy).2) h0, cast_sign_ne_zero] at h1
    have h2 := ((contDiffAt_comp_chart_symm (mem_chart_source ℂ z₀)
      (hX z₀ hz₀N).1).differentiableAt (by simp)).hasFDerivAt
    have h3 := eventually_nhdsWithin_iff.1 (h2.eventually_ne (c := 0)
      ⟨_, (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ h1).antilipschitz⟩)
    filter_upwards [((chartAt ℂ z₀).continuousAt (mem_chart_source ℂ z₀)).eventually h3,
      hNo.mem_nhds hz₀N] with z hz hzN hne
    rw [Ne, hzero z hzN]
    have h4 := hz fun h => hne ((chartAt ℂ z₀).injOn (hN z hzN).2.2 (mem_chart_source ℂ z₀) h)
    rwa [(chartAt ℂ z₀).left_inv (hN z hzN).2.2] at h4
  · filter_upwards [(hX z₀ hz₀N).1.continuousAt.eventually_ne h0, hNo.mem_nhds hz₀N] with z hz hzN _
    rwa [Ne, hzero z hzN]

/-- **A generic section**: a section of the contact planes along a map of an open set in a closed
surface, without zeros outside a compact set, can be changed in a compact set so that its zeros are
transverse and finite in number. -/
theorem exists_isTransverseSection [IsManifold 𝓘(ℂ) ω D] [CompactSpace D] [T2Space D]
    (hα : Manifold3.IsContactForm o α) {U K : Set D} (hU : IsOpen U)
    (hs : ∀ z ∈ U, IsSmoothSectionAt f s z ∧ GaugeAnalysis.formAt α (f z) (s z) = 0)
    (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ z ∈ U \ K, s z ≠ 0) :
    ∃ s₁ Z, IsTransverseSection α f U s₁ Z ∧ ∃ L ⊆ U, IsCompact L ∧ ∀ z ∉ L, s₁ z = s z := by
  classical
  choose! B hB hBU hBc C hCU hC a b ha hb h00 hgen using fun z (hz : z ∈ U) =>
    exists_frequently_zeroSign_ne_zero (f := f) hα hU (fun z hz => (hs z hz).1.contMDiffAt) hz
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun z => interior (B z)) fun z hz =>
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hB z (hKU hz)))
  have htU : ∀ x ∈ t, x ∈ U := fun x hx => hKU (htK x hx)
  let L : Set D := K ∪ ⋃ x ∈ t, C x
  have hL : IsCompact L := hK.union (t.isCompact_biUnion fun x hx => hC x (htU x hx))
  have hLU : L ⊆ U := union_subset hKU (iUnion₂_subset fun x hx => hCU x (htU x hx))
  let L₀ : Set D := L \ ⋃ x ∈ t, interior (B x)
  have hL₀ : IsCompact L₀ := hL.diff (isOpen_biUnion fun x _ => isOpen_interior)
  have key : ∀ t' ⊆ t, ∃ s' : D → EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ U, IsSmoothSectionAt f s' z ∧ GaugeAnalysis.formAt α (f z) (s' z) = 0) ∧
      (∀ z ∉ L, s' z = s z) ∧
      ∀ z ∈ L₀ ∪ ⋃ x ∈ t', B x, s' z = 0 → zeroSign α f s' z ≠ 0 := fun t' => by
    induction t' using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨s, hs, fun _ _ => rfl, fun z hz hz0 => absurd hz0 (h0 z ?_)⟩
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty] at hz
      exact ⟨hLU hz.1, fun h => hz.2 (hKt h)⟩
    | insert x t' hx ih =>
      intro ht
      obtain ⟨s', hs', hsL, hs0⟩ := ih fun y hy => ht (Finset.mem_insert_of_mem hy)
      have hxU := htU x (ht (Finset.mem_insert_self x t'))
      have hG : IsCompact (L₀ ∪ ⋃ y ∈ t', B y) := hL₀.union (t'.isCompact_biUnion fun y hy =>
        hBc y (htU y (ht (Finset.mem_insert_of_mem hy))))
      have hGU : L₀ ∪ ⋃ y ∈ t', B y ⊆ U := union_subset (sdiff_subset.trans hLU)
        (iUnion₂_subset fun y hy => hBU y (htU y (ht (Finset.mem_insert_of_mem hy))))
      have hop := hG.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
        (P := fun c z => s' z + frameSection (a x) (b x) (fun _ => c) z = 0 →
          zeroSign α f (fun z => s' z + frameSection (a x) (b x) (fun _ => c) z) z ≠ 0)
        fun z hz => eventually_zeroSign_ne_zero hα hU hs' (ha x hxU) (hb x hxU) (hGU hz) (hs0 z hz)
      obtain ⟨c, hcB, hcG⟩ := ((hgen x hxU s' hs').and_eventually hop).exists
      refine ⟨fun z => s' z + frameSection (a x) (b x) (fun _ => c) z, fun z hz => ?_,
        fun z hz => ?_, fun z hz => ?_⟩
      · have h1 : IsSmoothSectionAt f (frameSection (a x) (b x) fun _ => c) z :=
          isSmoothSectionAt_frameSection (ha x hxU z hz).1 (hb x hxU z hz).1 contMDiffAt_const
        have h2 := isSmoothSectionAt_frameSection (hs' z hz).1 h1
          (contMDiffAt_const (c := 1 + Complex.I))
        refine ⟨h2.congr (.of_forall fun y => by simp [frameSection]), ?_⟩
        rw [map_add, (hs' z hz).2, formAt_frameSection (ha x hxU z hz).2 (hb x hxU z hz).2,
          add_zero]
      · have h1 := h00 x hxU z fun h => hz (.inr (mem_biUnion (ht (Finset.mem_insert_self x t')) h))
        simp [frameSection, h1.1, h1.2, hsL z hz]
      · rw [Finset.set_biUnion_insert] at hz
        rcases hz with h | h | h
        exacts [hcG z (.inl h), hcB z h, hcG z (.inr h)]
  obtain ⟨s₁, hs₁, hsL, hs0⟩ := key t subset_rfl
  have hLt : L ⊆ L₀ ∪ ⋃ x ∈ t, B x := fun z hz => by
    by_cases h : z ∈ ⋃ x ∈ t, interior (B x)
    · exact .inr (iUnion₂_mono (fun x _ => interior_subset) h)
    · exact .inl ⟨hz, h⟩
  have hzL : ∀ z ∈ U, s₁ z = 0 → z ∈ L := fun z hz hz0 => by
    by_contra h
    exact h0 z ⟨hz, fun h1 => h (.inl h1)⟩ ((hsL z h).symm.trans hz0)
  obtain ⟨Y, -, hY⟩ := hL.elim_nhds_subcover (fun z => {y | y ≠ z → s₁ y ≠ 0}) fun z hz =>
    eventually_ne_zero_of_zeroSign hα hU hs₁ (hLU hz) (hs0 z (hLt hz))
  refine ⟨s₁, Y.filter fun z => z ∈ U ∧ s₁ z = 0, ⟨fun z hz => (hs₁ z hz).1,
    fun z hz => (hs₁ z hz).2, fun z => ?_, fun z hz => ?_⟩, L, hLU, hL, hsL⟩
  · rw [Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨hz, hz0⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hY (hzL z hz hz0))
    by_contra h
    exact hzy (fun e => h (e ▸ hy)) hz0
  · obtain ⟨-, hz, hz0⟩ := Finset.mem_filter.1 hz
    exact hs0 z (hLt (hzL z hz hz0)) hz0

end EmbeddedContact
