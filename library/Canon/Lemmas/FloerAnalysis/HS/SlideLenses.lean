/-
The lenses of the first two model families of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.LensClasses
import Canon.Lemmas.FloerAnalysis.HS.SlidePantsClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# The lenses of a handleslide

In the model of a slide the second and third family meet in lenses.  On the pants the inside of a
circle of the second family outside that of the same index of the third has its first corner
above the axis when the centre of the latter is further right.  In a band the part between the core
and the graph of a multiple of the sine over a half period has its first corner where the sine
rises in positive coordinates.

## Main results

* `FloerAnalysis.HS.SlideModel.exists_isLens_pants`: the lenses on the pants.
* `FloerAnalysis.HS.SlideModel.exists_isLens_band`: the lenses in the bands.
-/

open Set Filter Topology Metric Manifold3 HeegaardFloer Function Complex
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FloerAnalysis.HS

/-- The derivative of a form in the two coordinate directions. -/
theorem fderiv_roundForm (a b : ℝ) (z : ℂ) :
    ContDiff ℝ ∞ (roundForm a b) ∧ fderiv ℝ (roundForm a b) z 1 = 2 * z.re - a - b ∧
      fderiv ℝ (roundForm a b) z I = 2 * z.im := by
  have he : roundForm a b = fun z => (z.re - a) * (z.re - b) + z.im ^ 2 :=
    funext fun z => roundForm_eq a b z
  have hre := Complex.reCLM.hasFDerivAt (x := z)
  have him := Complex.imCLM.hasFDerivAt (x := z)
  have hd := (((hre.sub_const a).mul (hre.sub_const b)).add (him.pow 2))
  rw [he]
  refine ⟨((Complex.reCLM.contDiff.sub contDiff_const).mul
    (Complex.reCLM.contDiff.sub contDiff_const)).add (Complex.imCLM.contDiff.pow 2), ?_, ?_⟩
  · erw [hd.fderiv]; simp; ring
  · erw [hd.fderiv]; simp

open Classical in
/-- A quarter at a crossing of the core of a band and a multiple of the sine. -/
theorem isCornerQuarter_band {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t = 0 ∨ t = π) {e : ℝ}
    (he : e = 1 ∨ e = -1) (hpos : 0 < e * Real.cos t ↔ IsPositiveAt G 0) {A B R : Set S}
    (hnear : ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℝ), (G q ∈ A ↔ q.2 = 0) ∧
      (G q ∈ B ↔ q.2 = r * Real.sin q.1) ∧ (G q ∈ R ↔ 0 < q.2 ∧ q.2 < r * Real.sin q.1)) :
    IsCornerQuarter A B R (G (t, 0)) (if e = 1 then 0 else 3) := by
  set L : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap with hL
  set φ : ℂ → S := G ∘ L
  set U : Set ℂ := {w | |w.re - t| < π / 2 ∧ |w.im| < 1}
  have hU : IsOpen U :=
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  set z : ℂ := (t : ℂ) with hz
  have hzU : z ∈ U := by
    constructor <;> simp [hz, Real.pi_pos]
  have hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ := hG.contMDiff.comp L.contMDiff
  have hLz : L z = (t, 0) := by simp [hL, hz]
  have hφz : φ z = G (t, 0) := by simp [φ, hLz]
  have hdu : HasFDerivAt (fun w : ℂ => -w.im) (-Complex.imCLM) z := Complex.imCLM.hasFDerivAt.neg
  have hdv : HasFDerivAt (fun w : ℂ => r * Real.sin w.re - w.im)
      (r • (Real.cos z.re • Complex.reCLM) - Complex.imCLM) z :=
    (((Real.hasDerivAt_sin z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).const_mul r).sub
      Complex.imCLM.hasFDerivAt
  rw [← hφz]
  refine exists_lensCorner hU hφ.contMDiffOn (fun w hw w' hw' e' => ?_) hzU
    (u := fun w => -w.im) (v := fun w => r * Real.sin w.re - w.im) Complex.imCLM.contDiff.neg
    ((contDiff_const.mul (Real.contDiff_sin.comp Complex.reCLM.contDiff)).sub
      Complex.imCLM.contDiff) (by simp [hz]) (by rcases ht with rfl | rfl <;> simp [hz]) he rfl ?_ ?_
  · obtain ⟨h2, k, hk⟩ := hG.injective (L w) (L w') (by simpa [hL] using hw.2)
      (by simpa [hL] using hw'.2) e'
    simp only [hL, ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_apply] at h2 hk
    have hk0 : k = 0 := by
      have a := abs_lt.1 hw.1
      have b := abs_lt.1 hw'.1
      have hd : |w.re - w'.re| < 2 * π := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [hk, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at hd
      have h4 : |(k : ℝ)| < 1 :=
        lt_of_mul_lt_mul_right (by linarith) (by positivity : (0 : ℝ) ≤ 2 * π)
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    refine Complex.ext ?_ h2
    simpa [hk0, sub_eq_zero] using hk
  · obtain ⟨m, hm, hme⟩ := exists_pos_det_chartAt_comp (hφ.mdifferentiableAt (by simp))
      (mem_chart_source ℂ (φ z))
    have hc := ((contDiffAt_chart_band hG (x₀ := φ z) (p := L z)
      (mem_chart_source ℂ (φ z))).differentiableAt one_ne_zero).hasFDerivAt.comp z L.hasFDerivAt
    have harea : (fderiv ℝ (chartAt ℂ (φ z) ∘ φ) z).det = bandArea G (G (t, 0)) (t, 0) := by
      rw [show chartAt ℂ (φ z) ∘ φ = (fun q => chartAt ℂ (φ z) (G q)) ∘ L from rfl, hc.fderiv,
        ModelDisk.clm_det, bandArea, hφz, hLz]
      simp [hL, ModelDisk.clmHol, ModelDisk.clmAnti, signedArea, normSq_apply]
      ring
    have hne0 : bandArea G (G (t, 0)) (t, 0) ≠ 0 := by
      have e : fderiv ℝ (fun q => chartAt ℂ (G (t, 0)) (G q)) (t, 0) = bandDeriv G (t, 0) := by
        rw [bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
        simp [mfld_simps, Function.comp_def]
        rfl
      rw [bandArea, e]
      exact signedArea_unit_ne_zero (hG.bandDeriv_injective (by simp))
    have hiff : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : ℂ →L[ℝ] ℂ).det ↔ IsPositiveAt G 0 := by
      rw [← hG.bandArea_pos_iff (p := (t, 0)) (by simp), ← harea, hme, mul_pos_iff_of_pos_left hm]
    have hne : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : ℂ →L[ℝ] ℂ).det ≠ 0 := fun hd => by
      rw [hd, mul_zero, harea] at hme
      exact hne0 hme
    simp only [hdu.fderiv, hdv.fderiv]
    simp [hz]
    set d := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : ℂ →L[ℝ] ℂ).det
    have hpe : 0 < d * (e * Real.cos t) := by
      rcases lt_or_gt_of_ne hne with hd | hd
      · have h' : ¬ 0 < e * Real.cos t := fun hc => hd.not_gt (hiff.2 (hpos.1 hc))
        refine mul_pos_of_neg_of_neg hd (lt_of_le_of_ne (not_lt.1 h') ?_)
        rcases ht with rfl | rfl <;> rcases he with rfl | rfl <;> simp
      · exact mul_pos hd (hpos.2 (hiff.1 hd))
    nlinarith [mul_pos hr hpe]
  · filter_upwards [(hLz ▸ L.continuous.continuousAt :
      Tendsto L (𝓝 z) (𝓝 (t, 0))).eventually hnear] with w hw
    obtain ⟨ha, hb, hc⟩ := hw
    simp only [hL, ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_apply] at ha hb hc
    refine ⟨ha.trans neg_eq_zero.symm, hb.trans (eq_comm.trans sub_eq_zero.symm), hc.trans ?_⟩
    simp only [neg_lt_zero, sub_pos]

namespace SlideModel

variable {M : MultiDiagram 4} (h : SlideModel M)

/-- Near a point of one circle of a family the others are absent. -/
theorem eventually_mem_iUnion_iff {X : Type*} [TopologicalSpace X] {a : Fin 4} {c : Fin M.d}
    {φ : X → M.Surface} {z₀ : X}
    (hφ : ContinuousAt φ z₀) (hc : φ z₀ ∈ range (M.curve a c)) :
    ∀ᶠ z in 𝓝 z₀, φ z ∈ (⋃ j, range (M.curve a j)) ↔ φ z ∈ range (M.curve a c) := by
  have h : ∀ j, ∀ᶠ z in 𝓝 z₀, φ z ∈ range (M.curve a j) → j = c := fun j => by
    by_cases e : j = c
    · exact Eventually.of_forall fun _ _ => e
    · filter_upwards [hφ.eventually (((M.isCurveFamily_curve a).isClosed_range j).isOpen_compl.mem_nhds
        fun hj => disjoint_left.1 ((M.isCurveFamily_curve a).disjoint e) hj hc)] with z hz hz'
      exact absurd hz' hz
  filter_upwards [eventually_all.2 h] with z hz
  refine ⟨fun hm => ?_, fun hm => mem_iUnion.2 ⟨c, hm⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  exact hz j hj ▸ hj

/-- **A lens on the pants.** -/
theorem exists_isLens_pants (hfill : h.fill ⊆ h.window) {c : Fin M.d}
    (hc : c = h.kept ∨ c = h.slid)
    (horder : h.leftEnd 1 c + h.rightEnd 1 c < h.leftEnd 2 c + h.rightEnd 2 c)
    (htwo : (range (M.curve 1 c) ∩ range (M.curve 2 c)).ncard = 2) {z₀ : ℂ}
    (h₁ : h.form 1 c z₀ = 0) (h₂ : h.form 2 c z₀ = 0) (him : 0 < z₀.im) :
    ∃ R ⊆ h.chart '' h.window, ∃ bot, IsLens (modelPair M) c R (h.chart z₀) bot := by
  obtain ⟨ea, sa, -⟩ := h.circle_spec (Or.inl rfl) hc
  obtain ⟨eb, sb, -⟩ := h.circle_spec (Or.inr rfl) hc
  set P := {z | h.form 1 c z < 0 ∧ 0 < h.form 2 c z}
  set K := {z | h.form 1 c z ≤ 0 ∧ 0 ≤ h.form 2 c z}
  have hKfill : K ⊆ h.fill := by
    rintro z ⟨z1, z2⟩
    rcases hc with rfl | rfl
    · obtain ⟨e1, e2⟩ := h.kept_nested (Or.inl rfl) z1
      exact ⟨Or.inl e1.le, Or.inl e2.le, Or.inr z2⟩
    · refine ⟨Or.inr z1, Or.inr z2, Or.inl (not_lt.1 fun e => ?_)⟩
      exact absurd z1 (not_le.2 (h.kept_nested (Or.inl rfl) e.le).2)
  have hKw := hKfill.trans hfill
  have hPK : P ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  obtain ⟨hreg, hχ⟩ : h.chart '' P ∈ regions (range ∘ M.curve 1) (range ∘ M.curve 2) ∧
      AlgebraicTopology.eulerCharacteristic ↥(h.chart '' P) = 1 := by
    rcases hc with rfl | rfl
    · exact ⟨(h.kept_region hfill (Or.inl ⟨rfl, rfl⟩)).1,
        (h.kept_region hfill (Or.inl ⟨rfl, rfl⟩)).2.1⟩
    · exact ⟨(h.cap_region hfill).1, (h.cap_region hfill).2.1⟩
  have hcont := h.isDisc.contMDiffOn.continuousOn
  have hKc : IsCompact K := h.isCompact_fill.of_isClosed_subset
    ((isClosed_le (h.continuous_form 1 c) continuous_const).inter
      (isClosed_le continuous_const (h.continuous_form 2 c))) hKfill
  have hclosure : closure (h.chart '' P) ⊆
      h.chart '' P ∪ (range (M.curve 1 c) ∪ range (M.curve 2 c)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono hPK)
      (hKc.image_of_continuousOn (hcont.mono (hKw.trans h.window_subset))).isClosed hx
    rcases hz.1.lt_or_eq with z1 | z1
    swap
    · exact Or.inr (Or.inl (ea.symm ▸ mem_image_of_mem _ z1))
    rcases hz.2.lt_or_eq with z2 | z2
    · exact Or.inl (mem_image_of_mem _ ⟨z1, z2⟩)
    · exact Or.inr (Or.inr (eb.symm ▸ mem_image_of_mem _ z2.symm))
  have hmem : ∀ z, h.form 1 c z = 0 → h.form 2 c z = 0 →
      z ∈ h.window ∧ h.chart z ∈ range (M.curve 1 c) ∩ range (M.curve 2 c) := fun z z1 z2 =>
    ⟨sa z1, ea.symm ▸ mem_image_of_mem _ z1, eb.symm ▸ mem_image_of_mem _ z2⟩
  have hcorner : ∀ z, h.form 1 c z = 0 → h.form 2 c z = 0 → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      0 < e * z.im → IsCornerQuarter (circleSet (M.curve 1)) (circleSet (M.curve 2))
        (h.chart '' P) (h.chart z) (if e = 1 then 0 else 3) := by
    intro z z1 z2 e he hez
    obtain ⟨hzw, hzm⟩ := hmem z z1 z2
    obtain ⟨hu, hu1, huI⟩ := fderiv_roundForm (h.leftEnd 1 c) (h.rightEnd 1 c) z
    obtain ⟨hv, hv1, hvI⟩ := fderiv_roundForm (h.leftEnd 2 c) (h.rightEnd 2 c) z
    have hcz : ContinuousAt h.chart z :=
      hcont.continuousAt (h.isDisc.isOpen.mem_nhds (h.window_subset hzw))
    refine exists_lensCorner h.isDisc.isOpen h.isDisc.contMDiffOn h.isDisc.injOn
      (h.window_subset hzw) (u := h.form 1 c) (v := h.form 2 c) hu hv z1 z2 he rfl ?_ ?_
    · have hdet := h.isDisc.det_pos z (h.window_subset hzw)
      simp only [form, hu1, huI, hv1, hvI]
      nlinarith [mul_pos (mul_pos hdet hez)
        (show (0 : ℝ) < h.leftEnd 2 c + h.rightEnd 2 c - (h.leftEnd 1 c + h.rightEnd 1 c) by
          linarith)]
    · filter_upwards [h.isOpen_window.mem_nhds hzw, eventually_mem_iUnion_iff hcz hzm.1,
        eventually_mem_iUnion_iff hcz hzm.2] with w hw ha hb
      have hcirc : ∀ {S : Set ℂ}, S ⊆ h.window → (h.chart w ∈ h.chart '' S ↔ w ∈ S) := fun hS =>
        ⟨fun ⟨w', hw', he'⟩ => h.isDisc.injOn (h.window_subset (hS hw')) (h.window_subset hw) he'
          ▸ hw', mem_image_of_mem _⟩
      refine ⟨ha.trans ?_, hb.trans ?_, hcirc (hPK.trans hKw)⟩
      · rw [ea, hcirc sa]
        rfl
      · rw [eb, hcirc sb]
        rfl
  have hconj : ∀ a, h.form a c (conj z₀) = h.form a c z₀ := fun a => by
    simp [form, roundForm_eq]
  have hne : h.chart z₀ ≠ h.chart (conj z₀) := fun e => by
    have := congrArg Complex.im (h.isDisc.injOn (h.window_subset (hmem _ h₁ h₂).1)
      (h.window_subset (hmem _ ((hconj 1).trans h₁) ((hconj 2).trans h₂)).1) e)
    simp only [Complex.conj_im] at this
    linarith
  refine ⟨h.chart '' P, image_mono (hPK.trans hKw), h.chart (conj z₀), hreg, hχ, hclosure, ?_,
    hne, by simpa using hcorner z₀ h₁ h₂ 1 (Or.inl rfl) (by linarith), ?_⟩
  · refine ((eq_of_subset_of_ncard_le ?_ (by rw [ncard_pair hne]; exact htwo.le)
      (finite_of_ncard_ne_zero (by rw [show _ = (2 : ℕ) from htwo]; norm_num)))).symm
    rintro _ (rfl | rfl)
    exacts [(hmem _ h₁ h₂).2, (hmem _ ((hconj 1).trans h₁) ((hconj 2).trans h₂)).2]
  · have h' := hcorner (conj z₀) ((hconj 1).trans h₁) ((hconj 2).trans h₂) (-1) (Or.inr rfl)
      (by simp only [Complex.conj_im]; linarith)
    rwa [if_neg (by norm_num)] at h'

open Classical in
/-- **A lens in a band.** -/
theorem exists_isLens_band (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid})
    (hG : IsBand (h.band l)) {r : ℝ} (hr : 0 < r) (h0 : ∀ t, h.height l 0 t = 0)
    (h1 : ∀ t, h.height l 1 t = r * Real.sin t)
    (htwo : (range (M.curve 1 l.1) ∩ range (M.curve 2 l.1)).ncard = 2) :
    ∃ R ⊆ h.band l '' bandStrip, ∃ bot, IsLens (modelPair M) l.1 R
      (h.band l (if IsPositiveAt (h.band l) 0 then 0 else π, 0)) bot := by
  have hπ := Real.pi_pos
  set G := h.band l with hGdef
  set P := {q : ℝ × ℝ | q.1 ∈ Ioo 0 π ∧ 0 < q.2 ∧ q.2 < r * Real.sin q.1}
  set K : Set (ℝ × ℝ) := (Icc 0 π ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∩
    {q | 0 ≤ q.2 ∧ q.2 ≤ r * Real.sin q.1}
  set O : Set (ℝ × ℝ) := Ioo (π / 2 - π) (π / 2 + π) ×ˢ Ioo (-1 : ℝ) 1
  have hbound : ∀ t, |r * Real.sin t| < 1 / 2 := fun t => h1 t ▸ h.abs_height l 1 t
  -- the graphs in the band
  have hgr : ∀ (k : Fin 3) (q : ℝ × ℝ), q ∈ bandStrip →
      (G q ∈ range (M.curve k.succ l.1) ↔ q.2 = h.height l k q.1) := by
    intro k q hq
    rw [h.range_graph]
    refine ⟨fun ⟨t, ht⟩ => ?_, fun e => ⟨q.1, by
      show G (q.1, h.height l k q.1) = G q
      rw [← e]⟩⟩
    obtain ⟨e1, e2⟩ := h.isBandSystem.apply_eq_of_apply_eq (h.periodic_height l k) (p := q)
      (q := (t, h.height l k t)) hq ⟨mem_univ _, h.height_mem l k t⟩ ht.symm
    exact e2.trans e1.symm
  have hA : ∀ q ∈ bandStrip, G q ∈ range (M.curve 1 l.1) ↔ q.2 = 0 := fun q hq => by
    rw [← h0 q.1]; exact hgr 0 q hq
  have hB : ∀ q ∈ bandStrip, G q ∈ range (M.curve 2 l.1) ↔ q.2 = r * Real.sin q.1 := fun q hq => by
    rw [← h1 q.1]; exact hgr 1 q hq
  have hKs : ∀ q ∈ K, q ∈ bandStrip := fun q hq =>
    ⟨mem_univ _, by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩
  have hKR : ∀ q ∈ K, q ∉ P → G q ∈ range (M.curve 1 l.1) ∪ range (M.curve 2 l.1) := by
    intro q hq hqP
    rcases hq.2.1.lt_or_eq with y1 | y1
    swap
    · exact Or.inl ((hA q (hKs q hq)).2 y1.symm)
    rcases hq.2.2.lt_or_eq with y2 | y2
    swap
    · exact Or.inr ((hB q (hKs q hq)).2 y2)
    have hs : 0 < Real.sin q.1 := pos_of_mul_pos_right (y1.trans y2) hr.le
    refine absurd ⟨⟨hq.1.1.1.lt_of_ne fun e => ?_, hq.1.1.2.lt_of_ne fun e => ?_⟩, y1, y2⟩ hqP
    · rw [← e, Real.sin_zero] at hs; exact lt_irrefl _ hs
    · rw [e, Real.sin_pi] at hs; exact lt_irrefl _ hs
  have hPK : P ⊆ K := fun q hq => ⟨⟨Ioo_subset_Icc_self hq.1, by linarith [hq.2.1],
    by linarith [hq.2.2, (abs_lt.1 (hbound q.1)).2]⟩, hq.2.1.le, hq.2.2.le⟩
  have hKO : K ⊆ O := fun q hq =>
    ⟨⟨by linarith [hq.1.1.1], by linarith [hq.1.1.2]⟩, (hKs q hq).2⟩
  have hOs : O ⊆ bandStrip := fun q hq => ⟨mem_univ _, hq.2⟩
  have hinj : ∀ q q' : ℝ × ℝ, |q.2| < 1 → |q'.2| < 1 → |q.1 - q'.1| < 2 * π → G q = G q' →
      q = q' := by
    intro q q' hq hq' hd e
    obtain ⟨h2, k, hk⟩ := hG.injective q q' hq hq' e
    have hk0 : k = 0 := by
      rw [hk, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)] at hd
      have h4 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) (by positivity : 0 ≤ 2 * π)
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    refine Prod.ext ?_ h2
    simpa [hk0, sub_eq_zero] using hk
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd (by fun_prop)))
  obtain ⟨hconn, hχ⟩ := euler_between (f := fun _ => (0 : ℝ)) (g := fun t => r * Real.sin t)
    continuous_const (by fun_prop) hπ
    fun t ht => mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  obtain ⟨hreg, hχ'⟩ := mem_regions_image (a := range ∘ M.curve 1) (b := range ∘ M.curve 2)
    (h.isBandSystem.continuous l).continuousOn
    (fun q hq q' hq' e => hinj q q' (abs_lt.2 hq.2) (abs_lt.2 hq'.2)
      (abs_lt.2 ⟨by linarith [hq.1.1, hq'.1.2], by linarith [hq.1.2, hq'.1.1]⟩) e)
    (fun U hU hUO => h.isBandSystem.isOpen_image l U hU (hUO.trans hOs))
    (R := P) ((isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))))
    ⟨(π / 2, r / 2), ⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
      by simp only [Real.sin_pi_div_two]; linarith⟩
    hconn (K := K) hK hPK hKO
    (fun q hq => by
      have hqs := hKs q (hPK hq)
      rintro (hm | hm) <;> obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      · obtain rfl := h.eq_of_mem_band (Or.inl rfl) hc (mem_image_of_mem _ hqs)
        exact hq.2.1.ne' ((hA q hqs).1 hc)
      · obtain rfl := h.eq_of_mem_band (Or.inr rfl) hc (mem_image_of_mem _ hqs)
        exact hq.2.2.ne ((hB q hqs).1 hc))
    fun q hq hqP hoff => (hKR q hq hqP).elim (fun e => hoff (Or.inl (mem_iUnion.2 ⟨_, e⟩)))
      fun e => hoff (Or.inr (mem_iUnion.2 ⟨_, e⟩))
  have hclosure : closure (G '' P) ⊆ G '' P ∪ (range (M.curve 1 l.1) ∪ range (M.curve 2 l.1)) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := closure_minimal (image_mono hPK)
      (hK.image_of_continuousOn (h.isBandSystem.continuous l).continuousOn).isClosed hx
    by_cases hqP : q ∈ P
    · exact Or.inl (mem_image_of_mem _ hqP)
    · exact Or.inr (hKR q hq hqP)
  have hmem : ∀ t, t = 0 ∨ t = π → G (t, 0) ∈ range (M.curve 1 l.1) ∩ range (M.curve 2 l.1) :=
    fun t ht => ⟨(hA _ ⟨mem_univ _, by norm_num⟩).2 rfl,
      (hB _ ⟨mem_univ _, by norm_num⟩).2 (by rcases ht with rfl | rfl <;> simp)⟩
  have hcorner : ∀ t, t = 0 ∨ t = π → ∀ e : ℝ, (e = 1 ∨ e = -1) →
      (0 < e * Real.cos t ↔ IsPositiveAt G 0) →
      IsCornerQuarter (circleSet (M.curve 1)) (circleSet (M.curve 2)) (G '' P) (G (t, 0))
        (if e = 1 then 0 else 3) := by
    intro t ht e he hpos
    have ht' : t ∈ Icc 0 π := by rcases ht with rfl | rfl <;> constructor <;> linarith
    have hA0 := (hmem t ht).1
    have hB0 := (hmem t ht).2
    have hGc : ContinuousAt G (t, 0) := hG.contMDiff.continuous.continuousAt
    refine isCornerQuarter_band hG hr ht he hpos ?_
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show (t, (0 : ℝ)) ∈ Ioo (t - π / 2) (t + π / 2) ×ˢ Ioo (-1 : ℝ) 1 from
          ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩),
      eventually_mem_iUnion_iff hGc hA0, eventually_mem_iUnion_iff hGc hB0] with q hq ha hb
    refine ⟨ha.trans (hA q ⟨mem_univ _, hq.2⟩), hb.trans (hB q ⟨mem_univ _, hq.2⟩), ?_, ?_⟩
    · rintro ⟨q', hq', e'⟩
      obtain rfl := hinj q' q (abs_lt.2 (hKs q' (hPK hq')).2) (abs_lt.2 hq.2)
        (abs_lt.2 ⟨by linarith [hq'.1.1, hq.1.2, ht'.2], by linarith [hq'.1.2, hq.1.1, ht'.1]⟩) e'
      exact hq'.2
    · rintro ⟨hy, hv⟩
      have hs : 0 < Real.sin q.1 :=
        pos_of_mul_pos_right (show 0 < r * Real.sin q.1 by linarith) hr.le
      refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, hy, hv⟩ <;> by_contra hc
      · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc)
          (by linarith [hq.1.1, ht'.1] : -π ≤ q.1)]
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := q.1 - π)
          (by linarith [not_lt.1 hc]) (by linarith [hq.1.2, ht'.2])
        rw [Real.sin_sub_pi] at this
        linarith
  have hne : ∀ t t', (t = 0 ∨ t = π) → (t' = 0 ∨ t' = π) → t ≠ t' → G (t, 0) ≠ G (t', 0) := by
    intro t t' ht ht' hne e
    refine hne (congrArg Prod.fst (hinj (t, 0) (t', 0) (by simp) (by simp) ?_ e))
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
      exact abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩
  set t₁ := if IsPositiveAt G 0 then 0 else π with ht₁
  set t₂ := if IsPositiveAt G 0 then π else 0 with ht₂
  have h₁ : t₁ = 0 ∨ t₁ = π := by rw [ht₁]; split_ifs <;> simp
  have h₂ : t₂ = 0 ∨ t₂ = π := by rw [ht₂]; split_ifs <;> simp
  have hne' := hne t₁ t₂ h₁ h₂ (by rw [ht₁, ht₂]; split_ifs <;> simp [hπ.ne, hπ.ne'])
  refine ⟨G '' P, image_mono fun q hq => hKs q (hPK hq), G (t₂, 0), hreg, hχ'.trans hχ, hclosure,
    ?_, hne', ?_, ?_⟩
  · refine ((eq_of_subset_of_ncard_le ?_ (by rw [ncard_pair hne']; exact htwo.le)
      (finite_of_ncard_ne_zero (by rw [show _ = (2 : ℕ) from htwo]; norm_num)))).symm
    rintro _ (rfl | rfl)
    exacts [hmem _ h₁, hmem _ h₂]
  · have := hcorner t₁ h₁ 1 (Or.inl rfl) (by rw [ht₁]; split_ifs with hp <;> simp [hp])
    simpa using this
  · have := hcorner t₂ h₂ (-1) (Or.inr rfl) (by rw [ht₂]; split_ifs with hp <;> simp [hp])
    rwa [if_neg (by norm_num)] at this

end SlideModel

end FloerAnalysis.HS

end
