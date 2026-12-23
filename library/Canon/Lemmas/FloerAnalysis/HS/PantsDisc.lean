/-
The normal form of the pair of pants as an orientation preserving disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Complex.OperatorNorm
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc.Basic

/-!
# The pants of a handleslide as a disc

The round pair of pants is connected, so its chart has a Jacobian determinant of one sign near it,
and complex conjugation, which preserves every circle with real centre, makes the sign positive.

## Main results

* `FloerAnalysis.HS.isPreconnected_pants`: the round pants are connected.
* `FloerAnalysis.HS.exists_pantsDisc`: the chart of a handleslide as a disc in normal form.
-/

noncomputable section

open Set Filter Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.HS

/-- The round pair of pants is connected: its two halves are images of rectangles. -/
theorem isPreconnected_pants (p : PantsShape) : IsPreconnected p.pants := by
  set G : ℝ → ℝ → ℝ → ℝ := fun a b u => Real.sqrt (max 0 (-((u - a) * (u - b)))) with hG
  set g : ℝ → ℝ := fun u => max (G p.oldLeft p.oldRight u) (G p.keptLeft p.keptRight u)
  set h : ℝ → ℝ := G p.outLeft p.outRight
  have hGc : ∀ a b, Continuous (G a b) := fun a b => by simp only [hG]; fun_prop
  have hout : ∀ {a b u v : ℝ}, 0 ≤ v →
      (0 ≤ (u - a) * (u - b) + v ^ 2 ↔ G a b u ≤ v) := by
    intro a b u v hv
    simp only [hG]
    rw [Real.sqrt_le_left hv, max_le_iff]
    exact ⟨fun h => ⟨sq_nonneg v, neg_le_iff_add_nonneg'.2 h⟩, fun h => neg_le_iff_add_nonneg'.1
        h.2⟩
  have hin : ∀ {u v : ℝ}, 0 ≤ v → p.outLeft ≤ u → u ≤ p.outRight →
      ((u - p.outLeft) * (u - p.outRight) + v ^ 2 ≤ 0 ↔ v ≤ h u) := by
    intro u v hv h1 h2
    have h3 : 0 ≤ -((u - p.outLeft) * (u - p.outRight)) := by nlinarith
    simp only [h, hG]
    rw [max_eq_right h3, Real.le_sqrt hv h3]
    constructor <;> intro h <;> linarith
  have hgh : ∀ u, p.outLeft ≤ u → u ≤ p.outRight → g u ≤ h u := by
    intro u h1 h2
    have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt
    have := p.kept_lt; have := p.keptRight_lt
    have key : ∀ a b, p.outLeft ≤ a → p.outLeft ≤ b → a ≤ p.outRight → b ≤ p.outRight →
        G a b u ≤ h u := by
      intro a b ha hb ha' hb'
      simp only [h, hG]
      refine Real.sqrt_le_sqrt (max_le_max le_rfl (neg_le_neg ?_))
      refine le_of_mul_le_mul_left ?_ (show 0 < p.outRight - p.outLeft by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)),
        mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (sub_nonneg.2 ha') (sub_nonneg.2 hb'))]
    exact max_le (key _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      (key _ _ (by linarith) (by linarith) (by linarith) this.le)
  set T : Set (ℝ × ℝ) := Icc p.outLeft p.outRight ×ˢ Icc (0 : ℝ) 1
  set Φ : ℝ → ℝ × ℝ → ℂ := fun σ w =>
    (w.1 : ℂ) + ((σ * ((1 - w.2) * g w.1 + w.2 * h w.1) : ℝ) : ℂ) * Complex.I with hΦ
  have hΦc : ∀ σ, Continuous (Φ σ) := fun σ => by
    have h1 : Continuous g := (hGc _ _).max (hGc _ _)
    have h2 : Continuous h := hGc _ _
    simp only [hΦ]
    fun_prop
  have hre : ∀ σ w, (Φ σ w).re = w.1 := fun σ w => by simp [hΦ]
  have him : ∀ σ w, (Φ σ w).im = σ * ((1 - w.2) * g w.1 + w.2 * h w.1) := fun σ w => by
    simp [hΦ]
  have heq : p.pants = Φ 1 '' T ∪ Φ (-1) '' T := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨h0, h1, h2⟩
      rw [roundForm_eq] at h0 h1 h2
      have hu : p.outLeft ≤ z.re ∧ z.re ≤ p.outRight := by
        have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt
        have := p.kept_lt; have := p.keptRight_lt
        constructor <;> nlinarith [sq_nonneg z.im]
      have hv : g z.re ≤ |z.im| ∧ |z.im| ≤ h z.re := by
        refine ⟨max_le ((hout (abs_nonneg _)).1 ?_) ((hout (abs_nonneg _)).1 ?_),
          (hin (abs_nonneg _) hu.1 hu.2).1 ?_⟩ <;> rw [sq_abs] <;> assumption
      obtain ⟨s, hs, hsv⟩ : ∃ s ∈ Icc (0 : ℝ) 1, (1 - s) * g z.re + s * h z.re = |z.im| := by
        rcases eq_or_lt_of_le (hgh z.re hu.1 hu.2) with he | hlt
        · exact ⟨0, left_mem_Icc.2 zero_le_one, by linarith [hv.1, hv.2]⟩
        · refine ⟨(|z.im| - g z.re) / (h z.re - g z.re), ⟨?_, ?_⟩, ?_⟩
          · exact div_nonneg (sub_nonneg.2 hv.1) (sub_nonneg.2 hlt.le)
          · exact (div_le_one (sub_pos.2 hlt)).2 (sub_le_sub hv.2 le_rfl)
          · have : h z.re - g z.re ≠ 0 := (sub_pos.2 hlt).ne'
            field_simp
            ring
      rcases le_total 0 z.im with h' | h'
      · refine Or.inl ⟨(z.re, s), ⟨hu, hs⟩, Complex.ext (hre _ _) ?_⟩
        rw [him, hsv, one_mul, abs_of_nonneg h']
      · refine Or.inr ⟨(z.re, s), ⟨hu, hs⟩, Complex.ext (hre _ _) ?_⟩
        rw [him, hsv, abs_of_nonpos h']
        ring
    · have key : ∀ σ : ℝ, σ ^ 2 = 1 → Φ σ '' T ⊆ p.pants := by
        rintro σ hσ _ ⟨⟨u, s⟩, ⟨⟨hu1, hu2⟩, hs1, hs2⟩, rfl⟩
        have hgh' := hgh u hu1 hu2
        have hg0 : 0 ≤ g u := le_max_of_le_left (Real.sqrt_nonneg _)
        have hv1 : g u ≤ (1 - s) * g u + s * h u := by nlinarith
        have hv2 : (1 - s) * g u + s * h u ≤ h u := by nlinarith
        have hv : 0 ≤ (1 - s) * g u + s * h u := hg0.trans hv1
        simp only [PantsShape.pants, roundPants, mem_ofPred_eq, roundForm_eq, hre, him, mul_pow, hσ,
          one_mul]
        exact ⟨(hin hv hu1 hu2).2 hv2, (hout hv).2 ((le_max_left _ _).trans hv1),
          (hout hv).2 ((le_max_right _ _).trans hv1)⟩
      exact union_subset (key 1 (by norm_num)) (key (-1) (by norm_num))
  rw [heq]
  have hT : IsPreconnected T := isPreconnected_Icc.prod isPreconnected_Icc
  have hg : g p.outLeft = 0 := by
    have := p.outLeft_lt; have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
    have hzero : ∀ a b, p.outLeft < a → p.outLeft < b → G a b p.outLeft = 0 := fun a b ha hb => by
      simp only [hG]
      rw [max_eq_left (by nlinarith), Real.sqrt_zero]
    show max _ _ = (0 : ℝ)
    rw [hzero _ _ (by linarith) (by linarith), hzero _ _ (by linarith) (by linarith), max_self]
  have h0 : ∀ σ, Φ σ (p.outLeft, 0) = p.outLeft := fun σ => by simp [hΦ, hg]
  have hmem : ((p.outLeft, 0) : ℝ × ℝ) ∈ T :=
    ⟨left_mem_Icc.2 (by linarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt,
      p.keptRight_lt]), left_mem_Icc.2 zero_le_one⟩
  exact (hT.image _ (hΦc 1).continuousOn).union (p.outLeft : ℂ) ⟨_, hmem, h0 1⟩ ⟨_, hmem, h0 (-1)⟩
    (hT.image _ (hΦc (-1)).continuousOn)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The sign of the Jacobian determinant of a map from the plane with injective derivatives is
locally constant. -/
theorem eventually_det_sign {Q : ℂ → S} {V : Set ℂ} (hV : IsOpen V)
    (hQ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q V)
    (hd : ∀ ζ ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q ζ)) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∀ᶠ z in 𝓝 z₀, (0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z : ℂ →L[ℝ] ℂ).det ↔
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z₀ : ℂ →L[ℝ] ℂ).det) := by
  set c := chartAt ℂ (Q z₀)
  set W : Set ℂ := V ∩ Q ⁻¹' c.source
  have hW : IsOpen W := hQ.continuousOn.isOpen_inter_preimage hV c.open_source
  have hg : ContDiffOn ℝ ∞ (c ∘ Q) W := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := Q z₀)).comp
      (hQ.mono inter_subset_left) fun z hz => hz.2
  have key : ∀ z ∈ W, ∃ m : ℝ, 0 < m ∧ (fderiv ℝ (c ∘ Q) z).det =
      m * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z : ℂ →L[ℝ] ℂ).det := by
    intro z hz
    have hQz : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z :=
      (hQ.contMDiffAt (hV.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hcz : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (Q z) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hz.2
    have h1 := mfderiv_comp z hcz hQz
    rw [mfderiv_eq_fderiv, mfderiv_chartAt_eq_tangentCoordChange hz.2] at h1
    set T : ℂ →L[ℝ] ℂ := tangentCoordChange 𝓘(ℝ, ℂ) (Q z) (Q z₀) (Q z)
    set a : ℂ := tangentCoordChange 𝓘(ℂ) (Q z) (Q z₀) (Q z) 1
    have hT : ∀ v, T v = v * a := fun v =>
      tangentCoordChange_eq_mul (by
        simp only [extChartAt_source, mem_inter_iff]
        exact ⟨mem_chart_source ℂ _, hz.2⟩) v
    have ha : a ≠ 0 := fun ha => by
      have h2 : tangentCoordChange 𝓘(ℝ, ℂ) (Q z₀) (Q z) (Q z) (T 1) = 1 := by
        rw [tangentCoordChange_comp ⟨⟨by simp, by simpa using hz.2⟩, by simp⟩,
          tangentCoordChange_self (by simp)]
      rw [hT, ha, mul_zero, map_zero] at h2
      exact zero_ne_one h2
    exact ⟨Complex.normSq a, Complex.normSq_pos.2 ha, by
      rw [h1, ← det_of_forall_eq_mul hT]; exact LinearMap.det_comp _ _⟩
  have hne : ∀ z ∈ W, (fderiv ℝ (c ∘ Q) z).det ≠ 0 := by
    intro z hz
    obtain ⟨m, hm, he⟩ := key z hz
    rw [he]
    refine mul_ne_zero hm.ne' fun h0 => ?_
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hd z hz.1 (hv.trans (map_zero _).symm))
  have hz₀W : z₀ ∈ W := ⟨hz₀, mem_chart_source ℂ (Q z₀)⟩
  have hcont : ContinuousAt (fun z => (fderiv ℝ (c ∘ Q) z).det) z₀ :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hW (by simp))).continuousAt (hW.mem_nhds hz₀W)
  obtain ⟨m₀, hm₀, he₀⟩ := key z₀ hz₀W
  rcases (hne z₀ hz₀W).lt_or_gt with h | h
  · filter_upwards [hcont.eventually (eventually_lt_nhds h), hW.mem_nhds hz₀W] with z hz hzW
    obtain ⟨m, hm, he⟩ := key z hzW
    constructor <;> intro h' <;> nlinarith
  · filter_upwards [hcont.eventually (eventually_gt_nhds h), hW.mem_nhds hz₀W] with z hz hzW
    obtain ⟨m, hm, he⟩ := key z hzW
    constructor <;> intro h' <;> nlinarith

/-- **The pants as a disc.**  The smooth chart of the pair of pants of a handleslide gives an
orientation preserving disc in normal form. -/
theorem exists_pantsDisc {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U)
    (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {A B C : Set S}
    (hABC : ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
      P '' Metric.sphere 1 (1 / 4)} : Set (Set S)) = {A, B, C}) :
    ∃ (p : PantsShape) (ψ : ℂ → S) (O : Set ℂ), BP.IsDisc ψ O ∧ p.pants ⊆ O ∧
      ψ '' p.pants = P '' Manifold3.discWithHoles 2 ∧
      ψ '' roundCircle p.outLeft p.outRight = C ∧
      ψ '' roundCircle p.oldLeft p.oldRight = B ∧
      ψ '' roundCircle p.keptLeft p.keptRight = A := by
  obtain ⟨V, Q, L, x', y', x, y, R, h1, h2, h3, h4, h5, hV, hKV, hQi, hQ, hQd, himg, hC, hB, hA⟩ :=
    exists_normal_pants hU hsub hinj hP hd hABC
  let p : PantsShape := ⟨L, x', y', x, y, R, h1, h2, h3, h4, h5⟩
  set D : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z : ℂ →L[ℝ] ℂ).det with hD
  have hne : ∀ z ∈ V, D z ≠ 0 := fun z hz h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (hQd z hz (hv.trans (map_zero _).symm))
  set Vp : Set ℂ := {z ∈ V | 0 < D z}
  set Vm : Set ℂ := {z ∈ V | D z < 0}
  have hopen : IsOpen Vp ∧ IsOpen Vm := by
    refine ⟨isOpen_iff_mem_nhds.2 fun z hz => ?_, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · filter_upwards [eventually_det_sign hV hQ hQd hz.1, hV.mem_nhds hz.1] with w hw hwV
      exact ⟨hwV, hw.2 hz.2⟩
    · filter_upwards [eventually_det_sign hV hQ hQd hz.1, hV.mem_nhds hz.1] with w hw hwV
      exact ⟨hwV, (hne w hwV).lt_or_gt.resolve_right fun h => not_lt.2 (hw.1 h).le hz.2⟩
  have hcases : p.pants ⊆ Vp ∨ p.pants ⊆ Vm :=
    (isPreconnected_pants p).subset_or_subset hopen.1 hopen.2
      (disjoint_left.2 fun z hz hz' => not_lt.2 hz.2.le hz'.2)
      fun z hz => (hne z (hKV hz)).lt_or_gt.symm.imp (fun h => ⟨hKV hz, h⟩) fun h => ⟨hKV hz, h⟩
  rcases hcases with hp | hm
  · exact ⟨p, Q, Vp, ⟨hopen.1, hQ.mono fun z hz => hz.1, hQi.mono fun z hz => hz.1,
      fun z hz => hz.2⟩, hp, himg, hC, hB, hA⟩
  · set σ : ℂ → ℂ := fun z => conj z
    have hσ : ∀ a b z, roundForm a b (σ z) = roundForm a b z := fun a b z => by
      simp [σ, roundForm]
    have himgσ : ∀ a b, σ '' roundCircle a b = roundCircle a b := fun a b =>
      image_setOf_eq (ψ := σ) (W := univ) (fun z _ => ⟨trivial, Complex.conj_conj z⟩)
        (fun _ _ => trivial) fun w _ => by rw [hσ]
    have hpσ : σ '' p.pants = p.pants :=
      image_setOf_eq (ψ := σ) (W := univ) (fun z _ => ⟨trivial, Complex.conj_conj z⟩)
        (fun _ _ => trivial) fun w _ => by
          change σ w ∈ p.pants ↔ w ∈ p.pants
          simp only [PantsShape.pants, roundPants, mem_ofPred_eq, hσ]
    have hlin : σ = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := rfl
    refine ⟨p, Q ∘ σ, σ ⁻¹' Vm, ⟨hopen.2.preimage Complex.continuous_conj, ?_, ?_, ?_⟩, ?_,
      by rw [image_comp, hpσ]; exact himg, by rw [image_comp, himgσ]; exact hC,
      by rw [image_comp, himgσ]; exact hB, by rw [image_comp, himgσ]; exact hA⟩
    · refine hQ.comp ?_ fun z hz => hz.1
      rw [hlin]
      exact (ContinuousLinearMap.contMDiff _).contMDiffOn
    · exact hQi.comp (fun a _ b _ h => RingHom.injective _ h) fun z hz => hz.1
    · intro z hz
      have hm1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q (σ z) :=
        (hQ.contMDiffAt (hV.mem_nhds hz.1)).mdifferentiableAt (by simp)
      have hm2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ z := by
        rw [hlin]; exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt
      rw [mfderiv_comp z hm1 hm2, mfderiv_eq_fderiv, hlin, ContinuousLinearMap.fderiv]
      have key : ∀ f : ℂ →ₗ[ℝ] ℂ, LinearMap.det f < 0 →
          0 < LinearMap.det (f ∘ₗ Complex.conjAe.toLinearMap) := fun f hf => by
        rw [LinearMap.det_comp, det_conjAe]
        linarith
      exact key _ hz.2
    · exact fun z hz => hm (hpσ.subset (mem_image_of_mem σ hz))

end FloerAnalysis.HS
