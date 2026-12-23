/-
An arc that leaves a plane and returns to it, in standard position.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Implant
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window

/-!
# Arches

Let a surface in space be a plane in some coordinates, and let an arc leave this plane and return to
it, transversally, over a line of the plane.  Then there are coordinates in which the surface is the
same plane and the arc is a parabola.  In them a tube about the arc may be compared with a small
handle.

## Main result

* `RefinedNotions.EmbeddedLocal.exists_isWindow_arch`: the coordinates, for the piece of the axis
  between two parallel planes which a surface forms in a window.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {e f : ℂ × ℝ → ℂ × ℝ} {a b : ℝ → ℝ}

/-- A smooth function with a zero is divisible by the distance from it. -/
theorem exists_eq_sub_mul (hb : ContDiff ℝ ∞ b) {u : ℝ} (hu : b u = 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ s, b s = (s - u) * k s := by
  have hf : ContDiff ℝ ∞ fun s => b (s + u) := hb.comp (contDiff_id.add contDiff_const)
  refine ⟨fun s => Hadamard.meanFDeriv (fun s => b (s + u)) (s - u) 1,
    ((Hadamard.contDiff_meanFDeriv hf).comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const, fun s => ?_⟩
  have h1 := Hadamard.meanFDeriv_apply hf (s - u)
  rw [sub_add_cancel, zero_add, hu, sub_zero] at h1
  rw [← h1, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- A function with two neighbouring simple zeros is, near the interval between them, a quadratic
polynomial times a function without zeros. -/
theorem exists_eq_mul_one_sub_sq (hb : ContDiff ℝ ∞ b) (h₁ : b 1 = 0) (h₂ : b (-1) = 0)
    (h₁' : deriv b 1 ≠ 0) (h₂' : deriv b (-1) ≠ 0) (h : ∀ s ∈ Ioo (-1 : ℝ) 1, b s ≠ 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ s, k s ≠ 0) ∧
      ∀ᶠ s in 𝓝ˢ (Icc (-1 : ℝ) 1), b s = k s * (1 - s ^ 2) := by
  obtain ⟨k₁, hk₁, hbk₁⟩ := exists_eq_sub_mul hb h₁
  obtain ⟨k₂, hk₂, hkk⟩ := exists_eq_sub_mul (u := -1) hk₁ (by
    have := hbk₁ (-1)
    rw [h₂] at this
    linarith)
  have hbk : ∀ s, b s = -k₂ s * (1 - s ^ 2) := fun s => by
    rw [hbk₁, hkk]
    ring
  have hd : ∀ s, HasDerivAt b (-deriv k₂ s * (1 - s ^ 2) + -k₂ s * (-(2 * s))) s := fun s => by
    have h1 := (hk₂.differentiable (by simp) s).hasDerivAt.neg.mul
      (((hasDerivAt_id s).pow 2).const_sub 1)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp
    · simp [hbk s]
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, k₂ s ≠ 0 := fun s hs h0 => by
    rcases eq_or_ne s 1 with rfl | h1
    · exact h₁' (by rw [(hd 1).deriv, h0]; norm_num)
    rcases eq_or_ne s (-1) with rfl | h2
    · exact h₂' (by rw [(hd (-1)).deriv, h0]; norm_num)
    exact h s ⟨lt_of_le_of_ne hs.1 h2.symm, lt_of_le_of_ne hs.2 h1⟩ (by rw [hbk, h0]; ring)
  -- the quotient has one sign near the interval
  have h3 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < k₂ 0 * k₂ s := fun s hs => by
    by_contra! h4
    have h5 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Icc.intermediate_value hs h5
      (hk₂.continuous.continuousOn.const_mul (k₂ 0)) ⟨h4, mul_self_nonneg _⟩
    exact mul_ne_zero (h0 0 h5) (h0 r hr) hr0
  obtain ⟨χ, hχ, hχ01, hχ1, C, -, hC, hχC⟩ := exists_contDiff_eq_one_near isCompact_Icc
    (isOpen_lt continuous_const (hk₂.continuous.const_mul (k₂ 0))) h3
  refine ⟨fun s => -(χ s * k₂ s + (1 - χ s) * k₂ 0),
    ((hχ.mul hk₂).add ((contDiff_const.sub hχ).mul contDiff_const)).neg, fun s hs => ?_, ?_⟩
  · have h4 : 0 < k₂ 0 * k₂ 0 := h3 0 (by constructor <;> norm_num)
    have h5 : χ s * (k₂ 0 * k₂ s) + (1 - χ s) * (k₂ 0 * k₂ 0) = 0 := by
      linear_combination -k₂ 0 * hs
    by_cases hsC : s ∈ C
    · have h6 : 0 < k₂ 0 * k₂ s := hC hsC
      have h7 := hχ01 s
      nlinarith [h7.1, h7.2, mul_nonneg h7.1 h6.le, mul_nonneg (sub_nonneg.2 h7.2) h4.le]
    · rw [hχC s hsC] at h5
      linarith
  · filter_upwards [hχ1] with s hs
    rw [hs, hbk]
    ring

/-- An arc over a line of the plane, which is off the plane between two simple zeros of its height,
is a parabola in suitable coordinates. -/
theorem exists_isWindow_parabola (he : IsWindow Ω e) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {c r : ℝ} (hr : r ≠ 0) (h₁ : b (c + r) = 0) (h₂ : b (c - r) = 0) (h₁' : deriv b (c + r) ≠ 0)
    (h₂' : deriv b (c - r) ≠ 0) (h : ∀ s ∈ Ioo (-1 : ℝ) 1, b (c + r * s) ≠ 0) :
    ∃ g : ℂ × ℝ → ℂ × ℝ, IsWindow Ω (e ∘ g) ∧ (∀ q, (g q).2 = 0 ↔ q.2 = 0) ∧
      ∀ᶠ s : ℝ in 𝓝ˢ (Icc (-1) 1), g (s * Complex.I, 1 - s ^ 2) =
        (a (c + r * s) + ↑(c + r * s) * Complex.I, b (c + r * s)) := by
  have hm : ContDiff ℝ ∞ fun s : ℝ => c + r * s := by fun_prop
  have hd : ∀ s, deriv (fun s => b (c + r * s)) s = deriv b (c + r * s) * r := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => c + r * s) r s := by
      simpa using ((hasDerivAt_id s).const_mul r).const_add c
    exact ((hb.differentiable (by simp) _).hasDerivAt.comp s h1).deriv
  obtain ⟨k, hk, hk0, hbk⟩ := exists_eq_mul_one_sub_sq (hb.comp hm) (by simpa using h₁)
    (by simpa [← sub_eq_add_neg] using h₂) (by
      show deriv (fun s => b (c + r * s)) 1 ≠ 0
      rw [hd]
      simpa using ⟨h₁', hr⟩) (by
      show deriv (fun s => b (c + r * s)) (-1) ≠ 0
      rw [hd]
      simpa [← sub_eq_add_neg] using ⟨h₂', hr⟩) h
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hof : ∀ {g : ℂ × ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun q => (g q : ℂ) := fun hg =>
    Complex.ofRealCLM.contDiff.comp hg
  refine ⟨fun q => (↑(q.1.re + a (c + r * q.1.im)) + ↑(c + r * q.1.im) * Complex.I,
    q.2 * k q.1.im), he.comp_of_inverse
      (g := fun q => (↑(q.1.re - a q.1.im) + ↑((q.1.im - c) / r) * Complex.I,
        q.2 / k ((q.1.im - c) / r))) ?_ ?_ (fun q => ?_) fun q => ?_, fun q => ?_, ?_⟩
  · exact ((hof (hre.add (ha.comp (hm.comp him)))).add ((hof (hm.comp him)).mul
      contDiff_const)).prodMk (contDiff_snd.mul (hk.comp him))
  · have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1.im - c) / r := (him.sub contDiff_const).div_const r
    exact ((hof (hre.sub (ha.comp him))).add ((hof h3).mul contDiff_const)).prodMk
      (contDiff_snd.div (hk.comp h3) fun q => hk0 _)
  · refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp [hr]
    · simp [hr, hk0]
  · have h3 : c + r * ((q.1.im - c) / r) = q.1.im := by field_simp; ring
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [h3]
    · simp [h3]
    · simp [hk0]
  · simp [hk0]
  · filter_upwards [hbk] with s hs
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp
    · simp
    · simpa [mul_comm] using hs.symm

/-- Let a surface be the plane `t = 0` in one window and the plane `re z = i` in another one.  Then
the axis of the second window crosses the plane in the first one. -/
theorem fderiv_snd_ne_zero {g : ℂ × ℝ → ℂ × ℝ} (hg : ContDiffOn ℝ ∞ g (range e))
    (hge : ∀ q, g (e q) = q) (he : IsWindow Ω e) (hf : IsWindow Ω f) (hU : ∀ q, e q ∈ U ↔ q.2 = 0)
    {i : ℝ} (hfU : ∀ᶠ q in 𝓝 ((i : ℂ), (0 : ℝ)), f q ∈ U ↔ q.1.re = i)
    (hi : f ((i : ℂ), (0 : ℝ)) ∈ range e) :
    (fderiv ℝ (g ∘ f) ((i : ℂ), (0 : ℝ)) (1, 0)).2 ≠ 0 := by
  have hro := he.isOpenEmbedding.isOpen_range
  have hψ : DifferentiableAt ℝ (g ∘ f) ((i : ℂ), (0 : ℝ)) :=
    ((hg.contDiffAt (hro.mem_nhds hi)).comp _ hf.contDiff.contDiffAt).differentiableAt (by simp)
  have hr : ∀ᶠ q in 𝓝 ((i : ℂ), (0 : ℝ)), f q ∈ range e :=
    hf.contDiff.continuous.continuousAt.preimage_mem_nhds (hro.mem_nhds hi)
  have heg : ∀ᶠ q in 𝓝 ((i : ℂ), (0 : ℝ)), e (g (f q)) = f q := by
    filter_upwards [hr] with q ⟨x, hx⟩
    rw [← hx, hge]
  set L := fderiv ℝ (g ∘ f) ((i : ℂ), (0 : ℝ)) with hL
  have hLs : Surjective L := by
    have h1 : fderiv ℝ f ((i : ℂ), (0 : ℝ)) = (fderiv ℝ e (g (f ((i : ℂ), (0 : ℝ))))).comp L :=
      (Filter.EventuallyEq.fderiv_eq heg).symm.trans
        (fderiv_comp _ (he.contDiff.differentiable (by simp) _) hψ)
    have h2 := hf.bijective_fderiv ((i : ℂ), (0 : ℝ))
    rw [h1, ContinuousLinearMap.coe_comp] at h2
    exact ((he.bijective_fderiv _).of_comp_iff' _ |>.1 h2).2
  have hLv : ∀ v : ℂ × ℝ, v.1.re = 0 → (L v).2 = 0 := fun v hv => by
    have h2 : HasDerivAt (fun s : ℝ => ((i : ℂ), (0 : ℝ)) + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((i : ℂ), (0 : ℝ))
    have h3 : HasFDerivAt (g ∘ f) L (((i : ℂ), (0 : ℝ)) + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact hψ.hasFDerivAt
    refine (hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h2)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have h4 := h2.continuousAt.eventually (p := fun q => (f q ∈ U ↔ q.1.re = i) ∧ e (g (f q)) = f q)
      (by simpa using hfU.and heg)
    filter_upwards [h4] with s hs
    have h5 := hs.1.2 (by simp [hv])
    rw [← hs.2] at h5
    exact (hU _).1 h5
  intro h0
  obtain ⟨v, hv⟩ := hLs (0, 1)
  have h1 : v = v.1.re • ((1 : ℂ), (0 : ℝ)) + (v.1.im * Complex.I, v.2) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have h2 := congrArg Prod.snd hv
  rw [h1, map_add, map_smul] at h2
  simp [h0, hLv (v.1.im * Complex.I, v.2) (by simp)] at h2

/-- **Arches in standard position.**  Let a surface be the plane `t = 0` in the window `e`, and let
the window `f` contain two parallel planes of it.  If the piece of the axis between them lies over a
line of the plane, then it is a parabola in suitable coordinates. -/
theorem exists_isWindow_arch (he : IsWindow Ω e) (hU : ∀ q, e q ∈ U ↔ q.2 = 0) (hf : IsWindow Ω f)
    (hfU : ∀ q, f q ∈ U ↔ q.1.re = 1 ∨ q.1.re = 2) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), ∃ y : ℝ, f (x, 0) = e (a y + y * Complex.I, b y)) :
    ∃ g : ℂ × ℝ → ℂ × ℝ, IsWindow Ω (e ∘ g) ∧ (∀ q, (g q).2 = 0 ↔ q.2 = 0) ∧
      ∃ s : ℝ → ℝ, s 1 = -1 ∧ s 2 = 1 ∧
        ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), f (x, 0) = e (g (s x * Complex.I, 1 - s x ^ 2)) := by
  obtain ⟨hro, g, hg, hge, -⟩ := he.exists_inverse
  set y : ℝ → ℝ := fun x => (g (f (x, 0))).1.im with hydef
  have hy : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), f (x, 0) = e (a (y x) + y x * Complex.I, b (y x)) := by
    filter_upwards [h] with x ⟨t, ht⟩
    have h1 : y x = t := by simp [y, ht, hge]
    rw [h1]
    exact ht
  have hy1 : ∀ x ∈ Icc (1 : ℝ) 2, f (x, 0) = e (a (y x) + y x * Complex.I, b (y x)) := fun x hx =>
    hy.self_of_nhdsSet x hx
  have hyd : ∀ x ∈ Icc (1 : ℝ) 2, ContDiffAt ℝ ∞ (fun x : ℝ => g (f (x, 0))) x := fun x hx =>
    (hg.contDiffAt (hro.mem_nhds ⟨_, (hy1 x hx).symm⟩)).comp x (hf.contDiff.comp
      (Complex.ofRealCLM.contDiff.prodMk contDiff_const)).contDiffAt
  have hys : ∀ x ∈ Icc (1 : ℝ) 2, ContDiffAt ℝ ∞ y x := fun x hx =>
    (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt.comp x (hyd x hx)
  have hyi : InjOn y (Icc 1 2) := fun x hx x' hx' hxx => by
    have h1 := hf.injective ((hy1 x hx).trans (hxx ▸ (hy1 x' hx').symm))
    simpa using h1
  have hyc : ContinuousOn y (Icc 1 2) := fun x hx => (hys x hx).continuousAt.continuousWithinAt
  have hbU : ∀ x ∈ Icc (1 : ℝ) 2, b (y x) = 0 ↔ x = 1 ∨ x = 2 := fun x hx => by
    have h1 := hU (a (y x) + y x * Complex.I, b (y x))
    rw [← hy1 x hx, hfU] at h1
    simpa using h1.symm
  -- the zeros at the ends are simple
  have hslope : ∀ i ∈ Icc (1 : ℝ) 2, (∀ᶠ q in 𝓝 ((i : ℂ), (0 : ℝ)), f q ∈ U ↔ q.1.re = i) →
      deriv b (y i) ≠ 0 := fun i hi hiU h0 => by
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) ((1 : ℂ), (0 : ℝ)) i :=
      Complex.ofRealCLM.hasDerivAt.prodMk (hasDerivAt_const i (0 : ℝ))
    have h2 : HasFDerivAt (g ∘ f) (fderiv ℝ (g ∘ f) ((i : ℂ), (0 : ℝ))) ((i : ℂ), (0 : ℝ)) :=
      (((hg.contDiffAt (hro.mem_nhds ⟨_, (hy1 i hi).symm⟩)).comp _
        hf.contDiff.contDiffAt).differentiableAt (by simp)).hasFDerivAt
    refine fderiv_snd_ne_zero hg hge he hf hU hiU ⟨_, (hy1 i hi).symm⟩
      ((hasFDerivAt_snd.comp_hasDerivAt i (h2.comp_hasDerivAt i h1)).unique ?_)
    have h3 := ((hb.differentiable (by simp) _).hasDerivAt (x := y i)).comp i
      ((hys i hi).differentiableAt (by simp)).hasDerivAt
    rw [h0, zero_mul] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [nhds_le_nhdsSet hi hy] with x hx
    simp [hx, hge]
  have h12 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by constructor <;> norm_num
  have h22 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by constructor <;> norm_num
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have hs1 := hslope 1 h12 (by
    filter_upwards [hre.continuousAt.eventually_ne (y := 2) (by norm_num)] with q hq
    simp [hfU, hq])
  have hs2 := hslope 2 h22 (by
    filter_upwards [hre.continuousAt.eventually_ne (y := 1) (by norm_num)] with q hq
    simp [hfU, hq])
  -- the interval between the two zeros
  set c := (y 1 + y 2) / 2 with hc
  set r := (y 2 - y 1) / 2 with hrdef
  have hcr : c + r = y 2 := by rw [hc, hrdef]; ring
  have hcr' : c - r = y 1 := by rw [hc, hrdef]; ring
  have hr : r ≠ 0 := fun h0 => by
    have h1 := hyi h12 h22 (by linarith)
    norm_num at h1
  have hbt : ∀ x ∈ Icc (1 : ℝ) 2, (y x - c) / r ∈ Icc (-1 : ℝ) 1 := fun x hx => by
    have h1 : (y x - y 1) * (y x - y 2) ≤ 0 := by
      rcases hyc.strictMonoOn_of_injOn_Icc' one_le_two hyi with hm | hm
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hm.monotoneOn h12 hx hx.1))
          (sub_nonpos.2 (hm.monotoneOn hx h22 hx.2))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hm.antitoneOn h12 hx hx.1))
          (sub_nonneg.2 (hm.antitoneOn hx h22 hx.2))
    refine abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ?_)
    rw [div_pow, div_le_one (by positivity)]
    rw [← hcr, ← hcr'] at h1
    linarith
  obtain ⟨G, hG, hG0, hGs⟩ := exists_isWindow_parabola he ha hb hr (by rw [hcr, hbU 2 h22]; simp)
    (by rw [hcr', hbU 1 h12]; simp) (by rwa [hcr]) (by rwa [hcr']) fun s hs h0 => by
      obtain ⟨x, hx, hxs⟩ := intermediate_value_uIcc (uIcc_of_le (one_le_two (α := ℝ)) ▸ hyc)
        (show c + r * s ∈ uIcc (y 1) (y 2) by
          rw [← segment_eq_uIcc]
          refine ⟨(1 - s) / 2, (1 + s) / 2, by linarith [hs.2], by linarith [hs.1], by ring, ?_⟩
          rw [← hcr, ← hcr', smul_eq_mul, smul_eq_mul]
          ring)
      rw [uIcc_of_le one_le_two] at hx
      rw [← hxs, hbU x hx] at h0
      rcases h0 with rfl | rfl
      · exact mul_ne_zero hr (by linarith [hs.1] : s + 1 ≠ 0) (by linarith)
      · exact mul_ne_zero hr (by linarith [hs.2] : s - 1 ≠ 0) (by linarith)
  refine ⟨G, hG, hG0, fun x => (y x - c) / r, ?_, ?_, ?_⟩
  · rw [div_eq_iff hr]
    linarith
  · rw [div_eq_iff hr]
    linarith
  · rw [eventually_nhdsSet_iff_forall] at hGs ⊢
    intro x hx
    have h1 : ContinuousAt (fun x => (y x - c) / r) x :=
      ((hys x hx).continuousAt.sub continuousAt_const).div_const r
    filter_upwards [h1.eventually (hGs _ (hbt x hx)), nhds_le_nhdsSet hx hy] with x' h2 h3
    rw [h2, h3, mul_div_cancel₀ _ hr, add_sub_cancel]

end RefinedNotions.EmbeddedLocal
