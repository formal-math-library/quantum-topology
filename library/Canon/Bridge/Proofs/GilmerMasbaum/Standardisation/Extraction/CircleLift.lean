/-
Lifts of circle diffeomorphisms with given values near three arcs.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lifts through given arcs

Increasing smooth functions given on three intervals of a period, with values in the same cyclic
order, are restrictions of an increasing smooth function that commutes with translation by one.

## Main results

* `Standardisation.Extraction.exists_bridge`: two germs are joined.
* `Standardisation.Extraction.exists_lift`: the lift.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Standardisation.Extraction

/-- An increasing smooth function near an interval. -/
def IncreasingOn (f : ℝ → ℝ) (p q : ℝ) : Prop :=
  ∀ t ∈ Icc p q, (∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ f s) ∧ 0 < deriv f t

/-- An increasing function on an interval is monotone there. -/
theorem IncreasingOn.monotoneOn {f : ℝ → ℝ} {p q : ℝ} (h : IncreasingOn f p q) :
    MonotoneOn f (Icc p q) :=
  (strictMonoOn_of_deriv_pos (convex_Icc p q)
    (fun t ht => (h t ht).1.self_of_nhds.continuousAt.continuousWithinAt)
    fun t ht => (h t (interior_subset ht)).2).monotoneOn

/-- A part of an interval where a function increases. -/
theorem IncreasingOn.mono {f : ℝ → ℝ} {p q p' q' : ℝ} (h : IncreasingOn f p q) (hp : p ≤ p')
    (hq : q' ≤ q) : IncreasingOn f p' q' :=
  fun t ht => h t ⟨hp.trans ht.1, ht.2.trans hq⟩

/-- An increasing function stays so a little beyond the interval. -/
theorem IncreasingOn.exists_extend {f : ℝ → ℝ} {p q : ℝ} (h : IncreasingOn f p q) (hpq : p ≤ q) :
    ∃ η > 0, IncreasingOn f (p - η) (q + η) := by
  have hev : ∀ t ∈ Icc p q, ∀ᶠ s in 𝓝 t,
      (∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ f y) ∧ 0 < deriv f s := fun t ht => by
    obtain ⟨hc, hd⟩ := h t ht
    have hcont : ContinuousAt (deriv f) t :=
      (continuous_eval_const (1 : ℝ)).continuousAt.comp
        (hc.self_of_nhds.continuousAt_fderiv (by simp))
    filter_upwards [hc.eventually_nhds, hcont.eventually (Ioi_mem_nhds hd)] with s h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open isOpen_interior
    fun t ht => mem_interior_iff_mem_nhds.2 (hev t ht)
  refine ⟨δ / 2, by positivity, fun t ht => ?_⟩
  refine interior_subset (s := {s | (∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ f y) ∧ 0 < deriv f s})
    (hsub (Metric.mem_thickening_iff.2 ⟨max p (min t q),
      ⟨le_max_left _ _, max_le hpq (min_le_right _ _)⟩, ?_⟩))
  rw [Real.dist_eq, abs_lt]
  rcases le_or_gt t p with h1 | h1
  · rw [min_eq_left (h1.trans hpq), max_eq_left h1]
    constructor <;> linarith [ht.1]
  · rcases le_or_gt t q with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1.le]
      constructor <;> linarith
    · rw [min_eq_right h2.le, max_eq_right hpq]
      constructor <;> linarith [ht.2]

/-- **Switching.**  Two increasing functions, the first below the second where they overlap, are
joined. -/
theorem exists_join {f g : ℝ → ℝ} {p a b q : ℝ} (hpa : p ≤ a) (hab : a < b) (hbq : b ≤ q)
    (hf : IncreasingOn f p b) (hg : IncreasingOn g a q) (hle : ∀ t ∈ Icc a b, f t ≤ g t) :
    ∃ h : ℝ → ℝ, IncreasingOn h p q ∧ (∀ t < a, h t = f t) ∧ ∀ t, b < t → h t = g t := by
  set χ := MonotoneInterpolation.switch a b
  refine ⟨fun t => if t < a then f t else if b < t then g t else (1 - χ t) * f t + χ t * g t,
    ?_, fun t ht => if_pos ht, fun t ht => by
      dsimp only
      rw [if_neg (by linarith), if_pos ht]⟩
  set h := fun t => if t < a then f t else if b < t then g t else (1 - χ t) * f t + χ t * g t
  have hl : ∀ t, t < b → h t = if t < a then f t else (1 - χ t) * f t + χ t * g t := fun t ht => by
    simp only [h, if_neg (show ¬ b < t by linarith)]
  have hform : ∀ t ∈ Icc p q, (t < a ∧ h =ᶠ[𝓝 t] f) ∨ (b < t ∧ h =ᶠ[𝓝 t] g) ∨
      t ∈ Icc a b ∧ h =ᶠ[𝓝 t] fun s => (1 - χ s) * f s + χ s * g s := by
    intro t _
    rcases lt_or_ge t a with h1 | h1
    · exact Or.inl ⟨h1, eventually_of_mem (Iio_mem_nhds h1) fun s hs => if_pos hs⟩
    rcases lt_or_ge b t with h2 | h2
    · refine Or.inr (Or.inl ⟨h2, eventually_of_mem (Ioi_mem_nhds h2) fun s hs => ?_⟩)
      have hs' : b < s := hs
      simp only [h, if_neg (show ¬ s < a by linarith), if_pos hs']
    refine Or.inr (Or.inr ⟨⟨h1, h2⟩, Eventually.of_forall fun s => ?_⟩)
    simp only [h]
    split_ifs with h3 h4
    · rw [show χ s = 0 from MonotoneInterpolation.switch_of_le hab h3.le]
      ring
    · rw [show χ s = 1 from MonotoneInterpolation.switch_of_ge hab h4.le]
      ring
    · rfl
  intro t ht
  rcases hform t ht with ⟨h1, he⟩ | ⟨h1, he⟩ | ⟨h1, he⟩
  · obtain ⟨hc, hd⟩ := hf t ⟨ht.1, by linarith⟩
    exact ⟨(hc.and he.eventuallyEq_nhds).mono fun s hs => hs.1.congr_of_eventuallyEq hs.2,
      by rwa [he.deriv_eq]⟩
  · obtain ⟨hc, hd⟩ := hg t ⟨by linarith, ht.2⟩
    exact ⟨(hc.and he.eventuallyEq_nhds).mono fun s hs => hs.1.congr_of_eventuallyEq hs.2,
      by rwa [he.deriv_eq]⟩
  · obtain ⟨hfc, hfd⟩ := hf t ⟨hpa.trans h1.1, h1.2⟩
    obtain ⟨hgc, hgd⟩ := hg t ⟨h1.1, h1.2.trans hbq⟩
    have hχs : ContDiff ℝ ∞ χ := MonotoneInterpolation.contDiff_switch a b
    refine ⟨((hfc.and hgc).and he.eventuallyEq_nhds).mono fun s hs =>
      (((contDiffAt_const.sub hχs.contDiffAt).mul hs.1.1).add
        (hχs.contDiffAt.mul hs.1.2)).congr_of_eventuallyEq hs.2, ?_⟩
    have hχ : ContDiffAt ℝ ∞ χ t := hχs.contDiffAt
    have hdχ := (hχ.differentiableAt (by simp)).hasDerivAt
    have hdf := (hfc.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hdg := (hgc.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hd : HasDerivAt (fun s => (1 - χ s) * f s + χ s * g s)
        (-deriv χ t * f t + (1 - χ t) * deriv f t + (deriv χ t * g t + χ t * deriv g t)) t :=
      ((hdχ.const_sub 1).mul hdf).add (hdχ.mul hdg)
    rw [he.deriv_eq, hd.deriv]
    have h0 : 0 ≤ χ t := MonotoneInterpolation.switch_nonneg a b t
    have h2 : χ t ≤ 1 := MonotoneInterpolation.switch_le_one a b t
    have h3 : 0 ≤ deriv χ t * (g t - f t) :=
      mul_nonneg (MonotoneInterpolation.deriv_switch_nonneg hab t) (sub_nonneg.2 (hle t h1))
    have h4 : 0 < (1 - χ t) * deriv f t + χ t * deriv g t := by
      rcases h0.lt_or_eq with hp | hp
      · have := mul_pos hp hgd
        have := mul_nonneg (sub_nonneg.2 h2) hfd.le
        linarith
      · rw [← hp]
        simpa using hfd
    linarith

/-- **Bridging.**  Increasing functions on two intervals, the values of the first below those of
the second, are restrictions of one increasing function, germs included. -/
theorem exists_bridge {f g : ℝ → ℝ} {p r l q : ℝ} (hpr : p ≤ r) (hrl : r < l) (hlq : l ≤ q)
    (hf : IncreasingOn f p r) (hg : IncreasingOn g l q) (hv : f r < g l) :
    ∃ h : ℝ → ℝ, IncreasingOn h p q ∧ (∀ t ∈ Icc p r, h =ᶠ[𝓝 t] f) ∧
      ∀ t ∈ Icc l q, h =ᶠ[𝓝 t] g := by
  obtain ⟨η₁, hη₁, hf'⟩ := hf.exists_extend hpr
  obtain ⟨η₂, hη₂, hg'⟩ := hg.exists_extend hlq
  obtain ⟨d, hd⟩ : ∃ d, d = g l - f r := ⟨_, rfl⟩
  set L : ℝ → ℝ := fun t => f r + d / 3 + d / (3 * (l - r)) * (t - r) with hL
  have hd0 : 0 < d := by linarith
  have hLd : ∀ t, HasDerivAt L (d / (3 * (l - r))) t := fun t => by
    simpa [hL] using (((hasDerivAt_id t).sub_const r).const_mul (d / (3 * (l - r)))).const_add
      (f r + d / 3)
  have hLi : ∀ x y, IncreasingOn L x y := fun x y t _ =>
    ⟨Eventually.of_forall fun s => by simp only [hL]; fun_prop,
      by rw [(hLd t).deriv]; exact div_pos hd0 (by linarith)⟩
  have hLr : L r = f r + d / 3 := by simp [hL]
  have hLl : L l = f r + 2 * (d / 3) := by
    simp only [hL]
    rw [div_mul_eq_mul_div, show d * (l - r) / (3 * (l - r)) = d / 3 by
      field_simp [(sub_pos.2 hrl).ne']]
    ring
  -- short overlaps on which the functions are in order
  have e1 : ∀ᶠ t in 𝓝 r, f t < L t := by
    have hc : ContinuousAt L r := (hLd r).continuousAt
    exact ((hf r ⟨hpr, le_rfl⟩).1.self_of_nhds.continuousAt.sub hc).eventually_lt continuousAt_const
      (show f r - L r < 0 by rw [hLr]; linarith) |>.mono fun t ht => by
        simp only [Pi.sub_apply] at ht; linarith
  have e2 : ∀ᶠ t in 𝓝 l, L t < g t := by
    have hc : ContinuousAt L l := (hLd l).continuousAt
    exact (hc.sub (hg l ⟨le_rfl, hlq⟩).1.self_of_nhds.continuousAt).eventually_lt continuousAt_const
      (show L l - g l < 0 by rw [hLl]; linarith) |>.mono fun t ht => by
        simp only [Pi.sub_apply] at ht; linarith
  obtain ⟨δ₁, hδ₁, hδf⟩ := Metric.eventually_nhds_iff.1 e1
  obtain ⟨δ₂, hδ₂, hδg⟩ := Metric.eventually_nhds_iff.1 e2
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = min (min η₁ η₂) (min (min δ₁ δ₂) (l - r)) / 3 := ⟨_, rfl⟩
  have hν : 0 < ν := hνd ▸ div_pos (lt_min (lt_min hη₁ hη₂)
    (lt_min (lt_min hδ₁ hδ₂) (sub_pos.2 hrl))) three_pos
  have hν1 : 3 * ν ≤ η₁ ∧ 3 * ν ≤ η₂ ∧ 3 * ν ≤ δ₁ ∧ 3 * ν ≤ δ₂ ∧ 3 * ν ≤ l - r := by
    rw [hνd, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := hν1
  obtain ⟨h₁, hi₁, hleft₁, hright₁⟩ := exists_join (f := f) (g := L) (p := p) (a := r + ν / 2)
    (b := r + ν) (q := l) (by linarith) (by linarith) (by linarith)
    (hf'.mono (by linarith) (by linarith)) (hLi _ _) fun t ht => (hδf (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).le
  obtain ⟨h₂, hi₂, hleft₂, hright₂⟩ := exists_join (f := h₁) (g := g) (p := p) (a := l - ν)
    (b := l - ν / 2) (q := q) (by linarith) (by linarith) (by linarith)
    (hi₁.mono le_rfl (by linarith)) (hg'.mono (by linarith) (by linarith)) fun t ht => by
      rw [hright₁ t (by linarith [ht.1])]
      exact (hδg (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).le
  refine ⟨h₂, hi₂, fun t ht => ?_, fun t ht => ?_⟩
  · refine eventually_of_mem (Iio_mem_nhds (show t < r + ν / 2 by linarith [ht.2]))
      fun s (hs : s < r + ν / 2) => ?_
    rw [hleft₂ s (by linarith), hleft₁ s hs]
  · exact eventually_of_mem (Ioi_mem_nhds (show l - ν / 2 < t by linarith [ht.1]))
      fun s hs => hright₂ s hs

/-- **A lift through three arcs.**  Increasing functions on three intervals of a period, with
values in the same cyclic order, are restrictions of a smooth increasing lift of the circle. -/
theorem exists_lift {u : Fin 3 → ℝ → ℝ} {l r : Fin 3 → ℝ} (hu : ∀ i, IncreasingOn (u i) (l i) (r i))
    (h0 : l 0 ≤ r 0) (h01 : r 0 < l 1) (h1 : l 1 ≤ r 1) (h12 : r 1 < l 2) (h2 : l 2 ≤ r 2)
    (h20 : r 2 < l 0 + 1) (v01 : u 0 (r 0) < u 1 (l 1)) (v12 : u 1 (r 1) < u 2 (l 2))
    (v20 : u 2 (r 2) < u 0 (l 0) + 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ (t + 1) = φ t + 1) ∧
      ∀ i, ∀ t ∈ Icc (l i) (r i), φ =ᶠ[𝓝 t] u i := by
  set u' : ℝ → ℝ := fun t => u 0 (t - 1) + 1 with hu'def
  have hu' : IncreasingOn u' (l 0 + 1) (r 0 + 1) := fun t ht => by
    obtain ⟨hc, hd⟩ := hu 0 (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub : ContinuousAt (fun s : ℝ => s - 1) t := by fun_prop
    refine ⟨(hsub.eventually hc).mono fun s hs =>
      (hs.comp s (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const, ?_⟩
    have h : HasDerivAt u' (deriv (u 0) (t - 1) * 1) t :=
      (((hc.self_of_nhds.differentiableAt (by simp)).hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const 1)).add_const 1
    rw [h.deriv, mul_one]
    exact hd
  obtain ⟨A, hA, hA0, hA1⟩ := exists_bridge h0 h01 h1 (hu 0) (hu 1) v01
  obtain ⟨B, hB, hB0, hB2⟩ := exists_bridge (p := l 0) (r := r 1) (by linarith) h12 h2 hA (hu 2)
    (by rw [(hA1 _ ⟨h1, le_rfl⟩).eq_of_nhds]; exact v12)
  obtain ⟨C, hC, hC0, hC3⟩ := exists_bridge (p := l 0) (r := r 2) (l := l 0 + 1) (q := r 0 + 1)
    (by linarith) h20 (by linarith) hB hu'
    (by rw [(hB2 _ ⟨h2, le_rfl⟩).eq_of_nhds]; simpa [hu'def] using v20)
  -- the function repeats itself near the start
  have hC00 : ∀ t ∈ Icc (l 0) (r 0), C =ᶠ[𝓝 t] u 0 := fun t ht =>
    ((hC0 t ⟨ht.1, by linarith [ht.2]⟩).trans (hB0 t ⟨ht.1, by linarith [ht.2]⟩)).trans (hA0 t ht)
  have hstart : ∀ᶠ t in 𝓝 (l 0), C (t + 1) = C t + 1 := by
    have hc : ContinuousAt (fun t : ℝ => t + 1) (l 0) := by fun_prop
    filter_upwards [hC00 (l 0) ⟨le_rfl, h0⟩,
      hc.eventually (hC3 (l 0 + 1) ⟨le_rfl, by linarith⟩)] with t ht ht'
    rw [ht', ht]
    simp [hu'def]
  set φ : ℝ → ℝ := fun t => C (t - ⌊t - l 0⌋) + ⌊t - l 0⌋ with hφ
  have hper : ∀ t, φ (t + 1) = φ t + 1 := fun t => by
    simp only [hφ, show t + 1 - l 0 = t - l 0 + 1 by ring, Int.floor_add_one, Int.cast_add,
      Int.cast_one]
    rw [show t + 1 - ((⌊t - l 0⌋ : ℝ) + 1) = t - (⌊t - l 0⌋ : ℝ) by ring]
    ring
  -- near each point it is one translate of the function
  have hloc : ∀ t, ∀ k : ℤ, t - l 0 - k ∈ Ico (0 : ℝ) 1 →
      φ =ᶠ[𝓝 t] fun s => C (s - k) + k := by
    intro t k hk
    rcases hk.1.lt_or_eq with h | h
    · filter_upwards [Ioo_mem_nhds (show l 0 + k < t by linarith)
        (show t < l 0 + k + 1 by linarith [hk.2])] with s hs
      have hf : ⌊s - l 0⌋ = k :=
        Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [hφ, hf]
    · have ht : t = l 0 + k := by linarith
      have hc : ContinuousAt (fun s : ℝ => s - k) t := by fun_prop
      have hc' : ∀ᶠ s in 𝓝 t, C (s - k + 1) = C (s - k) + 1 := by
        refine hc.eventually (?_ : ∀ᶠ y in 𝓝 (t - k), C (y + 1) = C y + 1)
        rw [ht]
        simpa using hstart
      filter_upwards [hc', Ioo_mem_nhds (show t - 1 < t by linarith)
        (show t < t + 1 by linarith)] with s hs hs'
      rcases lt_or_ge s t with h' | h'
      · have hf : ⌊s - l 0⌋ = k - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hs'.1], by push_cast; linarith⟩
        simp only [hφ, hf, Int.cast_sub, Int.cast_one]
        rw [show s - ((k : ℝ) - 1) = s - k + 1 by ring, hs]
        ring
      · have hf : ⌊s - l 0⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hs'.2]⟩
        simp only [hφ, hf]
  have hat : ∀ t, ContDiffAt ℝ ∞ φ t ∧ 0 < deriv φ t := fun t => by
    have hk : t - l 0 - ⌊t - l 0⌋ ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one (t - l 0)]⟩
    obtain ⟨hc, hd⟩ := hC (t - ⌊t - l 0⌋) ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have he := hloc t _ hk
    refine ⟨((hc.self_of_nhds.comp t (contDiffAt_id.sub contDiffAt_const)).add
      contDiffAt_const).congr_of_eventuallyEq he, ?_⟩
    have h : HasDerivAt (fun s => C (s - ⌊t - l 0⌋) + ⌊t - l 0⌋)
        (deriv C (t - ⌊t - l 0⌋) * 1) t :=
      (((hc.self_of_nhds.differentiableAt (by simp)).hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const _)).add_const _
    rw [he.deriv_eq, h.deriv, mul_one]
    exact hd
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun t => (hat t).1, fun t => (hat t).2, hper,
    fun i t ht => ?_⟩
  have hk : t - l 0 - ((0 : ℤ) : ℝ) ∈ Ico (0 : ℝ) 1 := by
    fin_cases i <;> simp at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
  refine (hloc t 0 hk).trans ?_
  have he : C =ᶠ[𝓝 t] u i := by
    fin_cases i
    · exact hC00 t ht
    · simp at ht
      exact ((hC0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans
        (hB0 t ⟨by linarith [ht.1], ht.2⟩)).trans (hA1 t ht)
    · simp at ht
      exact (hC0 t ⟨by linarith [ht.1], ht.2⟩).trans (hB2 t ht)
  filter_upwards [he] with s hs
  simpa using hs

end Standardisation.Extraction
