/-
The increases of the alternating form of two domains at a crossing and round a closed curve.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Sides
import Canon.Lemmas.FloerAnalysis.CLS.StepSums

/-!
# The alternating form at crossings and along closed curves

Off the crossings the form is locally constant along a curve, so its increases at the exceptional
angles add up to zero round the curve.  At a crossing the increase along the second curve less
that along the first is half of `Δf * Sg - Δg * Sf`, where `Δ` is the alternating sum and `S` the
sum of the values on the four quarters: this is the local step of the additivity of the index.

## Main results

* `BorderedFloer.IndexAdditivity.eventually_sideForm_eq`: locally constant off the crossings.
* `BorderedFloer.IndexAdditivity.eventually_sum_jumps_eq_zero`: the increases round a curve.
* `BorderedFloer.IndexAdditivity.eventually_sideForm_crossing`: the increases at a crossing.
-/

noncomputable section

open Set Filter Metric Topology Complex Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate Real

namespace BorderedFloer.IndexAdditivity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {A B : Set S} {f g : S → ℤ}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A function constant on the regions is constant on a preconnected set off the curves. -/
theorem eq_of_isPreconnected
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x) {T : Set S}
    (hT : IsPreconnected T) (hsub : T ⊆ (A ∪ B)ᶜ) {x y : S} (hx : x ∈ T) (hy : y ∈ T) :
    f x = f y :=
  hf y (hsub hy) x (hT.subset_connectedComponentIn hy hsub hx)

/-- Along a branch that meets no point of the other set the form is locally constant. -/
theorem eventually_sideForm_eq
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hg : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, g y = g x)
    (hB : IsClosed B) {c : Circle → S} {θ : ℝ} (h : IsBranch A c θ)
    (hθB : c (Circle.exp θ) ∉ B) :
    ∀ᶠ t in 𝓝 θ, sideForm f g c t = sideForm f g c θ := by
  obtain ⟨r, Ψ, hr, hΨ, hsa, hax⟩ := exists_chart_of_branch hB h hθB
  -- one value on each side of the axis
  have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ z ∈ ball (0 : ℂ) 1, 0 < s * z.im →
      f (Ψ.symm z) = f (Ψ.symm (s * (I / 2))) ∧ g (Ψ.symm z) = g (Ψ.symm (s * (I / 2))) := by
    intro s hs z hz hzs
    set T : Set ℂ := ball 0 1 ∩ {z | 0 < s * z.im}
    have hT : IsPreconnected T := ((convex_ball 0 1).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (s • Complex.imLm))).isPreconnected
    have hoff : Ψ.symm '' T ⊆ (A ∪ B)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hmem
      have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ hw.1
      have h0 := hax _ (Ψ.map_target hwt) hmem
      rw [Ψ.right_inv hwt] at h0
      have hws : 0 < s * w.im := hw.2
      simp [h0] at hws
    have hpre : IsPreconnected (Ψ.symm '' T) :=
      hT.image _ (Ψ.continuousOn_symm.mono fun w hw => hΨ.target_eq ▸ hw.1)
    have hmid : (s : ℂ) * (I / 2) ∈ T := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_div, Complex.norm_I, Complex.norm_real]
        rcases hs with rfl | rfl <;> norm_num
      · show (0 : ℝ) < s * ((s : ℂ) * (I / 2)).im
        rcases hs with rfl | rfl <;> norm_num [mul_im]
    exact ⟨eq_of_isPreconnected hf hpre hoff ⟨z, ⟨hz, hzs⟩, rfl⟩ ⟨_, hmid, rfl⟩,
      eq_of_isPreconnected hg hpre hoff ⟨z, ⟨hz, hzs⟩, rfl⟩ ⟨_, hmid, rfl⟩⟩
  have hlin : Tendsto (fun u : ℝ => θ + r * u) (𝓝 0) (𝓝 θ) :=
    (show Continuous fun u : ℝ => θ + r * u by fun_prop).tendsto' 0 θ (by simp)
  have key : ∀ᶠ u : ℝ in 𝓝 0, sideForm f g c (θ + r * u) =
      crossPair f g (Ψ.symm ((-1 : ℝ) * (I / 2))) (Ψ.symm ((1 : ℝ) * (I / 2))) := by
    filter_upwards [hlin.eventually h.smooth, ball_mem_nhds (0 : ℝ) one_pos] with u hu hu1
    have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact mem_ball_zero_iff.1 hu1
    refine sideForm_eq_of_chart hΨ hu hr one_ne_zero hub ?_ ?_ ?_
    · filter_upwards [(show Continuous fun t : ℝ => u + t by fun_prop).tendsto' 0 u (by simp)
        |>.eventually_mem (isOpen_ball.mem_nhds hu1)] with t ht
      have := hsa (u + t) (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht)
      rw [show (u : ℂ) + t * 1 = ((u + t : ℝ) : ℂ) by push_cast; ring, this]
      congr 2
      ring
    · filter_upwards [isOpen_ball.mem_nhds hub] with z hz hpos
      exact hside 1 (Or.inl rfl) z hz (by simpa using hpos)
    · filter_upwards [isOpen_ball.mem_nhds hub] with z hz hneg
      exact hside (-1) (Or.inr rfl) z hz (by simpa using hneg)
  have hinv : Tendsto (fun t : ℝ => (t - θ) / r) (𝓝 θ) (𝓝 0) :=
    (show Continuous fun t : ℝ => (t - θ) / r by fun_prop).tendsto' θ 0 (by simp)
  filter_upwards [hinv.eventually key] with t ht
  have h0 := key.self_of_nhds
  rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel] at ht
  rw [mul_zero, add_zero] at h0
  rw [ht, h0]

/-- Round a closed curve the increases of the form at the exceptional angles add up to zero. -/
theorem eventually_sum_jumps_eq_zero
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hg : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, g y = g x)
    (hB : IsClosed B) {c : Circle → S} {T : Finset ℝ} (hT : ∀ v ∈ T, v ∈ Ico 0 (2 * π))
    (h0 : (0 : ℝ) ∈ T)
    (hfree : ∀ θ, IsFree T θ θ → IsBranch A c θ ∧ c (Circle.exp θ) ∉ B) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ v ∈ T, (sideForm f g c (v + δ) - sideForm f g c (v - δ)) = 0 := by
  filter_upwards [eventually_isSeparated hT] with δ hδ
  rw [sum_stepJumps hδ h0 (F := sideForm f g c) fun a b hab hfr => eq_of_isFree
    (fun θ hθ => eventually_sideForm_eq hf hg hB (hfree θ hθ).1 (hfree θ hθ).2) hab hfr,
    show (2 * π - δ) = -δ + 2 * π by ring, sideForm_add_two_pi, sub_self]

/-- Next to a crossing, on a ray of one of the axes of the chart, the form is read off the two
quarters along the ray. -/
theorem sideForm_eq_of_quarters
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hg : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, g y = g x)
    {p : S} {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0))
    {c : Circle → S} {θ : ℝ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) θ)
    {u w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ≠ 0) (hu : u ∈ ball (0 : ℂ) 1)
    (hline : ∀ᶠ s : ℝ in 𝓝 0, Ψ.symm (u + s * w) = c (Circle.exp (θ + r * s)))
    {jl jr : ZMod 4}
    (hl : ∀ᶠ z in 𝓝 u, 0 < (conj w * (z - u)).im → z ∈ HeegaardFloer.sector jl)
    (hR : ∀ᶠ z in 𝓝 u, (conj w * (z - u)).im < 0 → z ∈ HeegaardFloer.sector jr) :
    sideForm f g c θ = crossPair f g (quadrantPoint (CornerChart.onUniv Ψ) jr)
      (quadrantPoint (CornerChart.onUniv Ψ) jl) := by
  have hcc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  refine sideForm_eq_of_chart hΨ hc hr hw hu hline ?_ ?_
  · filter_upwards [hl] with z hz hpos
    exact ⟨CornerChart.apply_eq_quadrantPoint hf hcc (hz hpos),
      CornerChart.apply_eq_quadrantPoint hg hcc (hz hpos)⟩
  · filter_upwards [hR] with z hz hneg
    exact ⟨CornerChart.apply_eq_quadrantPoint hf hcc (hz hneg),
      CornerChart.apply_eq_quadrantPoint hg hcc (hz hneg)⟩

/-- **The form at a crossing.** -/
theorem eventually_sideForm_crossing
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hg : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, g y = g x)
    {a b : Circle → S} {θ φ : ℝ} (ha : IsBranch A a θ) (hb : IsBranch B b φ)
    (hab : a (Circle.exp θ) = b (Circle.exp φ))
    (hcross : (conj (velocity a (Circle.exp θ)) * velocity b (Circle.exp φ)).im ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (a (Circle.exp θ)) Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ),
        2 * ((sideForm f g b (φ + e) - sideForm f g b (φ - e)) -
            (sideForm f g a (θ + e) - sideForm f g a (θ - e))) =
          CornerChart.alternatingSum f (CornerChart.onUniv Ψ) *
              (∑ j, g (quadrantPoint (CornerChart.onUniv Ψ) j)) -
            CornerChart.alternatingSum g (CornerChart.onUniv Ψ) *
              ∑ j, f (quadrantPoint (CornerChart.onUniv Ψ) j) := by
  obtain ⟨r, s, Ψ, hr, hs, hΨ, hsa, hsb, hax⟩ := exists_chart_of_crossing ha hb hab hcross
  refine ⟨Ψ, hΨ, hax, ?_⟩
  set Q := quadrantPoint (CornerChart.onUniv Ψ)
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  have hlin : ∀ φ₀ : ℝ, Tendsto (fun u : ℝ => φ₀ + r * u) (𝓝 0) (𝓝 φ₀) := fun φ₀ =>
    (show Continuous fun u : ℝ => φ₀ + r * u by fun_prop).tendsto' 0 φ₀ (by simp)
  have hA : ∀ᶠ u : ℝ in 𝓝 0,
      (0 < u → sideForm f g a (θ + r * u) = crossPair f g (Q 3) (Q 0)) ∧
      (u < 0 → sideForm f g a (θ + r * u) = crossPair f g (Q 2) (Q 1)) := by
    filter_upwards [(hlin θ).eventually ha.smooth, ball_mem_nhds (0 : ℝ) one_pos] with u hu hu1
    have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact mem_ball_zero_iff.1 hu1
    have hl : ∀ᶠ t : ℝ in 𝓝 0,
        Ψ.symm ((u : ℂ) + t * 1) = a (Circle.exp (θ + r * u + r * t)) := by
      filter_upwards [(show Continuous fun t : ℝ => u + t by fun_prop).tendsto' 0 u (by simp)
        |>.eventually_mem (isOpen_ball.mem_nhds hu1)] with t ht
      have := hsa (u + t) (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht)
      rw [show (u : ℂ) + t * 1 = ((u + t : ℝ) : ℂ) by push_cast; ring, this]
      congr 2
      ring
    have hre : ∀ p : ℝ → Prop, (∀ᶠ x in 𝓝 u, p x) → ∀ᶠ z in 𝓝 (u : ℂ), p z.re := fun p hp =>
      (Complex.continuous_re.tendsto' (u : ℂ) u (by simp)).eventually hp
    constructor <;> intro hsign
    · refine sideForm_eq_of_quarters hf hg hΨ hax hu hr one_ne_zero hub hl ?_ ?_
      all_goals
        filter_upwards [hre _ (eventually_gt_nhds hsign), isOpen_ball.mem_nhds hub] with z hz hzb hzi
        rw [mem_sector_iff]
        exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv3] using hz, by simpa [hv3] using hzi⟩
    · refine sideForm_eq_of_quarters hf hg hΨ hax hu hr one_ne_zero hub hl ?_ ?_
      all_goals
        filter_upwards [hre _ (eventually_lt_nhds hsign), isOpen_ball.mem_nhds hub] with z hz hzb hzi
        rw [mem_sector_iff]
        exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv1, hv2] using hz,
          by simpa [hv1, hv2] using hzi⟩
  have hB : ∀ᶠ u : ℝ in 𝓝 0,
      (0 < u → sideForm f g b (φ + r * u) =
        if s = 1 then crossPair f g (Q 0) (Q 1) else crossPair f g (Q 2) (Q 3)) ∧
      (u < 0 → sideForm f g b (φ + r * u) =
        if s = 1 then crossPair f g (Q 3) (Q 2) else crossPair f g (Q 1) (Q 0)) := by
    filter_upwards [(hlin φ).eventually hb.smooth, ball_mem_nhds (0 : ℝ) one_pos] with u hu hu1
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have habs : ∀ x : ℝ, |s * x| = |x| := fun x => by rcases hs with rfl | rfl <;> simp
    have hub : ((s * u : ℝ) : ℂ) * I ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, habs]
      simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 hu1
    have hw : (s : ℂ) * I ≠ 0 :=
      mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) I_ne_zero
    have hl : ∀ᶠ t : ℝ in 𝓝 0, Ψ.symm (((s * u : ℝ) : ℂ) * I + t * ((s : ℂ) * I)) =
        b (Circle.exp (φ + r * u + r * t)) := by
      filter_upwards [(show Continuous fun t : ℝ => u + t by fun_prop).tendsto' 0 u (by simp)
        |>.eventually_mem (isOpen_ball.mem_nhds hu1)] with t ht
      have := hsb (s * (u + t))
        (by rw [habs]; simpa [Real.norm_eq_abs] using mem_ball_zero_iff.1 ht)
      rw [show ((s * u : ℝ) : ℂ) * I + t * ((s : ℂ) * I) = ((s * (u + t) : ℝ) : ℂ) * I by
        push_cast; ring, this]
      congr 2
      rw [show s * (r * (s * (u + t))) = s * s * (r * (u + t)) by ring, hss]
      ring
    have him : ∀ p : ℝ → Prop, (∀ᶠ x in 𝓝 (s * u), p x) →
        ∀ᶠ z in 𝓝 (((s * u : ℝ) : ℂ) * I), p z.im := fun p hp =>
      (Complex.continuous_im.tendsto' _ (s * u) (by simp)).eventually hp
    rcases hs with rfl | rfl
    · simp only [if_true]
      constructor <;> intro hsign
      · refine sideForm_eq_of_quarters hf hg hΨ hax hu hr hw hub hl ?_ ?_
        all_goals
          filter_upwards [him _ (eventually_gt_nhds (show 0 < 1 * u by linarith)),
            isOpen_ball.mem_nhds hub] with z hz hzb hzi
          rw [mem_sector_iff]
          exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv1, mul_im] using hzi,
            by simpa [hv1] using hz⟩
      · refine sideForm_eq_of_quarters hf hg hΨ hax hu hr hw hub hl ?_ ?_
        all_goals
          filter_upwards [him _ (eventually_lt_nhds (show 1 * u < 0 by linarith)),
            isOpen_ball.mem_nhds hub] with z hz hzb hzi
          rw [mem_sector_iff]
          exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv2, hv3, mul_im] using hzi,
            by simpa [hv2, hv3] using hz⟩
    · rw [if_neg (by norm_num), if_neg (by norm_num)]
      constructor <;> intro hsign
      · refine sideForm_eq_of_quarters hf hg hΨ hax hu hr hw hub hl ?_ ?_
        all_goals
          filter_upwards [him _ (eventually_lt_nhds (show -1 * u < 0 by linarith)),
            isOpen_ball.mem_nhds hub] with z hz hzb hzi
          rw [mem_sector_iff]
          exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv2, hv3, mul_im] using hzi,
            by simpa [hv2, hv3] using hz⟩
      · refine sideForm_eq_of_quarters hf hg hΨ hax hu hr hw hub hl ?_ ?_
        all_goals
          filter_upwards [him _ (eventually_gt_nhds (show 0 < -1 * u by linarith)),
            isOpen_ball.mem_nhds hub] with z hz hzb hzi
          rw [mem_sector_iff]
          exact ⟨mem_ball_zero_iff.1 hzb, by simpa [hv1, mul_im] using hzi,
            by simpa [hv1] using hz⟩
  have hscale : ∀ t : ℝ, Tendsto (fun e : ℝ => t * e / r) (𝓝[>] 0) (𝓝 0) := fun t =>
    ((show Continuous fun e : ℝ => t * e / r by fun_prop).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [(hscale 1).eventually (hA.and hB), (hscale (-1)).eventually (hA.and hB),
    self_mem_nhdsWithin] with e hp hm (he : (0 : ℝ) < e)
  obtain ⟨⟨hAp, -⟩, hBp, -⟩ := hp
  obtain ⟨⟨-, hAm⟩, -, hBm⟩ := hm
  have hep : (0 : ℝ) < 1 * e / r := div_pos (by linarith) hr
  have hem : -1 * e / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
  have e1 : ∀ x : ℝ, r * (1 * x / r) = x := fun x => by field_simp
  have e2 : ∀ x : ℝ, r * (-1 * x / r) = -x := fun x => by field_simp
  have h1 := hAp hep
  have h2 := hAm hem
  have h3 := hBp hep
  have h4 := hBm hem
  rw [e1] at h1 h3
  rw [e2, ← sub_eq_add_neg] at h2 h4
  rw [h1, h2, h3, h4]
  have h4sum : ∀ F : ZMod 4 → ℤ, ∑ j, F j = F 0 + F 1 + F 2 + F 3 := fun F => Fin.sum_univ_four F
  rw [h4sum, h4sum]
  simp only [CornerChart.alternatingSum, crossPair]
  rcases hs with rfl | rfl
  · simp only [if_true]; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num)]; ring

end BorderedFloer.IndexAdditivity
