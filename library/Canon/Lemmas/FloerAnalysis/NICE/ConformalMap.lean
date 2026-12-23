/-
The Riemann map of a domain of a Riemann surface that is homeomorphic to the plane.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Green
import Mathlib.Topology.MetricSpace.Basic

/-!
# The Riemann map of a domain with barriers

A domain of a Riemann surface which is homeomorphic to the plane and has barriers at its boundary
points is mapped biholomorphically onto the unit disc; the modulus of the map tends to one at the
boundary.  The map is `exp (-(g + i g*))` for the Green function `g`, and injectivity follows from
the minimality of the Green function.
-/

open Complex InnerProductSpace Metric Topology Filter Set
open scoped Manifold

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {W : Set S} {F F₁ F₂ : S → ℂ}

/-- A holomorphic function near a point, read in the chart there, is analytic. -/
theorem analyticAt_chartAt (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F W) (hW : IsOpen W) {y : S}
    (hy : y ∈ W) : AnalyticAt ℂ (fun z => F ((chartAt ℂ y).symm z)) (chartAt ℂ y y) :=
  analyticAt_comp_chartAt_symm hF hW y (mem_chart_target ℂ y)
    (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])

/-- **The identity theorem** on a connected open subset of a Riemann surface. -/
theorem eqOn_of_eventuallyEq (hW : IsOpen W) (hWc : IsPreconnected W)
    (h₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₁ W) (h₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₂ W) {a : S}
    (ha : a ∈ W) (he : F₁ =ᶠ[𝓝 a] F₂) : EqOn F₁ F₂ W := by
  set A := {y ∈ W | F₁ =ᶠ[𝓝 y] F₂}
  have hAo : IsOpen A := hW.inter isOpen_setOfPred_eventually_nhds
  have hcl : ∀ y ∈ W, y ∈ closure A → y ∈ A := by
    intro y hy hyA
    refine ⟨hy, ?_⟩
    set φ := chartAt ℂ y
    set d := fun z => F₁ (φ.symm z) - F₂ (φ.symm z)
    have hd : AnalyticAt ℂ d (φ y) :=
      (analyticAt_chartAt h₁ hW hy).sub (analyticAt_chartAt h₂ hW hy)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hd.eventually_analyticAt
    obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (mem_chart_target ℂ y))
    set r := min ε δ
    have hN : φ.source ∩ φ ⁻¹' ball (φ y) r ∈ 𝓝 y :=
      (φ.isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ y, mem_ball_self (lt_min hε hδ)⟩
    obtain ⟨w, ⟨hws, hwb⟩, hwA⟩ := mem_closure_iff_nhds.1 hyA _ hN
    have hzero : d =ᶠ[𝓝 (φ w)] 0 := by
      filter_upwards [(φ.tendsto_symm hws).eventually hwA.2] with z hz
      simp [d, hz]
    have hfin := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hball (ball_subset_ball (min_le_left _ _) hz)) (convex_ball _ r).isPreconnected
      hwb hzero
    filter_upwards [hN] with x hx
    have := hfin hx.2
    simpa [d, φ.left_inv hx.1, sub_eq_zero] using this
  have hsub : W ⊆ A := by
    intro y hy
    by_contra hyA
    obtain ⟨w, -, hw1, hw2⟩ := hWc A (W \ closure A) hAo (hW.sdiff isClosed_closure)
      (fun z hz => (em (z ∈ closure A)).imp (hcl z hz) (fun h => ⟨hz, h⟩))
      ⟨a, ha, ha, he⟩ ⟨y, hy, hy, fun h => hyA (hcl y hy h)⟩
    exact hw2.2 (subset_closure hw1)
  exact fun y hy => (hsub hy).2.self_of_nhds

/-- Two holomorphic functions of equal modulus on a connected open set differ by a constant
factor of modulus one. -/
theorem exists_eqOn_const_mul (hW : IsOpen W) (hWc : IsPreconnected W)
    (h₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₁ W) (h₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F₂ W) {a : S}
    (ha : a ∈ W) (ha₀ : F₁ a ≠ 0) (hn : ∀ᶠ y in 𝓝 a, ‖F₂ y‖ = ‖F₁ y‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn F₂ (fun y => c * F₁ y) W := by
  set φ := chartAt ℂ a
  have haa : φ.symm (φ a) = a := φ.left_inv (mem_chart_source ℂ a)
  set R := fun z => F₂ (φ.symm z) / F₁ (φ.symm z)
  have hR : AnalyticAt ℂ R (φ a) :=
    (analyticAt_chartAt h₂ hW ha).div (analyticAt_chartAt h₁ hW ha) (by rwa [haa])
  have hne : ∀ᶠ y in 𝓝 a, F₁ y ≠ 0 :=
    (h₁.continuousOn.continuousAt (hW.mem_nhds ha)).eventually_ne ha₀
  have hRn : ∀ᶠ z in 𝓝 (φ a), ‖R z‖ = 1 := by
    filter_upwards [(φ.tendsto_symm (mem_chart_source ℂ a)).eventually (hn.and hne)] with z hz
    rw [norm_div, hz.1, div_self (norm_ne_zero_iff.2 hz.2)]
  refine ⟨R (φ a), hRn.self_of_nhds, eqOn_of_eventuallyEq hW hWc h₂
    (mdifferentiableOn_const.mul h₁) ha ?_⟩
  rcases hR.eventually_constant_or_nhds_le_map_nhds with hc | hle
  · filter_upwards [(φ.continuousAt (mem_chart_source ℂ a)).eventually hc, hne,
      φ.open_source.mem_nhds (mem_chart_source ℂ a)] with y hy h1 h2
    simp only [R, φ.left_inv h2] at hy
    show F₂ y = R (φ a) * F₁ y
    rw [show R (φ a) = F₂ (φ.symm (φ a)) / F₁ (φ.symm (φ a)) from rfl, ← hy, div_mul_cancel₀ _ h1]
  · exfalso
    have h1 : ∀ᶠ v in 𝓝 (R (φ a)), ‖v‖ = 1 := hle (Filter.mem_map.2 hRn)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
    have hv : R (φ a) * (1 + (δ / 2 : ℝ)) ∈ ball (R (φ a)) δ := by
      rw [mem_ball, dist_eq_norm, mul_add, mul_one, add_sub_cancel_left, norm_mul,
        hRn.self_of_nhds, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have h2 : ‖R (φ a) * (1 + (δ / 2 : ℝ))‖ = 1 := hb hv
    rw [norm_mul, hRn.self_of_nhds, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith

/-- **Holomorphic functions with given modulus on a plane**: if near every point there is a
holomorphic function with modulus `E`, then there is one on any image of the plane under an open
embedding on which `E` does not vanish everywhere. -/
theorem exists_global_of_local {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {E : S → ℝ}
    (hloc : ∀ x, ∃ (N : Set S) (F : S → ℂ), IsOpen N ∧ ψ x ∈ N ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N ∧ ∀ y ∈ N, ‖F y‖ = E y)
    (hE : ∀ V : Set S, IsOpen V → V ⊆ range ψ → V.Nonempty → ∃ a ∈ V, E a ≠ 0) :
    ∃ F : S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (range ψ) ∧ ∀ y ∈ range ψ, ‖F y‖ = E y := by
  classical
  set Good := fun A : Set ℂ => ∃ F : S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (ψ '' A) ∧
    ∀ y ∈ ψ '' A, ‖F y‖ = E y
  have mono : ∀ {A B : Set ℂ}, A ⊆ B → Good B → Good A := fun h ⟨F, h1, h2⟩ =>
    ⟨F, h1.mono (image_mono h), fun y hy => h2 y (image_mono h hy)⟩
  have himg : ∀ {A : Set ℂ}, IsPreconnected A → IsPreconnected (ψ '' A) := fun h =>
    h.image _ hψ.continuous.continuousOn
  have hnorm : ∀ {V : Set S} {G₁ G₂ : S → ℂ}, IsOpen V → V ⊆ range ψ → IsPreconnected V →
      V.Nonempty → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G₁ V → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G₂ V →
      (∀ y ∈ V, ‖G₁ y‖ = E y) → (∀ y ∈ V, ‖G₂ y‖ = E y) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn G₂ (fun y => c * G₁ y) V := by
    intro V G₁ G₂ hVo hVs hVc hVne h1 h2 e1 e2
    obtain ⟨a, ha, hEa⟩ := hE V hVo hVs hVne
    exact exists_eqOn_const_mul hVo hVc h1 h2 ha (fun h => hEa (by rw [← e1 a ha, h, norm_zero]))
      (Filter.eventually_of_mem (hVo.mem_nhds ha) fun y hy => (e2 y hy).trans (e1 y hy).symm)
  -- two good sets with connected intersection
  have glue : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → (A ∩ B).Nonempty → IsPreconnected (A ∩ B) →
      Good A → Good B → Good (A ∪ B) := by
    rintro A B hA hB hne hc ⟨FA, hFA, eA⟩ ⟨FB, hFB, eB⟩
    obtain ⟨c, hc1, hce⟩ := hnorm (hψ.isOpenMap _ (hA.inter hB)) (image_subset_range _ _) (himg hc)
      (hne.image _) (hFB.mono (image_mono inter_subset_right))
      (hFA.mono (image_mono inter_subset_left)) (fun y hy => eB y (image_mono inter_subset_right hy))
      (fun y hy => eA y (image_mono inter_subset_left hy))
    set G := (ψ '' A).piecewise FA fun y => c * FB y
    have hGA : EqOn G FA (ψ '' A) := fun y hy => piecewise_eq_of_mem _ _ _ hy
    have hGB : EqOn G (fun y => c * FB y) (ψ '' B) := by
      intro y hy
      by_cases hyA : y ∈ ψ '' A
      · rw [hGA hyA]; exact hce (by rw [image_inter hψ.injective]; exact ⟨hyA, hy⟩)
      · exact piecewise_eq_of_notMem _ _ _ hyA
    refine ⟨G, ?_, ?_⟩
    · rw [image_union]
      intro y hy
      rcases hy with hy | hy
      · exact ((hFA.congr hGA y hy).mdifferentiableAt ((hψ.isOpenMap _ hA).mem_nhds hy))
          |>.mdifferentiableWithinAt
      · exact (((mdifferentiableOn_const.mul hFB).congr hGB y hy).mdifferentiableAt
          ((hψ.isOpenMap _ hB).mem_nhds hy)) |>.mdifferentiableWithinAt
    · rw [image_union]
      rintro y (hy | hy)
      · rw [hGA hy]; exact eA y hy
      · rw [hGB hy, norm_mul, hc1, one_mul]; exact eB y hy
  -- every bounded rectangle is good
  have hconv : ∀ a b c d : ℝ, Convex ℝ (Ioo a b ×ℂ Ioo c d) := fun a b c d =>
    ((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo c d).linear_preimage Complex.imLm)
  have hopen : ∀ a b c d : ℝ, IsOpen (Ioo a b ×ℂ Ioo c d) := fun a b c d =>
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hrect : ∀ a b c d : ℝ, Good (Ioo a b ×ℂ Ioo c d) := by
    intro a b c d
    choose N G hNo hxN hG hGE using hloc
    obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric
      (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Icc a b ×ℂ Icc c d))
      (c := fun x => ψ ⁻¹' N x) (fun x => (hNo x).preimage hψ.continuous)
      (fun x _ => mem_iUnion.2 ⟨x, hxN x⟩)
    set h := δ / 4 with hhd
    have hh : 0 < h := by positivity
    have small : ∀ x₀ y₀ : ℝ,
        Good ((Ioo a b ∩ Ioo x₀ (x₀ + 2 * h)) ×ℂ (Ioo c d ∩ Ioo y₀ (y₀ + 2 * h))) := by
      intro x₀ y₀
      rcases ((Ioo a b ∩ Ioo x₀ (x₀ + 2 * h)) ×ℂ (Ioo c d ∩ Ioo y₀ (y₀ + 2 * h))).eq_empty_or_nonempty
        with he | ⟨z, hz⟩
      · rw [he]; exact ⟨fun _ => 0, by rw [image_empty]; exact mdifferentiableOn_empty, by simp⟩
      · obtain ⟨i, hi⟩ := hL z ⟨Ioo_subset_Icc_self hz.1.1, Ioo_subset_Icc_self hz.2.1⟩
        have hsub : ∀ w ∈ (Ioo a b ∩ Ioo x₀ (x₀ + 2 * h)) ×ℂ (Ioo c d ∩ Ioo y₀ (y₀ + 2 * h)),
            ψ w ∈ N i := by
          intro w hw
          refine hi ?_
          rw [mem_ball, dist_eq_norm]
          refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
          have e1 : |(w - z).re| < 2 * h := abs_lt.2 ⟨by
            simp only [sub_re]; linarith [hw.1.2.1, hz.1.2.2], by
            simp only [sub_re]; linarith [hw.1.2.2, hz.1.2.1]⟩
          have e2 : |(w - z).im| < 2 * h := abs_lt.2 ⟨by
            simp only [sub_im]; linarith [hw.2.2.1, hz.2.2.2], by
            simp only [sub_im]; linarith [hw.2.2.2, hz.2.2.1]⟩
          linarith [hhd]
        refine ⟨G i, (hG i).mono ?_, fun y hy => hGE i y ?_⟩
        · rintro _ ⟨w, hw, rfl⟩; exact hsub w hw
        · obtain ⟨w, hw, rfl⟩ := hy; exact hsub w hw
    have row : ∀ y₀ : ℝ, ∀ n : ℕ,
        Good ((Ioo a b ∩ Ioo a (a + 2 * h + n * h)) ×ℂ (Ioo c d ∩ Ioo y₀ (y₀ + 2 * h))) := by
      intro y₀ n
      induction n with
      | zero => simpa using small a y₀
      | succ n ih =>
        set B := (Ioo a b ∩ Ioo (a + (n + 1) * h) (a + (n + 1) * h + 2 * h)) ×ℂ
          (Ioo c d ∩ Ioo y₀ (y₀ + 2 * h))
        rcases B.eq_empty_or_nonempty with he | ⟨z, hz⟩
        · refine mono (fun w hw => ?_) ih
          refine ⟨⟨hw.1.1, hw.1.2.1, ?_⟩, hw.2⟩
          by_contra hlt
          rw [not_lt] at hlt
          have h2 := hw.1.2.2
          push_cast at h2
          exact (he ▸ notMem_empty w : w ∉ B) ⟨⟨hw.1.1, by linarith, by linarith⟩, hw.2⟩
        · refine mono (fun w hw => ?_) (glue ?_ ?_ ⟨(⟨(a + (n + 1) * h +
            min b (a + (n + 2) * h)) / 2, z.im⟩ : ℂ), ?_, ?_⟩ ?_ ih (small (a + (n + 1) * h) y₀))
          · rcases lt_or_ge w.re (a + 2 * h + n * h) with h1 | h1
            · exact Or.inl ⟨⟨hw.1.1, hw.1.2.1, h1⟩, hw.2⟩
            · have h2 := hw.1.2.2
              push_cast at h2
              exact Or.inr ⟨⟨hw.1.1, by linarith, by linarith⟩, hw.2⟩
          · exact (isOpen_Ioo.inter isOpen_Ioo).reProdIm (isOpen_Ioo.inter isOpen_Ioo)
          · exact (isOpen_Ioo.inter isOpen_Ioo).reProdIm (isOpen_Ioo.inter isOpen_Ioo)
          · have h1 := hz.1.2.1
            have h2 := hz.1.1.2
            have h3 : a + (n + 1) * h < min b (a + (n + 2) * h) := lt_min (by linarith) (by linarith)
            have h4 := min_le_left b (a + (n + 2) * h)
            have h5 := min_le_right b (a + (n + 2) * h)
            have h6 : (0 : ℝ) ≤ n * h := by positivity
            exact ⟨⟨⟨by simp only; linarith, by simp only; linarith⟩,
              by simp only; linarith, by simp only; linarith⟩, hz.2⟩
          · have h1 := hz.1.2.1
            have h2 := hz.1.1.2
            have h3 : a + (n + 1) * h < min b (a + (n + 2) * h) := lt_min (by linarith) (by linarith)
            have h4 := min_le_left b (a + (n + 2) * h)
            have h5 := min_le_right b (a + (n + 2) * h)
            have h6 : (0 : ℝ) ≤ n * h := by positivity
            exact ⟨⟨⟨by simp only; linarith, by simp only; linarith⟩,
              by simp only; linarith, by simp only; linarith⟩, hz.2⟩
          · simp only [Ioo_inter_Ioo]
            exact ((hconv _ _ _ _).inter (hconv _ _ _ _)).isPreconnected
    have strip : ∀ y₀ : ℝ, Good (Ioo a b ×ℂ (Ioo c d ∩ Ioo y₀ (y₀ + 2 * h))) := by
      intro y₀
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / h)
      rw [div_lt_iff₀ hh] at hn
      refine mono ?_ (row y₀ n)
      intro w hw
      refine ⟨⟨hw.1, hw.1.1, ?_⟩, hw.2⟩
      linarith [hw.1.2]
    have col : ∀ n : ℕ, Good (Ioo a b ×ℂ (Ioo c d ∩ Ioo c (c + 2 * h + n * h))) := by
      intro n
      induction n with
      | zero => simpa using strip c
      | succ n ih =>
        set B := Ioo a b ×ℂ (Ioo c d ∩ Ioo (c + (n + 1) * h) (c + (n + 1) * h + 2 * h))
        rcases B.eq_empty_or_nonempty with he | ⟨z, hz⟩
        · refine mono (fun w hw => ?_) ih
          refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
          by_contra hlt
          rw [not_lt] at hlt
          have h2 := hw.2.2.2
          push_cast at h2
          exact (he ▸ notMem_empty w : w ∉ B) ⟨hw.1, hw.2.1, by linarith, by linarith⟩
        · refine mono (fun w hw => ?_) (glue ?_ ?_ ⟨(⟨z.re, (c + (n + 1) * h +
            min d (c + (n + 2) * h)) / 2⟩ : ℂ), ?_, ?_⟩ ?_ ih (strip (c + (n + 1) * h)))
          · rcases lt_or_ge w.im (c + 2 * h + n * h) with h1 | h1
            · exact Or.inl ⟨hw.1, hw.2.1, hw.2.2.1, h1⟩
            · have h2 := hw.2.2.2
              push_cast at h2
              exact Or.inr ⟨hw.1, hw.2.1, by linarith, by linarith⟩
          · exact isOpen_Ioo.reProdIm (isOpen_Ioo.inter isOpen_Ioo)
          · exact isOpen_Ioo.reProdIm (isOpen_Ioo.inter isOpen_Ioo)
          · have h1 := hz.2.2.1
            have h2 := hz.2.1.2
            have h3 : c + (n + 1) * h < min d (c + (n + 2) * h) := lt_min (by linarith) (by linarith)
            have h4 := min_le_left d (c + (n + 2) * h)
            have h5 := min_le_right d (c + (n + 2) * h)
            have h6 : (0 : ℝ) ≤ n * h := by positivity
            exact ⟨hz.1, ⟨by simp only; linarith, by simp only; linarith⟩,
              by simp only; linarith, by simp only; linarith⟩
          · have h1 := hz.2.2.1
            have h2 := hz.2.1.2
            have h3 : c + (n + 1) * h < min d (c + (n + 2) * h) := lt_min (by linarith) (by linarith)
            have h4 := min_le_left d (c + (n + 2) * h)
            have h5 := min_le_right d (c + (n + 2) * h)
            have h6 : (0 : ℝ) ≤ n * h := by positivity
            exact ⟨hz.1, ⟨by simp only; linarith, by simp only; linarith⟩,
              by simp only; linarith, by simp only; linarith⟩
          · simp only [Ioo_inter_Ioo]
            exact ((hconv _ _ _ _).inter (hconv _ _ _ _)).isPreconnected
    obtain ⟨n, hn⟩ := exists_nat_gt ((d - c) / h)
    rw [div_lt_iff₀ hh] at hn
    refine mono ?_ (col n)
    intro w hw
    refine ⟨hw.1, hw.2, hw.2.1, ?_⟩
    linarith [hw.2.2]
  -- the exhaustion
  set Q := fun n : ℕ => Ioo (-(n : ℝ) - 1) (n + 1) ×ℂ Ioo (-(n : ℝ) - 1) (n + 1)
  have hQ : ∀ {m n}, m ≤ n → Q m ⊆ Q n := fun {m n} h z hz => by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hcov : ∀ z, ∃ n, z ∈ Q n := by
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt (|z.re| + |z.im|)
    have := abs_nonneg z.re
    have := abs_nonneg z.im
    exact ⟨n, ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩,
      ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩⟩
  have hQc : ∀ n, IsPreconnected (Q n) := fun n => (hconv _ _ _ _).isPreconnected
  have h0Q : (0 : ℂ) ∈ Q 0 := ⟨by simp, by simp⟩
  obtain ⟨a, haQ, hEa⟩ := hE _ (hψ.isOpenMap _ (hopen _ _ _ _) : IsOpen (ψ '' Q 0))
    (image_subset_range _ _) ⟨ψ 0, 0, h0Q, rfl⟩
  have hH : ∀ n, ∃ H : S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (ψ '' Q n) ∧
      (∀ y ∈ ψ '' Q n, ‖H y‖ = E y) ∧ H a = E a := by
    intro n
    obtain ⟨G, hG, hGE⟩ := hrect (-(n : ℝ) - 1) (n + 1) (-(n : ℝ) - 1) (n + 1)
    have ha : a ∈ ψ '' Q n := image_mono (hQ (Nat.zero_le n)) haQ
    have hGa : G a ≠ 0 := fun h => hEa (by rw [← hGE a ha, h, norm_zero])
    have hE0 : 0 ≤ E a := hGE a ha ▸ norm_nonneg _
    refine ⟨fun y => (E a / G a : ℂ) * G y, mdifferentiableOn_const.mul hG, fun y hy => ?_,
      div_mul_cancel₀ _ hGa⟩
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE0, ← hGE a ha,
      div_self (norm_ne_zero_iff.2 hGa), one_mul]
    exact hGE y hy
  choose H hHd hHE hHa using hH
  have hagree : ∀ {m n}, m ≤ n → EqOn (H n) (H m) (ψ '' Q m) := by
    intro m n hmn
    obtain ⟨c, -, hce⟩ := hnorm (hψ.isOpenMap _ (hopen _ _ _ _)) (image_subset_range _ _)
      (himg (hQc m)) ⟨ψ 0, 0, hQ (Nat.zero_le m) h0Q, rfl⟩ (hHd m)
      ((hHd n).mono (image_mono (hQ hmn))) (hHE m) (fun y hy => hHE n y (image_mono (hQ hmn) hy))
    have ha : a ∈ ψ '' Q m := image_mono (hQ (Nat.zero_le m)) haQ
    have h1 := hce ha
    simp only [hHa] at h1
    have hc1 : c = 1 := by
      have : (E a : ℂ) * (c - 1) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (Complex.ofReal_eq_zero.1 h) hEa
      · exact sub_eq_zero.1 h
    intro y hy
    simpa [hc1] using hce hy
  have hex : ∀ y ∈ range ψ, ∃ n, y ∈ ψ '' Q n := by
    rintro _ ⟨z, rfl⟩; obtain ⟨n, hn⟩ := hcov z; exact ⟨n, z, hn, rfl⟩
  set F := fun y => if h : ∃ n, y ∈ ψ '' Q n then H (Nat.find h) y else 0
  have hF : ∀ n, EqOn F (H n) (ψ '' Q n) := by
    intro n y hy
    have h : ∃ m, y ∈ ψ '' Q m := ⟨n, hy⟩
    simp only [F, dif_pos h]
    exact (hagree (Nat.find_min' h hy) (Nat.find_spec h)).symm
  refine ⟨F, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨n, hn⟩ := hex y hy
    exact (((hHd n).congr (hF n)) y hn |>.mdifferentiableAt
      ((hψ.isOpenMap _ (hopen _ _ _ _)).mem_nhds hn)).mdifferentiableWithinAt
  · obtain ⟨n, hn⟩ := hex y hy
    rw [hF n hn]; exact hHE n y hn

variable [PreconnectedSpace S]

/-- **The Riemann map** of a plane-like domain with barriers at its boundary points. -/
theorem exists_biholomorphic_ball {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ)
    (hUne : closure (range ψ) ≠ univ) (hUc : IsCompact (closure (range ψ)))
    (hbar : ∀ ζ ∈ frontier (range ψ), ∃ b : S → ℝ, ContinuousOn b (range ψ) ∧
      (∀ x ∈ range ψ, 0 < b x) ∧ SupportedAbove (range ψ) b ∧ Tendsto b (𝓝[range ψ] ζ) (𝓝 0)) :
    ∃ F : S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (range ψ) ∧ BijOn F (range ψ) (ball 0 1) ∧
      ∀ ζ ∈ frontier (range ψ), Tendsto (fun x => ‖F x‖) (𝓝[range ψ] ζ) (𝓝 1) := by
  classical
  set U := range ψ
  have hU : IsOpen U := hψ.isOpenMap.isOpen_range
  have hUp : IsPreconnected U := isPreconnected_range hψ.continuous
  -- the functions attached to a point
  have hmap : ∀ p ∈ U, ∃ (g : S → ℝ) (F : S → ℂ), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F U ∧ F p = 0 ∧
      (∀ x ∈ U, x ≠ p → F x ≠ 0 ∧ Real.log ‖F x‖ = -g x ∧ 0 < g x) ∧
      HarmonicInCharts g (U \ {p}) ∧ (∀ ζ ∈ frontier U, Tendsto g (𝓝[U] ζ) (𝓝 0)) ∧
      ∀ G : S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G U → G p = 0 → (∀ x ∈ U, ‖G x‖ < 1) →
        ∀ x ∈ U, G x ≠ 0 → g x ≤ -Real.log ‖G x‖ := by
    intro p hp
    obtain ⟨g, hgH, hgpos, ⟨h, hh, hpole⟩, hg0, hmin⟩ := exists_green hU hUp hUne hbar hp
    set E := fun y => if y = p then 0 else Real.exp (-g y) with hE
    have hloc : ∀ x, ∃ (N : Set S) (F : S → ℂ), IsOpen N ∧ ψ x ∈ N ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N ∧ ∀ y ∈ N, ‖F y‖ = E y := by
      intro x
      set φ := chartAt ℂ (ψ x)
      have hxx : φ.symm (φ (ψ x)) = ψ x := φ.left_inv (mem_chart_source ℂ _)
      by_cases hxp : ψ x = p
      · have hhev := hh.eventually
        obtain ⟨H, hH, hHe⟩ : ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), (H z).re = h z := by
          obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hhev
          obtain ⟨H, hH, hHe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
            (show HarmonicOnNhd h (ball (chartAt ℂ p p) ε) from fun z hz => hsub hz)
          exact ⟨H, hH _ (mem_ball_self hε), eventually_of_mem (ball_mem_nhds _ hε) fun z hz => hHe hz⟩
        set φ' := chartAt ℂ p
        set z₀ := φ' p
        have hev : ∀ᶠ z in 𝓝 z₀, (H z).re = h z ∧ (z ≠ z₀ →
            g (φ'.symm z) = h z - Real.log ‖z - z₀‖) ∧ z ∈ φ'.target ∧ AnalyticAt ℂ H z :=
          hHe.and ((eventually_nhdsWithin_iff.1 hpole).and
            ((Filter.eventually_of_mem (φ'.open_target.mem_nhds (mem_chart_target ℂ p))
              fun _ hz => hz).and hH.eventually_analyticAt))
        obtain ⟨T, hT, hTo, hz₀T⟩ := _root_.eventually_nhds_iff.1 hev
        refine ⟨φ'.source ∩ φ' ⁻¹' T, fun y => (φ' y - z₀) * Complex.exp (-H (φ' y)),
          φ'.isOpen_inter_preimage hTo, by rw [hxp]; exact ⟨mem_chart_source ℂ p, hz₀T⟩,
          fun y hy => ?_, fun y hy => ?_⟩
        · obtain ⟨-, -, -, hHy⟩ := hT _ hy.2
          have hd : DifferentiableAt ℂ (fun z => (z - z₀) * Complex.exp (-H z)) (φ' y) := by
            have := hHy.differentiableAt
            fun_prop
          exact ((mdifferentiableAt_iff_differentiableAt.2 hd).comp y
            (mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hy.1)).mdifferentiableWithinAt
        · obtain ⟨e1, e2, -, -⟩ := hT _ hy.2
          rw [norm_mul, Complex.norm_exp, neg_re, e1]
          by_cases hyp : y = p
          · simp [hE, hyp, z₀]
          · have hne : φ' y ≠ z₀ := fun e => hyp (φ'.injOn hy.1 (mem_chart_source ℂ p) e)
            have e3 := e2 hne
            rw [φ'.left_inv hy.1] at e3
            simp only [hE, if_neg hyp, e3]
            rw [← Real.exp_log (norm_pos_iff.2 (sub_ne_zero.2 hne)), ← Real.exp_add,
              Real.log_exp]
            ring_nf
      · have hg1 := hgH.harmonicAt (ψ x) (mem_chart_target ℂ _) (by rw [hxx]; exact ⟨⟨x, rfl⟩, hxp⟩)
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hg1.eventually
        obtain ⟨H, hH, hHe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
          (show HarmonicOnNhd (fun w => g (φ.symm w)) (ball (φ (ψ x)) ε) from fun z hz => hsub hz)
        refine ⟨(φ.source ∩ φ ⁻¹' ball (φ (ψ x)) ε) \ {p}, fun y => Complex.exp (-H (φ y)),
          (φ.isOpen_inter_preimage isOpen_ball).sdiff isClosed_singleton,
          ⟨⟨mem_chart_source ℂ _, mem_ball_self hε⟩, hxp⟩, fun y hy => ?_, fun y hy => ?_⟩
        · have hd : DifferentiableAt ℂ (fun z => Complex.exp (-H z)) (φ y) := by
            have := (hH _ hy.1.2).differentiableAt
            fun_prop
          exact ((mdifferentiableAt_iff_differentiableAt.2 hd).comp y
            (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hy.1.1)).mdifferentiableWithinAt
        · have := hHe hy.1.2
          simp only [φ.left_inv hy.1.1] at this
          rw [Complex.norm_exp, neg_re, this]
          simp [hE, show y ≠ p from hy.2]
    have hEne : ∀ V : Set S, IsOpen V → V ⊆ range ψ → V.Nonempty → ∃ a ∈ V, E a ≠ 0 := by
      intro V hV hVU hVne
      by_cases hV1 : ∃ a ∈ V, a ≠ p
      · obtain ⟨a, ha, hap⟩ := hV1
        exact ⟨a, ha, by simp [hE, hap, (Real.exp_pos _).ne']⟩
      · exfalso
        rw [not_exists] at hV1
        have hsing : V = {p} := by
          refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨hVne, fun a ha => ?_⟩
          by_contra h; exact hV1 a ⟨ha, h⟩
        have h1 : IsOpen (ψ ⁻¹' {p}) := hsing ▸ hV.preimage hψ.continuous
        obtain ⟨z, hz⟩ := hp
        have h2 : ψ ⁻¹' {p} = {z} := by
          ext w; simp [← hz, hψ.injective.eq_iff]
        rw [h2] at h1
        exact not_isOpen_singleton z h1
    obtain ⟨F, hF, hFE⟩ := exists_global_of_local hψ hloc hEne
    refine ⟨g, F, hF, ?_, fun x hx hxp => ?_, hgH, hg0, hmin⟩
    · simpa [hE] using hFE p hp
    · have h1 : ‖F x‖ = Real.exp (-g x) := by simpa [hE, hxp] using hFE x hx
      exact ⟨norm_pos_iff.1 (h1 ▸ Real.exp_pos _), by rw [h1, Real.log_exp], hgpos x ⟨hx, hxp⟩⟩
  choose! g F hFd hF0 hFv hgH hg0 hmin using hmap
  obtain ⟨p, hp⟩ : U.Nonempty := range_nonempty ψ
  have hball : ∀ q ∈ U, ∀ x ∈ U, ‖F q x‖ < 1 := by
    intro q hq x hx
    rcases eq_or_ne x q with rfl | hne
    · rw [hF0 x hq]; simp
    · obtain ⟨h1, h2, h3⟩ := hFv q hq x hx hne
      exact (Real.log_neg_iff (norm_pos_iff.2 h1)).1 (by linarith)
  -- the Green function is symmetric and the map is injective
  have key : ∀ q ∈ U, ∀ r ∈ U, r ≠ q → g r q ≤ g q r ∧
      (g q r = g r q → ∀ x ∈ U, F q x = F q r → x = r) := by
    intro q hq r hr hne
    set a := F q r with ha
    have haa : ‖a‖ < 1 := hball q hq r hr
    have hden : ∀ x ∈ U, 1 - (starRingEnd ℂ) a * F q x ≠ 0 := fun x hx h => by
      have h1 : ‖(starRingEnd ℂ) a * F q x‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [hball q hq x hx, norm_nonneg a, norm_nonneg (F q x)]
    set G := fun x => (F q x - a) / (1 - (starRingEnd ℂ) a * F q x) with hG
    have hGd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G U := by
      intro x hx
      have hx' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F q) x :=
        (hFd q hq x hx).mdifferentiableAt (hU.mem_nhds hx)
      have hd : DifferentiableAt ℂ (fun z => (z - a) / (1 - (starRingEnd ℂ) a * z)) (F q x) :=
        DifferentiableAt.div (by fun_prop) (by fun_prop) (hden x hx)
      exact ((mdifferentiableAt_iff_differentiableAt.2 hd).comp x hx').mdifferentiableWithinAt
    have hG1 : ∀ x ∈ U, ‖G x‖ < 1 := by
      intro x hx
      have h1 := hball q hq x hx
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hden x hx))]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      have e1 : a.re * a.re + a.im * a.im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
      have e2 : (F q x).re * (F q x).re + (F q x).im * (F q x).im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (F q x)]
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, mul_re,
        mul_im, conj_re, conj_im]
      nlinarith [mul_pos (sub_pos.2 e1) (sub_pos.2 e2)]
    have hGr : G r = 0 := by simp [hG, ha]
    have hGq : ‖G q‖ = ‖a‖ := by simp [hG, hF0 q hq]
    obtain ⟨ha1, ha2, -⟩ := hFv q hq r hr hne
    have hGq0 : G q ≠ 0 := norm_ne_zero_iff.1 (hGq ▸ norm_ne_zero_iff.2 ha1)
    have h1 := hmin r hr G hGd hGr hG1 q hq hGq0
    rw [hGq, ha2, neg_neg] at h1
    refine ⟨h1, fun heq x hx hxr => ?_⟩
    -- the two logarithms agree near `q`, so `G` is a multiple of `F r`
    set W := {y ∈ U | G y ≠ 0 ∧ y ≠ r}
    have hWo : IsOpen W := by
      have : W = (U ∩ G ⁻¹' {0}ᶜ) \ {r} := by
        ext y
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
      rw [this]
      exact (hGd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).sdiff
        isClosed_singleton
    have hqW : q ∈ W := ⟨hq, hGq0, hne.symm⟩
    have hdh : HarmonicInCharts (fun y => g r y + Real.log ‖G y‖) W :=
      ((hgH r hr).mono fun y hy => ⟨hy.1, hy.2.2⟩).add
        (harmonicInCharts_log_norm (hGd.mono fun y hy => hy.1) hWo fun y hy => hy.2.1)
    have hd0 : g r q + Real.log ‖G q‖ = 0 := by rw [hGq, ha2, heq]; ring
    have hmax : IsLocalMax (fun y => g r y + Real.log ‖G y‖) q := by
      filter_upwards [hWo.mem_nhds hqW] with y hy
      rw [hd0]
      linarith [hmin r hr G hGd hGr hG1 y hy.1 hy.2.1]
    have hn : ∀ᶠ y in 𝓝 q, ‖G y‖ = ‖F r y‖ := by
      filter_upwards [hdh.eventuallyEq_of_isLocalMax hqW hmax, hWo.mem_nhds hqW] with y h2 h3
      obtain ⟨h4, h5, -⟩ := hFv r hr y h3.1 h3.2.2
      have h6 : Real.log ‖G y‖ = Real.log ‖F r y‖ := by linarith
      exact Real.log_injOn_pos (norm_pos_iff.2 h3.2.1) (norm_pos_iff.2 h4) h6
    obtain ⟨c, hc, hce⟩ := exists_eqOn_const_mul hU hUp (hFd r hr) hGd hq
      (hFv r hr q hq hne.symm).1 hn
    by_contra hxr'
    have h7 : G x = 0 := by simp [hG, hxr, ha]
    have h8 := hce hx
    rw [h7] at h8
    rcases mul_eq_zero.1 h8.symm with h | h
    · simp [h] at hc
    · exact (hFv r hr x hx hxr').1 h
  have hinj : InjOn (F p) U := by
    intro x hx y hy hxy
    rcases eq_or_ne y p with rfl | hyne
    · by_contra hxy'
      exact (hFv y hy x hx hxy').1 (hxy.trans (hF0 y hy))
    · exact (key p hp y hy hyne).2 (le_antisymm ((key y hy p hp hyne.symm).1)
        ((key p hp y hy hyne).1)) x hx hxy
  have hnorm1 : ∀ ζ ∈ frontier U, Tendsto (fun x => ‖F p x‖) (𝓝[U] ζ) (𝓝 1) := by
    intro ζ hζ
    have hζU : ζ ∉ U := (hU.frontier_eq ▸ hζ).2
    have h1 : Tendsto (fun x => Real.exp (-g p x)) (𝓝[U] ζ) (𝓝 1) := by
      simpa [Function.comp_def] using ((Real.continuous_exp.tendsto _).comp (hg0 p hp ζ hζ).neg)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (fun h : ζ = p => hζU (h ▸ hp)))] with x hx hxp
    obtain ⟨h2, h3, -⟩ := hFv p hp x hx hxp
    rw [← h3, Real.exp_log (norm_pos_iff.2 h2)]
  refine ⟨F p, hFd p hp, ⟨fun x hx => mem_ball_zero_iff.2 (hball p hp x hx), hinj, ?_⟩, hnorm1⟩
  -- the image is open and closed in the disc
  have hopenim : IsOpen (F p '' U) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    set φ := chartAt ℂ x
    have hxx : φ.symm (φ x) = x := φ.left_inv (mem_chart_source ℂ x)
    have hN : ∀ᶠ z in 𝓝 (φ x), φ.symm z ∈ U ∧ z ∈ φ.target :=
      (((φ.tendsto_symm (mem_chart_source ℂ x)).eventually (hU.mem_nhds hx))).and
        (φ.open_target.mem_nhds (mem_chart_target ℂ x))
    rcases (analyticAt_chartAt (hFd p hp) hU hx).eventually_constant_or_nhds_le_map_nhds with
      hc | hle
    · exfalso
      obtain ⟨T, hT, hTo, hxT⟩ := _root_.eventually_nhds_iff.1 (hc.and hN)
      obtain ⟨z, hz, hzne⟩ : ∃ z ∈ T, z ≠ φ x := by
        by_contra h
        simp only [not_exists, not_and, not_not] at h
        exact not_isOpen_singleton (φ x)
          ((Set.eq_singleton_iff_unique_mem.2 ⟨hxT, h⟩ : T = {φ x}) ▸ hTo)
      obtain ⟨h1, h2, h3⟩ := hT z hz
      rw [hxx] at h1
      exact hzne ((φ.right_inv h3).symm.trans (congrArg φ (hinj h2 hx h1)))
    · rw [hxx] at hle
      exact hle (Filter.mem_map.2 (hN.mono fun z hz => ⟨_, hz.1, rfl⟩))
  have hclosed : ∀ v ∈ ball (0 : ℂ) 1, v ∈ closure (F p '' U) → v ∈ F p '' U := by
    intro v hv hvc
    have hne : (comap (F p) (𝓝 v) ⊓ 𝓟 U).NeBot := by
      refine Filter.inf_principal_neBot_iff.2 fun s hs => ?_
      obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hs
      obtain ⟨_, hu, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hvc t ht
      exact ⟨x, hts hu, hx⟩
    obtain ⟨x, hx, hcl⟩ := hUc (f := comap (F p) (𝓝 v) ⊓ 𝓟 U)
      (inf_le_right.trans (principal_mono.2 subset_closure))
    have hcl' : (comap (F p) (𝓝 v) ⊓ 𝓝[U] x).NeBot := by
      have h := hcl.neBot
      have he : 𝓝 x ⊓ (comap (F p) (𝓝 v) ⊓ 𝓟 U) = comap (F p) (𝓝 v) ⊓ 𝓝[U] x := by
        rw [nhdsWithin]; ac_rfl
      rwa [he] at h
    have ht : Tendsto (F p) (comap (F p) (𝓝 v) ⊓ 𝓝[U] x) (𝓝 v) :=
      tendsto_comap.mono_left inf_le_left
    by_cases hxU : x ∈ U
    · exact ⟨x, hxU, tendsto_nhds_unique
        (((hFd p hp).continuousOn x hxU).tendsto.mono_left inf_le_right) ht⟩
    · exfalso
      have := tendsto_nhds_unique ((hnorm1 x (hU.frontier_eq ▸ ⟨hx, hxU⟩)).mono_left inf_le_right)
        ht.norm
      rw [mem_ball_zero_iff] at hv
      linarith
  intro w hw
  by_contra hwi
  obtain ⟨v, -, hv1, hv2⟩ := (convex_ball (0 : ℂ) 1).isPreconnected (F p '' U)
    (ball 0 1 \ closure (F p '' U)) hopenim (isOpen_ball.sdiff isClosed_closure) (fun v hv =>
      (em (v ∈ closure (F p '' U))).imp (hclosed v hv) fun h => ⟨hv, h⟩)
    ⟨0, mem_ball_self one_pos, p, hp, hF0 p hp⟩
    ⟨w, hw, hw, fun hwc => hwi (hclosed w hw hwc)⟩
  exact hv2.2 (subset_closure hv1)

end FloerAnalysis
