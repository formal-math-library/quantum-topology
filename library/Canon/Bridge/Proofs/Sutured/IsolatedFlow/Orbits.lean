/-
Orbits of a field on a manifold without boundary and the discs at zeros inside a side.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Orbits inside a side

The sets out of and into a zero inside a side are read off the flow of the field.  An orbit that
meets the edge at a suture touches the side from outside there.

## Main results

* `Canon.Sutured.mem_unstableIn_iff`, `Canon.Sutured.mem_stableIn_iff`
* `Canon.Sutured.eventually_neg_of_touch`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {X : N → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → N → N} {h s c : N → ℝ}

/-- A curve of the field is the orbit of any of its points, on an open interval. -/
theorem eq_flow_Ioo [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {γ : ℝ → N} {a b t₀ t : ℝ}
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => X y) (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (ht : t ∈ Ioo a b) : γ t = φ (t - t₀) (γ t₀) := by
  have hc : IsMIntegralCurveOn (I := 𝓡 3) (fun u => φ (u - t₀) (γ t₀)) (fun y => X y) (Ioo a b) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      ((hφ.isIntegralCurve (γ t₀)).comp_add (-t₀)).isMIntegralCurveOn (Ioo a b)
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (hX.of_le (by simp))
    hγ hc (by simp [hφ.map_zero]) ht

/-- A curve of the field on the past is the backward orbit of its end. -/
theorem eq_flow_Iic [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {γ : ℝ → N}
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => X y) (Iic 0)) {t : ℝ} (ht : t ≤ 0) :
    γ t = φ t (γ 0) := by
  have key : ∀ u < (0 : ℝ), γ u = φ (u + 1) (γ (-1)) := fun u hu => by
    have h := eq_flow_Ioo hX hφ (a := min u (-1) - 1) (b := 0) (t₀ := -1)
      (hγ.mono fun x hx => hx.2.le)
      ⟨by linarith [min_le_right u (-1)], by norm_num⟩
      ⟨by linarith [min_le_left u (-1)], hu⟩
    rwa [sub_neg_eq_add] at h
  have hcont : ContinuousOn γ (Iic 0) := hγ.continuousOn
  have h0 : γ 0 = φ 1 (γ (-1)) := by
    have hc : ContinuousWithinAt (fun u => φ (u + 1) (γ (-1))) (Iio 0) 0 :=
      (hφ.continuous.comp ((continuous_id.add continuous_const).prodMk
        continuous_const)).continuousWithinAt
    have h1 : Tendsto γ (𝓝[Iio 0] 0) (𝓝 (γ 0)) :=
      ((hcont 0 self_mem_Iic).mono Iio_subset_Iic_self).tendsto
    have h2 : Tendsto γ (𝓝[Iio 0] 0) (𝓝 (φ (0 + 1) (γ (-1)))) :=
      hc.tendsto.congr' (eventually_nhdsWithin_of_forall fun u hu => (key u hu).symm)
    simpa using tendsto_nhds_unique h1 h2
  rcases ht.lt_or_eq with hlt | rfl
  · rw [key t hlt, h0, ← hφ.map_add]
  · rw [hφ.map_zero]

/-- A curve of the field on the future is the forward orbit of its start. -/
theorem eq_flow_Ici [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {γ : ℝ → N}
    (hγ : IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => X y) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    γ t = φ t (γ 0) := by
  have key : ∀ u > (0 : ℝ), γ u = φ (u - 1) (γ 1) := fun u hu =>
    eq_flow_Ioo hX hφ (a := 0) (b := max u 1 + 1) (hγ.mono fun x hx => hx.1.le)
      ⟨one_pos, by linarith [le_max_right u 1]⟩ ⟨hu, by linarith [le_max_left u 1]⟩
  have hcont : ContinuousOn γ (Ici 0) := hγ.continuousOn
  have h0 : γ 0 = φ (-1) (γ 1) := by
    have hc : ContinuousWithinAt (fun u => φ (u - 1) (γ 1)) (Ioi 0) 0 :=
      (hφ.continuous.comp ((continuous_id.sub continuous_const).prodMk
        continuous_const)).continuousWithinAt
    have h1 : Tendsto γ (𝓝[Ioi 0] 0) (𝓝 (γ 0)) :=
      ((hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have h2 : Tendsto γ (𝓝[Ioi 0] 0) (𝓝 (φ (0 - 1) (γ 1))) :=
      hc.tendsto.congr' (eventually_nhdsWithin_of_forall fun u hu => (key u hu).symm)
    simpa using tendsto_nhds_unique h1 h2
  rcases ht.lt_or_eq with hlt | rfl
  · rw [key t hlt, h0, ← hφ.map_add, sub_eq_add_neg]
  · rw [hφ.map_zero]

/-- The set out of a zero inside the side, by the flow. -/
theorem mem_unstableIn_iff [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {p x : N} : x ∈ unstableIn h X p ↔
      (∀ t ≤ (0 : ℝ), 0 < h (φ t x)) ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  refine ⟨?_, fun ⟨hp, hl⟩ => ⟨fun t => φ t x, (hφ.isIntegralCurve x).isMIntegralCurveOn _,
    fun t ht => hp t ht, hφ.map_zero x, hl⟩⟩
  rintro ⟨γ, hγ, hp, rfl, hl⟩
  exact ⟨fun t ht => eq_flow_Iic hX hφ hγ ht ▸ hp t ht,
    hl.congr' ((eventually_le_atBot 0).mono fun t ht => eq_flow_Iic hX hφ hγ ht)⟩

/-- The set into a zero inside the side, by the flow. -/
theorem mem_stableIn_iff [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {p x : N} : x ∈ stableIn h X p ↔
      (∀ t ≥ (0 : ℝ), 0 < h (φ t x)) ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  refine ⟨?_, fun ⟨hp, hl⟩ => ⟨fun t => φ t x, (hφ.isIntegralCurve x).isMIntegralCurveOn _,
    fun t ht => hp t ht, hφ.map_zero x, hl⟩⟩
  rintro ⟨γ, hγ, hp, rfl, hl⟩
  exact ⟨fun t ht => eq_flow_Ici hX hφ hγ ht ▸ hp t ht,
    hl.congr' ((eventually_ge_atTop 0).mono fun t ht => eq_flow_Ici hX hφ hγ ht)⟩

/-- Along a segment in the open side an orbit stays in the set out of a point. -/
theorem flow_mem_unstableIn_iff [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {x r : N} {t : ℝ}
    (hseg : ∀ u ∈ uIcc 0 t, 0 < h (φ u x)) :
    φ t x ∈ unstableIn h X r ↔ x ∈ unstableIn h X r := by
  rw [mem_unstableIn_iff hX hφ, mem_unstableIn_iff hX hφ]
  constructor
  · rintro ⟨hp, hl⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · by_cases hut : u ≤ t
      · have := hp (u - t) (by linarith)
        rwa [← hφ.map_add, sub_add_cancel] at this
      · exact hseg u (mem_uIcc.2 (Or.inr ⟨(not_le.1 hut).le, hu⟩))
    · exact (hl.comp (tendsto_atBot_add_const_right _ (-t) tendsto_id)).congr fun u => by
        show φ (u + -t) (φ t x) = φ u x
        rw [← hφ.map_add, neg_add_cancel_right]
  · rintro ⟨hp, hl⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [← hφ.map_add]
      by_cases hut : u + t ≤ 0
      · exact hp _ hut
      · exact hseg _ (mem_uIcc.2 (Or.inl ⟨(not_le.1 hut).le, by linarith⟩))
    · exact (hl.comp (tendsto_atBot_add_const_right _ t tendsto_id)).congr fun u => by
        show φ (u + t) x = φ u (φ t x)
        rw [hφ.map_add]

/-- Along a segment in the open side an orbit stays in the set into a point. -/
theorem flow_mem_stableIn_iff [T2Space N]
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) {x r : N} {t : ℝ}
    (hseg : ∀ u ∈ uIcc 0 t, 0 < h (φ u x)) :
    φ t x ∈ stableIn h X r ↔ x ∈ stableIn h X r := by
  rw [mem_stableIn_iff hX hφ, mem_stableIn_iff hX hφ]
  constructor
  · rintro ⟨hp, hl⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · by_cases hut : t ≤ u
      · have := hp (u - t) (by linarith)
        rwa [← hφ.map_add, sub_add_cancel] at this
      · exact hseg u (mem_uIcc.2 (Or.inl ⟨hu, (not_le.1 hut).le⟩))
    · exact (hl.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)).congr fun u => by
        show φ (u + -t) (φ t x) = φ u x
        rw [← hφ.map_add, neg_add_cancel_right]
  · rintro ⟨hp, hl⟩
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [← hφ.map_add]
      by_cases hut : 0 ≤ u + t
      · exact hp _ hut
      · exact hseg _ (mem_uIcc.2 (Or.inr ⟨by linarith, (not_le.1 hut).le⟩))
    · exact (hl.comp (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u => by
        show φ (u + t) x = φ u (φ t x)
        rw [hφ.map_add]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A zero in the open side lies in the set out of it and in the set into it. -/
theorem mem_unstableIn_self {p : N} (hp : 0 < h p) (hX0 : X p = 0) :
    p ∈ unstableIn h X p ∧ p ∈ stableIn h X p := by
  have hc : ∀ s : Set ℝ, IsMIntegralCurveOn (I := 𝓡 3) (fun _ => p) (fun y => X y) s := fun s t _ =>
    ((hasMFDerivAt_const p t).congr_mfderiv (by
      change (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = (1 : ℝ →L[ℝ] ℝ).smulRight (X p)
      ext
      simp [hX0])).hasMFDerivWithinAt
  exact ⟨⟨_, hc _, fun _ _ => hp, rfl, tendsto_const_nhds⟩,
    ⟨_, hc _, fun _ _ => hp, rfl, tendsto_const_nhds⟩⟩

/-- **An orbit touches from outside at a suture.**  If on the edge the rate of `h` is `-c s` with
`c` positive and `s` increases along the field at a zero `q` of both, the orbit of `q` is outside
at all other nearby times. -/
theorem eventually_neg_of_touch
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hφ : IsFlowOf φ X) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    {q : N} (hq : h q = 0) (hsq : s q = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q ≠ 0)
    (hc : ContinuousAt c q)
    (hrate : ∀ x, h x = 0 → 0 < c x ∧ rateAlong X h x = -(c x * s x))
    (hpos : 0 < rateAlong X s q) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), h (φ t q) < 0 := by
  set R : N → ℝ := rateAlong X h with hR
  have hRsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R := fun x =>
    Manifold.contMDiffAt_mfderiv_apply (hh x) (hX x)
  have hRq : R q = 0 := by rw [(hrate q hq).2, hsq, mul_zero, neg_zero]
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) q
  have hqe : q ∈ e.source := mem_chart_source _ q
  have hfd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      HasFDerivAt (u ∘ e.symm) (fderiv ℝ (u ∘ e.symm) (e q)) (e q) := fun hu =>
    (((contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas q)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hqe))).differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ z : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q z : ℝ) = fderiv ℝ (u ∘ e.symm) (e q) z := fun hu z => by
    rw [((hu q).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  set v : EuclideanSpace ℝ (Fin 3) := X q
  have hhv : fderiv ℝ (h ∘ e.symm) (e q) v = 0 := (hd hh v).symm.trans hRq
  obtain ⟨n, hn⟩ : ∃ n : EuclideanSpace ℝ (Fin 3), 0 < fderiv ℝ (h ∘ e.symm) (e q) n := by
    by_contra! hle
    refine hreg (ContinuousLinearMap.ext fun (z : EuclideanSpace ℝ (Fin 3)) => ?_)
    have h1 := hle z
    have h2 : -(fderiv ℝ (h ∘ e.symm) (e q) z) ≤ 0 :=
      (map_neg (fderiv ℝ (h ∘ e.symm) (e q)) z).symm.trans_le (hle (-z))
    exact (hd hh z).trans (by linarith : fderiv ℝ (h ∘ e.symm) (e q) z = 0)
  set f := h ∘ e.symm
  set A := fderiv ℝ f (e q)
  -- points of the edge next to the line of the field
  have hline : ∀ (b : ℝ), HasDerivAt (fun t : ℝ => f (e q + t • (v + b • n))) (b * A n) 0 := by
    intro b
    have h1 : HasDerivAt (fun t : ℝ => e q + t • (v + b • n)) (v + b • n) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v + b • n)).const_add (e q)
    have h2 := (hfd hh).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have e2 : A (v + b • n) = b * A n := by simp [A, hhv]
    rwa [e2] at h2
  have hf0 : f (e q) = 0 := by simp [f, e.left_inv hqe, hq]
  have hzero : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ b ∈ Icc (-ε) ε, f (e q + t • (v + b • n)) = 0 := by
    intro ε hε
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (e q + t • (v + ε • n)) := by
      filter_upwards [(hline ε).tendsto_slope_zero_right.eventually
        (eventually_gt_nhds (mul_pos hε hn)), self_mem_nhdsWithin] with t ht ht0
      rw [zero_add, smul_eq_mul, zero_smul, add_zero, hf0, sub_zero] at ht
      exact pos_of_mul_pos_right ht (inv_nonneg.2 (le_of_lt ht0))
    have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (e q + t • (v + (-ε) • n)) < 0 := by
      filter_upwards [(hline (-ε)).tendsto_slope_zero_right.eventually
        (eventually_lt_nhds (mul_neg_of_neg_of_pos (neg_lt_zero.2 hε) hn)),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rw [zero_add, smul_eq_mul, zero_smul, add_zero, hf0, sub_zero] at ht
      exact neg_of_mul_neg_right ht (inv_nonneg.2 ht0.le)
    have hin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b ∈ Icc (-ε) ε, e q + t • (v + b • n) ∈ e.target := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun b _ => ?_
      have hc : Continuous fun p : ℝ × ℝ => e q + p.1 • (v + p.2 • n) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (by simpa using e.map_source hqe))
    filter_upwards [hp, hm, nhdsWithin_le_nhds hin] with t htp htm hti
    have hcont : ContinuousOn (fun b => f (e q + t • (v + b • n))) (Icc (-ε) ε) :=
      (hh.continuous.comp_continuousOn e.continuousOn_symm).comp (by fun_prop) hti
    exact intermediate_value_Icc (by linarith) hcont ⟨htm.le, htp.le⟩
  -- the rate changes sign
  have hRv : fderiv ℝ (R ∘ e.symm) (e q) v = -(c q * rateAlong X s q) := by
    by_contra hne
    set L := fderiv ℝ (R ∘ e.symm) (e q) v + c q * rateAlong X s q
    have hL : L ≠ 0 := fun h0 => hne (by simp only [L] at h0; linarith)
    -- pick the points and pass to the limit
    have hex : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
        ∃ b ∈ Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1)),
          f (e q + t • (v + b • n)) = 0 := fun k => by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨t, hb, htk, ht⟩ := ((hzero _ hk).and ((eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds hk)).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))).exists
      exact ⟨t, ht, htk, hb⟩
    choose tn htpos htlt b hb hb0 using hex
    have hk0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht0 : Tendsto tn atTop (𝓝 0) := squeeze_zero (fun k => (htpos k).le)
      (fun k => (htlt k).le) hk0
    have hb00 : Tendsto b atTop (𝓝 0) := squeeze_zero_norm
      (fun k => by rw [Real.norm_eq_abs, abs_le]; exact hb k) hk0
    set y : ℕ → N := fun k => e.symm (e q + tn k • (v + b k • n))
    have hy0 : ∀ k, h (y k) = 0 := hb0
    have hyq : Tendsto y atTop (𝓝 q) := by
      have h1 : Tendsto (fun k => e q + tn k • (v + b k • n)) atTop (𝓝 (e q)) := by
        simpa using (ht0.smul (tendsto_const_nhds.add (hb00.smul_const n) :
          Tendsto (fun k => v + b k • n) atTop (𝓝 (v + (0 : ℝ) • n)))).const_add (e q)
      have h2 := (e.continuousAt_symm (e.map_source hqe)).tendsto.comp h1
      rwa [e.left_inv hqe] at h2
    have hlim : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → u q = 0 →
        Tendsto (fun k => (tn k)⁻¹ * u (y k)) atTop (𝓝 (fderiv ℝ (u ∘ e.symm) (e q) v)) := by
      intro u hu hu0
      have h2 := (hasFDerivWithinAt_univ.2 (hfd hu)).lim (l := atTop)
        (c := fun k => (tn k)⁻¹) (d := fun k => tn k • (v + b k • n)) (v := v) ?_
        (.of_forall fun _ => mem_univ _) ?_
      · simpa [y, e.left_inv hqe, hu0] using h2
      · simpa using ht0.smul (tendsto_const_nhds.add (hb00.smul_const n) :
          Tendsto (fun k => v + b k • n) atTop (𝓝 (v + (0 : ℝ) • n)))
      · refine Tendsto.congr (fun k => ?_) (show Tendsto (fun k => v + b k • n) atTop (𝓝 v) from
          by simpa using (tendsto_const_nhds (x := v)).add (hb00.smul_const n))
        rw [smul_smul, inv_mul_cancel₀ (htpos k).ne', one_smul]
    have h1 : Tendsto (fun k => (tn k)⁻¹ * R (y k) + c (y k) * ((tn k)⁻¹ * s (y k))) atTop
        (𝓝 L) := by
      have h2 := (hlim hRsm hRq).add ((hc.tendsto.comp hyq).mul (hlim hs hsq))
      have h3 : fderiv ℝ (s ∘ e.symm) (e q) v = rateAlong X s q := (hd hs v).symm
      rw [h3] at h2
      exact h2
    refine hL (tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_))
    rw [(hrate _ (hy0 k)).2]
    ring
  have hderiv : HasDerivAt (fun t => R (φ t q)) (-(c q * rateAlong X s q)) 0 := by
    have h1 := hφ.hasDerivAt_comp (hRsm.mdifferentiable (by simp)) q 0
    rw [hφ.map_zero] at h1
    have h2 : differential (𝓡 3) 𝓘(ℝ, ℝ) R q (X q) = -(c q * rateAlong X s q) :=
      (hd hRsm v).trans hRv
    rwa [h2] at h1
  have hu : ∀ t, HasDerivAt (fun t => h (φ t q)) (R (φ t q)) t := fun t =>
    hφ.hasDerivAt_comp (hh.mdifferentiable (by simp)) q t
  have hneg : -(c q * rateAlong X s q) < 0 := neg_lt_zero.2 (mul_pos (hrate q hq).1 hpos)
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * R (φ t q) < 0 := by
    filter_upwards [hderiv.tendsto_slope_zero.eventually (eventually_lt_nhds hneg)] with t ht
    simpa [hφ.map_zero, hRq] using ht
  obtain ⟨δ, hδ, hδev⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun t ⟨ht, ht0⟩ => ?_⟩
  have hsign : ∀ u, |u| < δ → u ≠ 0 → u⁻¹ * R (φ u q) < 0 := fun u hu hu0 =>
    hδev ⟨by simpa [Real.dist_eq] using hu, hu0⟩
  have htd : |t| < δ := by simpa [Real.dist_eq] using ht
  show h (φ t q) < 0
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with htn | htp
  · have hm : StrictMonoOn (fun u => h (φ u q)) (Icc t 0) :=
      strictMonoOn_of_deriv_pos (convex_Icc t 0) (fun u _ => (hu u).continuousAt.continuousWithinAt)
        fun u hu' => by
        rw [interior_Icc] at hu'
        rw [(hu u).deriv]
        have := hsign u (by rw [abs_of_neg hu'.2]; rw [abs_of_neg htn] at htd; linarith [hu'.1])
          hu'.2.ne
        nlinarith [inv_lt_zero.2 hu'.2]
    simpa [hφ.map_zero, hq] using
      hm (left_mem_Icc.2 htn.le) (right_mem_Icc.2 htn.le) htn
  · have hm : StrictAntiOn (fun u => h (φ u q)) (Icc 0 t) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 t) (fun u _ => (hu u).continuousAt.continuousWithinAt)
        fun u hu' => by
        rw [interior_Icc] at hu'
        rw [(hu u).deriv]
        have := hsign u (by rw [abs_of_pos hu'.1]; rw [abs_of_pos htp] at htd; linarith [hu'.2])
          hu'.1.ne'
        nlinarith [inv_pos.2 hu'.1]
    simpa [hφ.map_zero, hq] using
      hm (left_mem_Icc.2 htp.le) (right_mem_Icc.2 htp.le) htp

end Canon.Sutured
