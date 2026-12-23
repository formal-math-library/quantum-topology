/-
The crossings of the circles near a tangency of the cores.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.BandGraph
import Canon.Lemmas.FloerApplications.Signs.Finger.Profile
import Canon.Lemmas.FloerApplications.Signs.Finger.Step
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows

/-!
# Translates and the pair of a finger

Let the cores of bands touch the fixed curves at one point, in normal form.  For small multiples
`c` of the waves the graphs cross the fixed curves transversally: once near each transverse
crossing of the cores and, near the tangency, not at all for negative `c` and twice for positive
`c`.  Everything stays in given neighbourhoods and on circles with the same indices.

## Main results

* `FarFloer.Signs.exists_crossing_window`: the crossing near a transverse one.
* `FarFloer.Signs.IsTangencyAt.exists_crossings`: all the crossings.
-/

noncomputable section

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}

omit [ChartedSpace ℂ S] in
/-- A closed curve has a compact range. -/
theorem isCompact_range_of_periodic {γ : ℝ → S} (hγ : Continuous γ) (hp : Periodic γ (2 * π)) :
    IsCompact (range γ) := by
  have e : range γ = γ '' Icc 0 (2 * π) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, hw, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos v
    exact ⟨w, ⟨hw.1, hw.2.le⟩, e.symm⟩
  rw [e]
  exact isCompact_Icc.image hγ

/-- **The crossing near a transverse crossing with the core**: for every small multiple exactly
one, and transverse. -/
theorem exists_crossing_window {G : ℝ × ℝ → S} (hG : IsBand G) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfp : Periodic f (2 * π)) {σ₀ u : ℝ} (he : γ σ₀ = G (u, 0))
    (htr : signedArea (curveVelocity γ σ₀) (curveVelocity (fun v => G (v, 0)) u) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' ∈ Ioc 0 δ, (∀ t ∈ Icc (σ₀ - δ') (σ₀ + δ'), ∃ p : ℝ × ℝ, |p.2| < 1 ∧ G p = γ t) ∧
      ∀ᶠ c in 𝓝 (0 : ℝ), ∃ t ∈ Ioo (σ₀ - δ') (σ₀ + δ'), (∃ v, γ t = G (v, c * f v)) ∧
        (∀ t' ∈ Icc (σ₀ - δ') (σ₀ + δ'), ∀ v, γ t' = G (v, c * f v) → t' = t) ∧
        ∀ v, γ t = G (v, c * f v) →
          signedArea (curveVelocity γ t) (curveVelocity (fun w => G (w, c * f w)) v) ≠ 0 := by
  obtain ⟨Q, hQ, hQ₀, hev, -⟩ := hG.exists_lift (g := fun _ => 0) (fun _ => rfl) hγ
    (q := (u, 0)) (by simp) he.symm
  obtain ⟨V₀, hV₀, hQV₀⟩ :=
    (hQ.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffOn le_rfl (by simp)
  obtain ⟨V, hVV₀, hVo, hσV⟩ := mem_nhds_iff.1 hV₀
  have hQV : ContDiffOn ℝ 2 Q V := hQV₀.mono hVV₀
  set U : ℝ → ℝ := fun t => (Q t).1
  set Y : ℝ → ℝ := fun t => (Q t).2
  have hU : ContDiffOn ℝ 2 U V := contDiff_fst.comp_contDiffOn hQV
  have hY : ContDiffOn ℝ 2 Y V := contDiff_snd.comp_contDiffOn hQV
  have hdU : ∀ t ∈ V, HasDerivAt U (deriv U t) t := fun t ht =>
    ((hU.contDiffAt (hVo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hdY : ∀ t ∈ V, HasDerivAt Y (deriv Y t) t := fun t ht =>
    ((hY.contDiffAt (hVo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hY₀ : Y σ₀ = 0 := congrArg Prod.snd hQ₀
  have hslope : deriv Y σ₀ ≠ 0 := by
    intro h0
    refine htr ?_
    rw [hG.curveVelocity_eq ((hdU σ₀ hσV).prodMk (hdY σ₀ hσV)) hev,
      hG.curveVelocity_eq (γ := fun v => G (v, 0)) (q := fun v => (v, (0 : ℝ)))
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))) EventuallyEq.rfl, h0,
      show (U σ₀, Y σ₀) = (u, (0 : ℝ)) from hQ₀, signedArea_map]
    simp
  obtain ⟨s, hs, hspos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * deriv Y σ₀ := by
    rcases lt_or_gt_of_ne hslope with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hY' : ContinuousOn (deriv Y) V := hY.continuousOn_deriv_of_isOpen hVo (by norm_num)
  have hU' : ContinuousOn (deriv U) V := hU.continuousOn_deriv_of_isOpen hVo (by norm_num)
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 ((hVo.eventually_mem hσV).and
    ((((hY'.continuousAt (hVo.mem_nhds hσV)).const_mul s).eventually
      (eventually_gt_nhds hspos)).and (hev.and
    ((continuous_abs.continuousAt.comp
      (hY.continuousOn.continuousAt (hVo.mem_nhds hσV))).eventually_lt continuousAt_const
        (show |Y σ₀| < 1 by simp [hY₀])))))
  set δ' := min (η / 2) δ
  have hδ' : 0 < δ' := lt_min (by linarith) hδ
  set I := Icc (σ₀ - δ') (σ₀ + δ')
  have hin : ∀ t ∈ I, t ∈ V ∧ 0 < s * deriv Y t ∧ γ t = G (Q t) ∧ |Y t| < 1 := fun t ht =>
    hη' (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left (η / 2) δ])
  refine ⟨δ', ⟨hδ', min_le_right _ _⟩, fun t ht =>
    ⟨Q t, (hin t ht).2.2.2, (hin t ht).2.2.1.symm⟩, ?_⟩
  set g : ℝ → ℝ → ℝ := fun c t => s * (Y t - c * f (U t)) with hg
  have hgd : ∀ c, ∀ t ∈ I, HasDerivAt (g c)
      (s * (deriv Y t - c * (deriv f (U t) * deriv U t))) t := fun c t ht =>
    ((hdY t (hin t ht).1).sub ((((hf.differentiable (by simp)) _).hasDerivAt.comp t
      (hdU t (hin t ht).1)).const_mul c)).const_mul s
  have hcd : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ t ∈ I, t ∈ I →
      0 < s * (deriv Y t - c * (deriv f (U t) * deriv U t)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have htV := (hin t ht).1
    have hcont : ContinuousAt (fun p : ℝ × ℝ =>
        s * (deriv Y p.2 - p.1 * (deriv f (U p.2) * deriv U p.2))) (0, t) := by
      have h1 : ContinuousAt (deriv Y) t := hY'.continuousAt (hVo.mem_nhds htV)
      have h2 : ContinuousAt (deriv U) t := hU'.continuousAt (hVo.mem_nhds htV)
      have h3 : ContinuousAt (fun t => deriv f (U t)) t :=
        (hf.continuous_deriv (by simp)).continuousAt.comp
          (hU.continuousOn.continuousAt (hVo.mem_nhds htV))
      have h1' := h1.comp (x := ((0 : ℝ), t)) (f := Prod.snd) continuousAt_snd
      have h2' := h2.comp (x := ((0 : ℝ), t)) (f := Prod.snd) continuousAt_snd
      have h3' := h3.comp (x := ((0 : ℝ), t)) (f := Prod.snd) continuousAt_snd
      exact continuousAt_const.mul (h1'.sub (continuousAt_fst.mul (h3'.mul h2')))
    exact (hcont.eventually (eventually_gt_nhds (by simpa using (hin t ht).2.1))).mono
      fun p hp _ => hp
  have hmono₀ : StrictMonoOn (fun t => s * Y t) I :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => ((hdY t (hin t ht).1).const_mul s).continuousAt.continuousWithinAt)
      fun t ht => by
        rw [((hdY t (hin t (interior_subset ht)).1).const_mul s).deriv]
        exact (hin t (interior_subset ht)).2.1
  have hends : ∀ᶠ c in 𝓝 (0 : ℝ), g c (σ₀ - δ') < 0 ∧ 0 < g c (σ₀ + δ') := by
    have h1 : s * Y (σ₀ - δ') < 0 := by
      have := hmono₀ (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩
        (show σ₀ - δ' < σ₀ by linarith)
      simpa [hY₀] using this
    have h2 : 0 < s * Y (σ₀ + δ') := by
      have := hmono₀ (a := σ₀) ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
        (show σ₀ < σ₀ + δ' by linarith)
      simpa [hY₀] using this
    exact (((show Continuous fun c => g c (σ₀ - δ') by simp only [hg]; fun_prop).continuousAt)
      |>.eventually (eventually_lt_nhds (by simpa [hg] using h1))).and
      (((show Continuous fun c => g c (σ₀ + δ') by simp only [hg]; fun_prop).continuousAt)
      |>.eventually (eventually_gt_nhds (by simpa [hg] using h2)))
  filter_upwards [hcd, hends, eventually_abs_mul_lt hf.continuous hfp one_pos] with c hc he' hb
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hmono : StrictMonoOn (g c) I := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hgd c t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hgd c t (interior_subset ht)).deriv]
      exact hc t (interior_subset ht) (interior_subset ht)
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Ioo (by linarith)
    (fun t ht => (hgd c t ht).continuousAt.continuousWithinAt) ⟨he'.1, he'.2⟩
  have hiff : ∀ t' ∈ I, ∀ v, γ t' = G (v, c * f v) → Y t' = c * f (U t') := fun t' ht' v hv =>
    HS.eq_apply_of_band_eq hG (h := fun w => c * f w) (fun w => by simp only [hfp w])
      (hin t' ht').2.2.2 (hb v) ((hin t' ht').2.2.1.symm.trans hv)
  have hYt : Y t = c * f (U t) := by
    simp only [hg, mul_eq_zero, hs₀, false_or, sub_eq_zero] at ht₀
    exact ht₀
  refine ⟨t, ht, ⟨U t, ?_⟩, fun t' ht' v hv => hmono.injOn ht' (Ioo_subset_Icc_self ht) ?_,
    fun v hv => ?_⟩
  · rw [(hin t (Ioo_subset_Icc_self ht)).2.2.1, ← hYt]
  · rw [ht₀]
    simp only [hg, hiff t' ht' v hv, sub_self, mul_zero]
  · obtain ⟨htV, -, -, hYlt⟩ := hin t (Ioo_subset_Icc_self ht)
    have hev' : γ =ᶠ[𝓝 t] G ∘ Q := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
      exact (hin t' (Ioo_subset_Icc_self ht')).2.2.1
    obtain ⟨-, k, hk⟩ := hG.injective (v, c * f v) (Q t) (hb v) hYlt
      (hv.symm.trans ((hin t (Ioo_subset_Icc_self ht)).2.2.1))
    have hvU : v = U t + k * (2 * π) := by
      simp only at hk
      linarith
    have hfU : f v = f (U t) := by rw [hvU]; exact hfp.int_mul k _
    have hfU' : deriv f v = deriv f (U t) := by
      rw [hvU]; exact (periodic_deriv hfp).int_mul k _
    have hd := hgd c t (Ioo_subset_Icc_self ht)
    refine hG.signedArea_curveVelocity_ne_zero (q := fun t' => ((Q t').1 + k * (2 * π), (Q t').2))
      (((hdU t htV).add_const _).prodMk (hdY t htV))
      ((hasDerivAt_id v).prodMk ((((hf.differentiable (by simp)) v).hasDerivAt).const_mul c))
      (hev'.trans (Eventually.of_forall fun t' => (hG.periodic_int k _ _).symm)) EventuallyEq.rfl
      (Prod.ext hvU.symm (by show (Q t).2 = c * f v; rw [hfU]; exact hYt))
      hYlt ?_
    have := hc t (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
    intro h0
    simp only at h0
    rw [show deriv Y t - c * (deriv f (U t) * deriv U t) = 0 by rw [← hfU']; linarith,
      mul_zero] at this
    exact lt_irrefl _ this

variable [RiemannSurface S] [Finite n] [Finite m]

/-- **The crossings near a tangency.**  The curves meet the cores in finitely many points, and
for every small non-zero multiple the graphs are circles crossing the curves transversally at one
translate of each point but the tangency and, for positive multiples, at two points of the square,
one on each side of it and none between them; everything in given neighbourhoods and on circles
with the same indices. -/
theorem IsTangencyAt.exists_crossings {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ} {α : m → ℝ → S}
    {i₀ : n} {u₀ ρ : ℝ} {q : ℝ → ℝ} {K L : Set S} (W : IsTangencyAt G h α i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hα : IsCircleSystem L α) {U : S → Set S} (hU : ∀ x, U x ∈ 𝓝 x) :
    ((⋃ j, range (α j)) ∩ ⋃ i, range fun v => G i (v, 0)).Finite ∧
    ∀ᶠ c in 𝓝 (0 : ℝ), c ≠ 0 →
      IsCircleSystem K (bandGraph G h c) ∧ IsTransverse α (bandGraph G h c) ∧ ∃ T : S → S,
        InjOn T (((⋃ j, range (α j)) ∩ ⋃ i, range fun v => G i (v, 0)) \ {G i₀ (u₀, 0)}) ∧
        (∀ p ∈ ((⋃ j, range (α j)) ∩ ⋃ i, range fun v => G i (v, 0)) \ {G i₀ (u₀, 0)},
          T p ∈ U p ∧ (∀ j, p ∈ range (α j) → T p ∈ range (α j)) ∧
          ∀ i, (p ∈ range fun v => G i (v, 0)) → T p ∈ range (bandGraph G h c i)) ∧
        (c < 0 → (⋃ j, range (α j)) ∩ (⋃ i, range (bandGraph G h c i)) =
          T '' (((⋃ j, range (α j)) ∩ ⋃ i, range fun v => G i (v, 0)) \ {G i₀ (u₀, 0)})) ∧
        (0 < c → ∃ a ∈ Ioo (u₀ - ρ) u₀, ∃ b ∈ Ioo u₀ (u₀ + ρ),
          q a = c * h i₀ a ∧ q b = c * h i₀ b ∧ (∀ u ∈ Ioo a b, q u ≠ c * h i₀ u) ∧
          (∀ u ∈ Icc a b, |q u| ≤ ρ ∧ |c * h i₀ u| ≤ ρ) ∧
          (⋃ j, range (α j)) ∩ (⋃ i, range (bandGraph G h c i)) =
            T '' (((⋃ j, range (α j)) ∩ ⋃ i, range fun v => G i (v, 0)) \ {G i₀ (u₀, 0)}) ∪
              {G i₀ (a, q a), G i₀ (b, q b)} ∧
          G i₀ (a, q a) ≠ G i₀ (b, q b) ∧
          ∀ x ∈ ({G i₀ (a, q a), G i₀ (b, q b)} : Set S), x ∈ U (G i₀ (u₀, 0)) ∧
            x ∉ T '' (((⋃ j, range (α j)) ∩ ⋃ i, range fun v => G i (v, 0)) \ {G i₀ (u₀, 0)}) ∧
            x ∈ range (bandGraph G h c i₀) ∧
            ∀ j, G i₀ (u₀, 0) ∈ range (α j) → x ∈ range (α j)) := by
  classical
  set p₀ : S := G i₀ (u₀, 0) with hp₀
  set A : Set S := ⋃ j, range (α j) with hA
  set B : Set S := ⋃ i, range fun v => G i (v, 0) with hB
  choose za zb hz using W.twoCrossing
  have hh : ∀ i, ContDiff ℝ ∞ (h i) := fun i => (hz i).contDiff
  have hhp : ∀ i, Periodic (h i) (2 * π) := fun i => (hz i).periodic
  have hρ := W.radius_pos
  have hρ1 := W.radius_lt
  have hsq := W.square
  obtain ⟨⟨j₀, σ₀, hσ₀⟩⟩ : Nonempty (∃ j σ, α j σ = p₀) :=
    ⟨(hsq u₀ 0 (by simp [hρ.le]) (by simp [hρ.le])).2 W.apply_eq_zero.symm⟩
  -- a band is met by one core only
  have hband : ∀ {i i' : n} {v : ℝ} {p : ℝ × ℝ}, |p.2| < 1 →
      G i' (v, 0) = G i p → i' = i ∧ p.2 = 0 ∧ ∃ k : ℤ, v = p.1 + k * (2 * π) := by
    intro i i' v p hp e
    obtain rfl := hG.eq_of_apply_eq i' i (v, 0) p (by simp) hp e
    obtain ⟨h2, k, hk⟩ := (hG.isBand i').injective (v, 0) p (by simp) hp e
    exact ⟨rfl, h2.symm, k, by simp only at hk; linarith⟩
  -- in a small square the curves are the graph of `q`, of the circle of `p₀`
  have hnear : ∀ᶠ x in 𝓝 p₀, ∀ j, x ∈ range (α j) → j = j₀ := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = j₀
    · exact Eventually.of_forall fun _ _ => hj
    · have hc := (isCompact_range_of_periodic (hα.contMDiff j).continuous
        (hα.periodic j)).isClosed
      exact (hc.isOpen_compl.eventually_mem fun hm =>
        disjoint_left.1 (hα.disjoint hj) hm ⟨σ₀, hσ₀⟩).mono fun x hx h => absurd h hx
  -- each common point of the curves and cores is isolated on its curve
  have hiso : ∀ j σ, α j σ ∈ B → ∀ᶠ t in 𝓝[≠] σ, α j t ∉ B := by
    intro j σ hσ
    obtain ⟨i, v, hv : G i (v, 0) = α j σ⟩ := mem_iUnion.1 hσ
    by_cases hp : α j σ = p₀
    · obtain ⟨Q, hQ, hQ₀, hev, -⟩ := (hG.isBand i₀).exists_lift (g := fun _ => 0) (fun _ => rfl)
        (hα.contMDiff j) (q := (u₀, 0)) (by simp) hp.symm
      obtain ⟨r, hr, hr', hne, -⟩ := exists_zeros_of_double_zero hρ W.contDiffOn W.apply_eq_zero
        W.deriv_eq_zero ((hh i₀).of_le (WithTop.coe_le_coe.2 le_top)) W.birth hρ
      have h1 : ∀ᶠ t in 𝓝 σ, |(Q t).1 - u₀| < min r π ∧ |(Q t).2| < ρ :=
        ((continuous_abs.continuousAt.comp ((continuous_fst.continuousAt.comp hQ.continuousAt).sub
          continuousAt_const)).eventually_lt continuousAt_const
            (by simp [hQ₀, hr.1, Real.pi_pos])).and
        ((continuous_abs.continuousAt.comp
          (continuous_snd.continuousAt.comp hQ.continuousAt)).eventually_lt continuousAt_const
            (by simp [hQ₀, hρ]))
      have h2 : ∀ᶠ t in 𝓝 σ, |t - σ| < 1 :=
        (show Continuous fun t => |t - σ| by fun_prop).continuousAt.eventually_lt continuousAt_const
          (by simp)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hev, h1, h2] with t ht ⟨htu, hty⟩ ht1 htne htB
      obtain ⟨i', v', hv' : G i' (v', 0) = α j t⟩ := mem_iUnion.1 htB
      obtain ⟨-, hy, -⟩ := hband (hty.trans hρ1) (hv'.trans ht)
      have hq : (Q t).2 = q (Q t).1 := (hsq _ _ ((htu.le.trans (min_le_left _ _)).trans hr'.le)
        hty.le).1 ⟨j, t, ht⟩
      have huIcc : (Q t).1 ∈ Icc (u₀ - r) (u₀ + r) := by
        have := abs_le.1 (htu.le.trans (min_le_left _ _))
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have hu : (Q t).1 = u₀ := by
        by_contra hne'
        exact hne _ huIcc hne' (hq.symm.trans hy)
      obtain ⟨k, hk⟩ := hα.injective j t σ (by
        rw [ht, hp]
        show G i₀ (Q t) = G i₀ (u₀, 0)
        rw [show Q t = (u₀, 0) from Prod.ext hu hy])
      have hk0 : k = 0 := by
        rw [← Int.abs_lt_one_iff]
        by_contra hk1
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at ht1
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast not_lt.1 hk1
        nlinarith [Real.two_le_pi]
      rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact htne hk
    · obtain ⟨δ, hδ, hstrip, hev⟩ := exists_crossing_window (hG.isBand i) (hα.contMDiff j) (hh i)
        (hhp i) hv.symm (W.transverse i j σ v hv.symm (hv.trans_ne hp)) one_pos
      obtain ⟨t₀, -, -, huniq, -⟩ := hev.self_of_nhds
      have hσ' : σ = t₀ := huniq σ ⟨by linarith [hδ.1], by linarith [hδ.1]⟩ v (by simp [hv])
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Icc_mem_nhds (show σ - δ < σ by linarith [hδ.1])
        (show σ < σ + δ by linarith [hδ.1])] with t ht htne htB
      obtain ⟨i', v', hv' : G i' (v', 0) = α j t⟩ := mem_iUnion.1 htB
      obtain ⟨p, hp', hpe⟩ := hstrip t ht
      obtain ⟨rfl, -⟩ := hband hp' (hv'.trans hpe.symm)
      exact htne ((huniq t ht v' (by simp [hv'])).trans hσ'.symm)
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun i => (isCompact_range_of_periodic
    (γ := fun v => G i (v, 0)) ((hG.isBand i).contMDiff.continuous.comp (by fun_prop)) fun v =>
      (hG.isBand i).periodic v 0).isClosed
  have hfin : (A ∩ B).Finite := by
    have hj : ∀ j, (Icc (0 : ℝ) (2 * π) ∩ α j ⁻¹' B).Finite := fun j => by
      refine (isCompact_Icc.inter_right (hBc.preimage (hα.contMDiff j).continuous)).finite ?_
      rw [isDiscrete_iff_nhdsNE]
      intro σ hσ
      exact (disjoint_principal_right.2 (mem_of_superset (hiso j σ hσ.2)
        fun t ht h => ht h.2)).eq_bot
    refine (finite_iUnion fun j => (hj j).image (α j)).subset ?_
    rintro x ⟨hx, hxB⟩
    obtain ⟨j, σ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨w, hw, e⟩ := (hα.periodic j).exists_mem_Ico₀ Real.two_pi_pos σ
    exact mem_iUnion.2 ⟨j, w, ⟨⟨hw.1, hw.2.le⟩, by rw [mem_preimage, ← e]; exact hxB⟩, e.symm⟩
  refine ⟨hfin, ?_⟩
  set X := (A ∩ B) \ {p₀} with hX
  -- disjoint neighbourhoods
  obtain ⟨V, hV, hVd⟩ := (hfin.insert p₀).t2_separation
  have hVU : ∀ x, V x ∩ U x ∈ 𝓝 x := fun x => inter_mem ((hV x).2.mem_nhds (hV x).1) (hU x)
  -- the windows
  have hwin : ∀ p ∈ X, ∃ j i σ v δ, α j σ = p ∧ G i (v, 0) = p ∧ 0 < δ ∧
      (∀ t ∈ Icc (σ - δ) (σ + δ), α j t ∈ V p ∩ U p) ∧
      (∀ t ∈ Icc (σ - δ) (σ + δ), ∃ x : ℝ × ℝ, |x.2| < 1 ∧ G i x = α j t) ∧
      ∀ᶠ c in 𝓝 (0 : ℝ), ∃ t ∈ Ioo (σ - δ) (σ + δ), (∃ w, α j t = G i (w, c * h i w)) ∧
        (∀ t' ∈ Icc (σ - δ) (σ + δ), ∀ w, α j t' = G i (w, c * h i w) → t' = t) ∧
        ∀ w, α j t = G i (w, c * h i w) →
          signedArea (curveVelocity (α j) t) (curveVelocity (bandGraph G h c i) w) ≠ 0 := by
    rintro p ⟨⟨hpA, hpB⟩, hp⟩
    obtain ⟨j, σ, rfl⟩ := mem_iUnion.1 hpA
    obtain ⟨i, v, hv : G i (v, 0) = α j σ⟩ := mem_iUnion.1 hpB
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
      ((hα.contMDiff j).continuous.continuousAt.preimage_mem_nhds (hVU (α j σ)))
    obtain ⟨δ, hδ, hstrip, hev⟩ := exists_crossing_window (hG.isBand i) (hα.contMDiff j) (hh i)
      (hhp i) hv.symm (W.transverse i j σ v hv.symm (hv.trans_ne hp))
      (δ := η / 2) (by linarith)
    refine ⟨j, i, σ, v, δ, rfl, hv, hδ.1, fun t ht => hη' ?_, hstrip, hev⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hδ.1, hδ.2]
  have : Nonempty m := ⟨j₀⟩
  have : Nonempty n := ⟨i₀⟩
  choose! J I σw vw δw hJ hI hδw hVw hstrip hev using hwin
  -- the square
  have hqc : ContinuousAt q u₀ := (W.contDiffOn.contDiffAt
    (Icc_mem_nhds (by linarith) (by linarith))).continuousAt
  have hsmallsq : ∀ᶠ x in 𝓝 (u₀, (0 : ℝ)), (G i₀ x ∈ V p₀ ∩ U p₀ ∧
      ∀ j, G i₀ x ∈ range (α j) → j = j₀) ∧ |q x.1| < ρ :=
    ((hG.isBand i₀).contMDiff.continuous.continuousAt.eventually
      (Eventually.and (hVU p₀) hnear)).and
    ((continuous_abs.continuousAt.comp (hqc.comp (x := (u₀, (0 : ℝ))) (f := Prod.fst)
      continuousAt_fst)).eventually_lt continuousAt_const (by simp [W.apply_eq_zero, hρ]))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hsmallsq
  obtain ⟨r, hr, hr', hqne, hroots⟩ := exists_zeros_of_double_zero hρ W.contDiffOn W.apply_eq_zero
    W.deriv_eq_zero ((hh i₀).of_le (WithTop.coe_le_coe.2 le_top)) W.birth
    (δ := min (η / 2) (ρ / 2)) (lt_min (by linarith) (by linarith))
  have hrη : r ≤ η / 2 := hr.2.trans (min_le_left _ _)
  obtain ⟨R, hR, hRρ, hRη⟩ : ∃ R > 0, R ≤ ρ ∧ R ≤ η / 2 :=
    ⟨min ρ (η / 2), lt_min hρ (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hinsq : ∀ u y, |u - u₀| ≤ r → |y| ≤ R → G i₀ (u, y) ∈ V p₀ ∩ U p₀ ∧
      ∀ j, G i₀ (u, y) ∈ range (α j) → j = j₀ := fun u y hu hy => (hη' (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le (hu.trans hrη) (hy.trans hRη)).trans_lt (by linarith))).1
  have hqbound : ∀ u ∈ Icc (u₀ - r) (u₀ + r), |q u| ≤ ρ := fun u hu => (hη' (y := (u, 0)) (by
    rw [Prod.dist_eq, Real.dist_eq, dist_self]
    exact (max_le ((abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans hrη)
      (by linarith)).trans_lt (show η / 2 < η by linarith))).2.le
  set W' : Set S := G i₀ '' (Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-R) R) with hW'
  have hW'o : IsOpen W' := hG.isBandSystem.isOpen_image i₀ _ (isOpen_Ioo.prod isOpen_Ioo)
    fun x hx => ⟨mem_univ _, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  -- off the windows and the square the curves keep away from the cores
  set Ω : m → Set ℝ := fun j => α j ⁻¹' W' ∪
    ⋃ p ∈ {p | p ∈ X ∧ J p = j}, ⋃ k : ℤ,
      (fun t => t - k * (2 * π)) ⁻¹' Ioo (σw p - δw p) (σw p + δw p) with hΩ
  have hΩo : ∀ j, IsOpen (Ω j) := fun j => (hW'o.preimage (hα.contMDiff j).continuous).union
    (isOpen_biUnion fun p _ => isOpen_iUnion fun k => isOpen_Ioo.preimage (by fun_prop))
  set C : Set S := ⋃ j, α j '' (Icc 0 (2 * π) \ Ω j) with hC
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.diff (hΩo j)).image (hα.contMDiff j).continuous).isClosed
  have hBC : ∀ i v, G i (v, 0) ∉ C := by
    intro i v hmem
    obtain ⟨j, t, ⟨ht, htΩ⟩, hte⟩ := mem_iUnion.1 hmem
    by_cases hp : G i (v, 0) = p₀
    · refine htΩ (Or.inl ?_)
      rw [mem_preimage, hte, hp]
      exact ⟨(u₀, 0), ⟨⟨by linarith [hr.1], by linarith [hr.1]⟩, by linarith, hR⟩, rfl⟩
    · have hX' : G i (v, 0) ∈ X := ⟨⟨mem_iUnion.2 ⟨j, t, hte⟩, mem_iUnion.2 ⟨i, v, rfl⟩⟩, hp⟩
      have hj : J (G i (v, 0)) = j := by
        by_contra hne
        exact disjoint_left.1 (hα.disjoint hne) ⟨_, hJ _ hX'⟩ ⟨t, hte⟩
      obtain ⟨k, hk⟩ := hα.injective j t (σw (G i (v, 0))) (hte.trans (hj ▸ hJ _ hX').symm)
      refine htΩ (Or.inr (mem_iUnion₂.2 ⟨_, ⟨hX', hj⟩, mem_iUnion.2 ⟨k, ?_⟩⟩))
      rw [mem_preimage, show t - k * (2 * π) = σw (G i (v, 0)) by linarith]
      exact ⟨by linarith [hδw _ hX'], by linarith [hδw _ hX']⟩
  choose τ hτ hτC using fun i => HS.exists_pos_forall_notMem (hG.isBand i) hCc (hBC i)
  -- the small multiples
  have hsmall : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i v,
      |c * h i v| < τ i ∧ |c * h i v| < R ∧ |c * h i v| < 1 ∧ |c * deriv (h i) v| < 1 :=
    eventually_all.2 fun i => ((eventually_abs_mul_lt (hh i).continuous (hhp i) (hτ i)).and
      ((eventually_abs_mul_lt (hh i).continuous (hhp i) hR).and
      ((eventually_abs_mul_lt (hh i).continuous (hhp i) one_pos).and
        (eventually_abs_mul_lt ((hh i).continuous_deriv (by simp)) (periodic_deriv (hhp i))
          one_pos)))).mono fun c hc v => ⟨hc.1 v, hc.2.1 v, hc.2.2.1 v, hc.2.2.2 v⟩
  filter_upwards [(hfin.subset sdiff_subset).eventually_all.2 hev, hroots, hsmall]
    with c hcw hcr hcs hc0
  have hsys : IsCircleSystem K (bandGraph G h c) := hG.isCircleSystem le_rfl fun i =>
    ⟨id, fun v => c * h i v, contDiff_id, fun θ => by simp, fun θ => rfl,
      contDiff_const.mul (hh i), fun v => by simp only [hhp i v], fun v => (hcs i v).2.2.1,
      fun v => by
        rw [((((hh i).differentiable (by simp)) v).hasDerivAt.const_mul c).deriv]
        exact (hcs i v).2.2.2, fun θ => rfl⟩
  choose! t ht hte htu htt using hcw
  -- a common point is in a window or in the square
  have hclass : ∀ j s i v, α j s = bandGraph G h c i v →
      (∃ p ∈ X, J p = j ∧ I p = i ∧ ∃ k : ℤ, s = t p + k * (2 * π)) ∨
        (j = j₀ ∧ i = i₀ ∧ ∃ x : ℝ × ℝ, |x.1 - u₀| < r ∧ |x.2| < R ∧ G i₀ x = α j s ∧
          x.2 = c * h i₀ x.1 ∧ x.2 = q x.1 ∧ ∃ k : ℤ, v = x.1 + k * (2 * π)) := by
    intro j s i v e
    obtain ⟨w, hw, ew⟩ := (hα.periodic j).exists_mem_Ico₀ Real.two_pi_pos s
    obtain ⟨l, hl⟩ := hα.injective j s w ew
    by_cases hwΩ : w ∈ Ω j
    · rcases hwΩ with hW | hW
      · obtain ⟨x, ⟨hx1, hx2⟩, hxe⟩ := hW
        have hxe' : G i₀ x = α j s := hxe.trans ew.symm
        have hx2' : |x.2| < R := abs_lt.2 hx2
        have hx1' : |x.1 - u₀| < r := abs_lt.2 ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
        obtain rfl := hG.eq_of_apply_eq i₀ i x (v, c * h i v) (by linarith) (hcs i v).2.2.1
          (hxe'.trans e)
        obtain ⟨hy, k, hk⟩ := (hG.isBand i₀).injective (v, c * h i₀ v) x (hcs i₀ v).2.2.1
          (by linarith) (e.symm.trans hxe'.symm)
        simp only at hy hk
        have hv : v = x.1 + k * (2 * π) := by linarith
        exact Or.inr ⟨(hinsq x.1 x.2 hx1'.le hx2'.le).2 j ⟨s, hxe'.symm⟩, rfl, x, hx1', hx2',
          hxe', by rw [← hy, hv, (hhp i₀).int_mul k],
          (hsq x.1 x.2 (hx1'.le.trans hr'.le) (hx2'.le.trans hRρ)).1 ⟨j, s, hxe'.symm⟩, k, hv⟩
      · obtain ⟨p, ⟨hp, rfl⟩, hk⟩ := mem_iUnion₂.1 hW
        obtain ⟨k, hk⟩ := mem_iUnion.1 hk
        have hwk := Ioo_subset_Icc_self hk
        have es : α (J p) (w - k * (2 * π)) = α (J p) s := by
          rw [(hα.periodic (J p)).sub_int_mul_eq, ← ew]
        obtain ⟨x, hx, hxe⟩ := hstrip p hp _ hwk
        obtain rfl := hG.eq_of_apply_eq (I p) i x (v, c * h i v) hx (hcs i v).2.2.1
          (hxe.trans (es.trans e))
        refine Or.inl ⟨p, hp, rfl, rfl, k + l, ?_⟩
        have := htu p hp _ hwk v (es.trans e)
        push_cast
        linarith
    · exfalso
      refine hτC i v (c * h i v) (hcs i v).1 ?_
      show bandGraph G h c i v ∈ C
      rw [← e, ew]
      exact mem_iUnion.2 ⟨j, w, ⟨⟨hw.1, hw.2.le⟩, hwΩ⟩, rfl⟩
  have hX₀ : ∀ p ∈ X, p ∈ insert p₀ (A ∩ B) := fun p hp => Or.inr hp.1
  set T : S → S := fun p => α (J p) (t p)
  have hTV : ∀ p ∈ X, T p ∈ V p ∩ U p := fun p hp => hVw p hp _ (Ioo_subset_Icc_self (ht p hp))
  have hTmem : ∀ p ∈ X, T p ∈ range (α (J p)) ∧ T p ∈ range (bandGraph G h c (I p)) := fun p hp =>
    ⟨⟨_, rfl⟩, by obtain ⟨w, hw⟩ := hte p hp; exact ⟨w, hw.symm⟩⟩
  have htrans : IsTransverse α (bandGraph G h c) := by
    intro j i s v e
    rcases hclass j s i v e with ⟨p, hp, rfl, rfl, k, rfl⟩ | ⟨ej, ei, x, hx1, hx2, hxe, hxh,
      hxq, k, rfl⟩
    · rw [(periodic_curveVelocity (hα.contMDiff (J p)) (hα.periodic (J p))).int_mul k]
      refine htt p hp v (Eq.trans ?_ e)
      rw [(hα.periodic (J p)).int_mul k]
    · obtain rfl : i₀ = i := ei.symm
      obtain rfl : j₀ = j := ej.symm
      rw [(periodic_curveVelocity (hsys.contMDiff i₀) (hsys.periodic i₀)).int_mul k]
      obtain ⟨Q, hQ, hQ₀, hev', -⟩ := (hG.isBand i₀).exists_lift (g := fun _ => 0) (fun _ => rfl)
        (hα.contMDiff j₀) (q := x) (by linarith) hxe
      set X₁ : ℝ → ℝ := fun s => (Q s).1
      have hQd : HasDerivAt Q (deriv X₁ s, deriv (fun s => (Q s).2) s) s :=
        ((contDiffAt_fst.comp s hQ).differentiableAt (by simp)).hasDerivAt.prodMk
          ((contDiffAt_snd.comp s hQ).differentiableAt (by simp)).hasDerivAt
      have hqd : DifferentiableAt ℝ q x.1 := (W.contDiffOn.contDiffAt (Icc_mem_nhds
        (by linarith [(abs_lt.1 hx1).1]) (by linarith [(abs_lt.1 hx1).2]))).differentiableAt
          (by simp)
      have hevq : (fun s => (Q s).2) =ᶠ[𝓝 s] fun s => q (X₁ s) := by
        filter_upwards [hev', ((continuous_abs.continuousAt.comp
          ((continuous_fst.continuousAt.comp hQ.continuousAt).sub
            continuousAt_const)).eventually_lt (continuousAt_const (y := ρ))
          (show |(Q s).1 - u₀| < ρ by rw [hQ₀]; linarith)),
          ((continuous_abs.continuousAt.comp
            (continuous_snd.continuousAt.comp hQ.continuousAt)).eventually_lt
            (continuousAt_const (y := R)) (show |(Q s).2| < R by rw [hQ₀]; exact hx2))]
          with s' h1 h2 h3
        exact (hsq _ _ h2.le (h3.le.trans hRρ)).1 ⟨j₀, s', h1⟩
      have hY' : deriv (fun s => (Q s).2) s = deriv q x.1 * deriv X₁ s := by
        rw [hevq.deriv_eq]
        exact ((show DifferentiableAt ℝ q (X₁ s) by simp only [X₁, hQ₀]; exact hqd).hasDerivAt
          |>.comp s ((contDiffAt_fst.comp s hQ).differentiableAt (by simp)).hasDerivAt).deriv.trans
          (by simp only [X₁, hQ₀]; rfl)
      have hU' : deriv X₁ s ≠ 0 := fun h0 => hα.velocity_ne_zero j₀ s (by
        rw [(hG.isBand i₀).curveVelocity_eq hQd hev', hY', h0, mul_zero, Prod.mk_zero_zero,
          map_zero])
      have hne : deriv q x.1 ≠ c * deriv (h i₀) x.1 := by
        have huIcc : x.1 ∈ Icc (u₀ - r) (u₀ + r) :=
          ⟨by linarith [(abs_lt.1 hx1).1], by linarith [(abs_lt.1 hx1).2]⟩
        rcases lt_or_gt_of_ne hc0 with hc | hc
        · exact absurd (hxq.symm.trans hxh) (hcr.1 hc _ huIcc)
        · obtain ⟨a, -, b, -, hab, ha', hb'⟩ := hcr.2 hc
          rcases (hab _ huIcc).1 (hxq.symm.trans hxh) with e | e <;> rw [e] <;> assumption
      refine (hG.isBand i₀).signedArea_curveVelocity_ne_zero hQd
        ((hasDerivAt_id x.1).prodMk ((((hh i₀).differentiable (by simp)) x.1).hasDerivAt.const_mul
          c)) hev' EventuallyEq.rfl (hQ₀.trans (Prod.ext rfl hxh)) (by rw [hQ₀]; linarith) ?_
      simp only [hY', mul_one]
      intro h0
      refine hne ?_
      have h1 : deriv X₁ s * (c * deriv (h i₀) x.1 - deriv q x.1) = 0 := by linarith
      linarith [(mul_eq_zero.1 h1).resolve_left hU']
  refine ⟨hsys, htrans, T, fun p hp p' hp' e => ?_, fun p hp => ⟨(hTV p hp).2, fun j hj => ?_,
    fun i hi => ?_⟩, fun hc => Subset.antisymm ?_ ?_, fun hc => ?_⟩
  · exact hVd.eq (hX₀ p hp) (hX₀ p' hp') (Set.not_disjoint_iff.2 ⟨T p, (hTV p hp).1,
      e ▸ (hTV p' hp').1⟩)
  · obtain rfl : J p = j := by
      by_contra hne
      exact disjoint_left.1 (hα.disjoint hne) ⟨_, hJ p hp⟩ hj
    exact (hTmem p hp).1
  · obtain ⟨v, hv : G i (v, 0) = p⟩ := hi
    obtain rfl := hG.eq_of_apply_eq i (I p) (v, 0) (vw p, 0) (by simp) (by simp)
      (hv.trans (hI p hp).symm)
    exact (hTmem p hp).2
  · rintro y ⟨hyA, hyB⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hyA
    obtain ⟨i, v, hv⟩ := mem_iUnion.1 hyB
    rcases hclass j s i v hv.symm with ⟨p, hp, rfl, -, k, rfl⟩ | ⟨-, -, x, hx1, -, -, hxh, hxq, -⟩
    · exact ⟨p, hp, ((hα.periodic (J p)).int_mul k _).symm⟩
    · exact absurd (hxq.symm.trans hxh)
        (hcr.1 hc x.1 ⟨by linarith [(abs_lt.1 hx1).1], by linarith [(abs_lt.1 hx1).2]⟩)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_iUnion.2 ⟨_, (hTmem p hp).1⟩, mem_iUnion.2 ⟨_, (hTmem p hp).2⟩⟩
  · obtain ⟨a, ha, b, hb, hab, -, -⟩ := hcr.2 hc
    have haI : a ∈ Icc (u₀ - r) (u₀ + r) := ⟨ha.1.le, by linarith [ha.2, hr.1]⟩
    have hbI : b ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith [hb.1, hr.1], hb.2.le⟩
    have hqa : q a = c * h i₀ a := (hab a haI).2 (Or.inl rfl)
    have hqb : q b = c * h i₀ b := (hab b hbI).2 (Or.inr rfl)
    have hpt : ∀ w ∈ Icc (u₀ - r) (u₀ + r), q w = c * h i₀ w →
        G i₀ (w, q w) ∈ V p₀ ∩ U p₀ ∧ G i₀ (w, q w) ∈ range (α j₀) ∧
          G i₀ (w, q w) ∈ range (bandGraph G h c i₀) := by
      intro w hw e
      have hw' : |w - u₀| ≤ r := abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have hy : |q w| ≤ R := by rw [e]; exact (hcs i₀ w).2.1.le
      obtain ⟨hv, hj⟩ := hinsq w (q w) hw' hy
      obtain ⟨j, s, hs⟩ := (hsq w (q w) (hw'.trans hr'.le) (hy.trans hRρ)).2 rfl
      exact ⟨hv, by rw [← hj j ⟨s, hs⟩]; exact ⟨s, hs⟩, w, by rw [e]; rfl⟩
    have hsep : ∀ w ∈ Icc (u₀ - r) (u₀ + r), q w = c * h i₀ w →
        G i₀ (w, q w) ∉ T '' X := by
      rintro w hw e ⟨p, hp, hpe⟩
      exact hp.2 (hVd.eq (hX₀ p hp) (mem_insert _ _) (Set.not_disjoint_iff.2
        ⟨T p, (hTV p hp).1, hpe ▸ (hpt w hw e).1.1⟩))
    refine ⟨a, ⟨by linarith [ha.1], ha.2⟩, b, ⟨hb.1, by linarith [hb.2]⟩, hqa, hqb,
      fun u hu e => ?_, fun u hu => ?_, Subset.antisymm ?_ ?_, fun e => ?_, ?_⟩
    · rcases (hab u ⟨by linarith [hu.1, haI.1], by linarith [hu.2, hbI.2]⟩).1 e with rfl | rfl
      exacts [lt_irrefl _ hu.1, lt_irrefl _ hu.2]
    · have huI : u ∈ Icc (u₀ - r) (u₀ + r) :=
        ⟨by linarith [hu.1, haI.1], by linarith [hu.2, hbI.2]⟩
      refine ⟨?_, (hcs i₀ u).2.1.le.trans hRρ⟩
      exact hqbound u huI
    · rintro y ⟨hyA, hyB⟩
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hyA
      obtain ⟨i, v, hv⟩ := mem_iUnion.1 hyB
      rcases hclass j s i v hv.symm with
        ⟨p, hp, rfl, -, k, rfl⟩ | ⟨-, -, x, hx1, -, hxe, hxh, hxq, -⟩
      · exact Or.inl ⟨p, hp, ((hα.periodic (J p)).int_mul k _).symm⟩
      · refine Or.inr ?_
        rw [← hxe, show x = (x.1, q x.1) from Prod.ext rfl hxq]
        rcases (hab x.1 ⟨by linarith [(abs_lt.1 hx1).1], by linarith [(abs_lt.1 hx1).2]⟩).1
          (hxq.symm.trans hxh) with e | e <;> rw [e]
        exacts [Or.inl rfl, Or.inr rfl]
    · rintro y (⟨p, hp, rfl⟩ | rfl | rfl)
      · exact ⟨mem_iUnion.2 ⟨_, (hTmem p hp).1⟩, mem_iUnion.2 ⟨_, (hTmem p hp).2⟩⟩
      · exact ⟨mem_iUnion.2 ⟨_, (hpt a haI hqa).2.1⟩, mem_iUnion.2 ⟨_, (hpt a haI hqa).2.2⟩⟩
      · exact ⟨mem_iUnion.2 ⟨_, (hpt b hbI hqb).2.1⟩, mem_iUnion.2 ⟨_, (hpt b hbI hqb).2.2⟩⟩
    · have := (hG.isBand i₀).eq_of_abs_lt (p := (a, q a)) (q := (b, q b))
        (by rw [hqa]; exact (hcs i₀ a).2.2.1) (by rw [hqb]; exact (hcs i₀ b).2.2.1) e
        (show |a - b| < 2 * π by
          rw [abs_lt]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, Real.two_le_pi, hr'])
      linarith [congrArg Prod.fst this, ha.2, hb.1]
    · rintro x (rfl | rfl)
      · exact ⟨(hpt a haI hqa).1.2, hsep a haI hqa, (hpt a haI hqa).2.2, fun j hj => by
          obtain rfl : j = j₀ := by
            by_contra hne
            exact disjoint_left.1 (hα.disjoint hne) hj ⟨σ₀, hσ₀⟩
          exact (hpt a haI hqa).2.1⟩
      · exact ⟨(hpt b hbI hqb).1.2, hsep b hbI hqb, (hpt b hbI hqb).2.2, fun j hj => by
          obtain rfl : j = j₀ := by
            by_contra hne
            exact disjoint_left.1 (hα.disjoint hne) hj ⟨σ₀, hσ₀⟩
          exact (hpt b hbI hqb).2.1⟩

end FarFloer.Signs

end
