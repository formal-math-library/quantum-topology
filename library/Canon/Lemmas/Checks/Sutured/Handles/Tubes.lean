/-
The trajectories that leave the boxes about the saddles.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Boxes

/-!
# Tubes above the boxes

The trajectories that leave a box near its axis reach the top and never come back to a box.

## Main definitions

* `Checks.Handles.IsTubes u g b c r τ`: boxes with the times `τ` from their ends to the top.

## Main results

* `Checks.Handles.IsSide.exists_tubes`
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Boxes with a radius `r` such that the trajectories through the ends `(ζ, σ)`, where `σ` is `1`
or `-1` and `‖ζ‖ ≤ r`, reach the top in the time `τ` and do not return to the part of radius `r` of
a box. -/
structure IsTubes {d : ℕ} (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (g : M → ℝ) (b : Fin d → M)
    (c : Fin d → Plane × ℝ → M) (r : ℝ) (τ : M → ℝ) : Prop
    extends IsBoxes u g b c where
  radius : r ∈ Ioc (0 : ℝ) 1
  continuousOn : ∀ j σ, |σ| = 1 → ContinuousOn (fun ζ => τ (c j (ζ, σ))) (closedBall 0 r)
  top : ∀ j ζ σ, |σ| = 1 → ‖ζ‖ ≤ r → 0 < τ (c j (ζ, σ)) ∧
    ∃ y, g y = 1 ∧ CurveReaches u (c j (ζ, σ)) (τ (c j (ζ, σ))) y
  no_return : ∀ j k ζ σ p t, |σ| = 1 → ‖ζ‖ ≤ r → ‖p.1‖ ≤ r → |p.2| ≤ 1 → 0 < t →
    ¬ CurveReaches u (c j (ζ, σ)) t (c k p)

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ} {b : Fin d → M}
  {c : Fin d → Plane × ℝ → M}

/-- An endless curve given by its points. -/
theorem IsClimb.runsInto_of_tendsto (h : IsClimb u g) {x p : M} {y : ℝ → M}
    (hy : ∀ᶠ r in atTop, CurveReaches u x r (y r)) (hp : Tendsto y atTop (𝓝 p)) :
    RunsInto u x p := by
  obtain ⟨C, hC, hC0, -⟩ := exists_endless_of_tendsto h.smooth (l := atTop)
    (qs := fun _ : ℝ => x) (ys := y) (ts := id) hy tendsto_const_nhds tendsto_id
  refine ⟨C, hC, hC0, hp.congr' ?_⟩
  filter_upwards [hy, eventually_ge_atTop 0] with r hr hr0
  have h1 := CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici (mem_Ici.2 hr0)
  rw [hC0, sub_zero] at h1
  exact hr.eq h.smooth h1

/-- Trajectories near one that reaches the top reach it. -/
theorem IsClimb.eventually_top (h : IsClimb u g) {x : M}
    (hx : ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u x t y) :
    ∀ᶠ x' in 𝓝 x, ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u x' t y := by
  obtain ⟨t, y, ht, hy, hxy⟩ := hx
  by_contra hfr
  have : Nonempty M := ⟨x⟩
  have hne : (𝓝 x ⊓ 𝓟 {x' | ¬ ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u x' t y}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hfr)
  have hend : ∀ᶠ x' in 𝓝 x ⊓ 𝓟 {x' | ¬ ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u x' t y},
      ∃ z, CurveReaches u x' (t + 1) z :=
    mem_inf_of_right (mem_principal.2 fun x' hx' =>
      (h.reaches_or_endless x').resolve_left hx' (t + 1) (by linarith))
  choose! Z hZ using fun (x' : M) (hx' : ∃ z, CurveReaches u x' (t + 1) z) => hx'
  obtain ⟨z, hz, -⟩ := exists_curveReaches_of_tendsto h.smooth (qs := id)
    (hend.mono fun x' hx' => hZ x' hx') (tendsto_id.mono_left inf_le_left) tendsto_const_nhds
  exact h.top hy (by linarith : 0 < t + 1 - t) (curveReaches_between h.smooth hxy hz)

section

variable (h : IsSide u g b) (hc : IsBoxes u g b c)

include h hc

omit [CompactSpace M] [T2Space M] in
/-- A box contains no zero but its centre. -/
theorem field_ne_zero {j : Fin d} {p : Plane × ℝ} (hp : p ∈ box) (h0 : p ≠ 0) : u (c j p) ≠ 0 :=
  fun hu => by
    obtain ⟨k, hk⟩ := (h.zero_iff _ (hc.pos j p hp).le).1 hu
    refine h0 (hc.inj j k p hp 0 (by simp [box]) ?_).2
    rw [hc.zero k, hk]

/-- The axis of a box runs back into the centre. -/
theorem runsInto_axis {j : Fin d} {η : ℝ} (hη : |η| ≤ 2) :
    RunsInto (fun q => -u q) (c j (0, η)) (b j) := by
  have hbox : ∀ r, 0 ≤ r → ((0 : Plane), Real.exp (-r) * η) ∈ box := fun r hr => by
    refine ⟨by simp, ?_⟩
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg η) (Real.exp_le_one_iff.2 (by linarith))).trans hη
  refine h.neg.runsInto_of_tendsto (y := fun r => c j (0, Real.exp (-r) * η))
    ((eventually_ge_atTop 0).mono fun r hr => ?_) ?_
  · have h1 := hc.reaches j (0, η) (-r) ⟨by simp, hη⟩ (by simpa using hbox r hr)
    simpa using h1.neg
  · have h1 : Tendsto (fun r : ℝ => ((0 : Plane), Real.exp (-r) * η)) atTop (𝓝 0) := by
      refine Tendsto.prodMk_nhds tendsto_const_nhds ?_
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const η
    rw [← hc.zero j]
    exact (hc.continuousAt j 0 (by simp [box])).tendsto.comp h1

/-- The trajectories of the axis reach the top. -/
theorem axis_reaches_top {j : Fin d} {η : ℝ} (h0 : η ≠ 0) (hη : |η| ≤ 2) :
    ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u (c j (0, η)) t y := by
  have hbox : ((0 : Plane), η) ∈ box := ⟨by simp, hη⟩
  have hu := field_ne_zero h hc (j := j) hbox fun e => h0 (congrArg Prod.snd e)
  refine (h.reaches_or_endless _).resolve_right fun hall => ?_
  obtain ⟨p, hp, hlt, hrun⟩ := h.exists_runsInto hall hu
  obtain ⟨k, rfl⟩ := (h.zero_iff p ((hc.pos j _ hbox).trans hlt).le).1 hp
  exact h.not_joined j k _ hu (runsInto_axis h hc hη) hrun

/-- **No return.**  Trajectories near the axis do not come back. -/
theorem eventually_no_return (j k : Fin d) {σ : ℝ} (hσ : |σ| = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ζ p t, ‖ζ‖ ≤ r → ‖p.1‖ ≤ r → |p.2| ≤ 1 → 0 < t →
      ¬ CurveReaches u (c j (ζ, σ)) t (c k p) := by
  by_contra hfr
  have hne : (𝓝[>] (0 : ℝ) ⊓ 𝓟 {r | ¬ ∀ ζ p t, ‖ζ‖ ≤ r → ‖p.1‖ ≤ r → |p.2| ≤ 1 → 0 < t →
      ¬ CurveReaches u (c j (ζ, σ)) t (c k p)}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hfr)
  set l := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ 𝓟 {r | ¬ ∀ ζ p t, ‖ζ‖ ≤ r → ‖p.1‖ ≤ r → |p.2| ≤ 1 →
    0 < t → ¬ CurveReaches u (c j (ζ, σ)) t (c k p)})
  have hl := Ultrafilter.of_le (𝓝[>] (0 : ℝ) ⊓ 𝓟 {r | ¬ ∀ ζ p t, ‖ζ‖ ≤ r → ‖p.1‖ ≤ r → |p.2| ≤ 1 →
    0 < t → ¬ CurveReaches u (c j (ζ, σ)) t (c k p)})
  have hl0 : Tendsto id (l : Filter ℝ) (𝓝 0) := hl.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have hex : ∀ᶠ r in (l : Filter ℝ), ∃ ζ p t, ‖ζ‖ ≤ r ∧ ‖p.1‖ ≤ r ∧ |p.2| ≤ 1 ∧ 0 < t ∧
      CurveReaches u (c j (ζ, σ)) t (c k p) := by
    filter_upwards [hl (mem_inf_of_right (mem_principal_self _))] with r hr
    simpa using hr
  choose! ζ p t h1 h2 h3 h4 h5 using fun (r : ℝ) (hr : ∃ ζ p t, ‖ζ‖ ≤ r ∧ ‖p.1‖ ≤ r ∧ |p.2| ≤ 1 ∧
    0 < t ∧ CurveReaches u (c j (ζ, σ)) t (c k p)) => hr
  have hζ : Tendsto ζ (l : Filter ℝ) (𝓝 0) :=
    squeeze_zero_norm' (hex.mono fun r hr => h1 r hr) hl0
  have hp1 : Tendsto (fun r => (p r).1) (l : Filter ℝ) (𝓝 0) :=
    squeeze_zero_norm' (hex.mono fun r hr => h2 r hr) hl0
  obtain ⟨η, hη, hpη⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc (-1 : ℝ) 1)
    (l.map fun r => (p r).2) (hex.mono fun r hr => abs_le.1 (h3 r hr))
  have hp : Tendsto p (l : Filter ℝ) (𝓝 (0, η)) := hp1.prodMk_nhds hpη
  have hbσ : ((0 : Plane), σ) ∈ box := ⟨by simp, by rw [hσ]; norm_num⟩
  have hbη : ((0 : Plane), η) ∈ box := ⟨by simp, (abs_le.2 hη).trans one_le_two⟩
  have hx : Tendsto (fun r => c j (ζ r, σ)) (l : Filter ℝ) (𝓝 (c j (0, σ))) :=
    (hc.continuousAt j _ hbσ).tendsto.comp (hζ.prodMk_nhds tendsto_const_nhds)
  have hy : Tendsto (fun r => c k (p r)) (l : Filter ℝ) (𝓝 (c k (0, η))) :=
    (hc.continuousAt k _ hbη).tendsto.comp hp
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  by_cases hB : ∃ B, ∀ᶠ r in (l : Filter ℝ), t r ≤ B
  · obtain ⟨B, hB⟩ := hB
    obtain ⟨s, hs, hts⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc 0 B) (l.map t)
      (show ∀ᶠ r in (l : Filter ℝ), t r ∈ Icc 0 B by
        filter_upwards [hB, hex] with r hr hr' using ⟨(h4 r hr').le, hr⟩)
    have hts : Tendsto t (l : Filter ℝ) (𝓝 s) := hts
    obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto h.smooth (hex.mono fun r hr => h5 r hr)
      hx hts
    obtain rfl := tendsto_nhds_unique hlim hy
    -- in the limit the point has not moved
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    have h6 : ((0 : Plane), Real.exp (-s) * η) ∈ box := ⟨by simp, by
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_of_le_one_left (abs_nonneg η) hexp).trans hbη.2⟩
    have h7 := hc.reaches k (0, η) (-s) hbη (by simpa using h6)
    simp only [smul_zero] at h7
    obtain ⟨rfl, h8⟩ := hc.inj j k _ hbσ _ h6 (hz.symm.eq h.smooth h7)
    have h9 : σ = Real.exp (-s) * η := congrArg Prod.snd h8
    have hs0 : s = 0 := by
      refine le_antisymm (neg_nonneg.1 (Real.one_le_exp_iff.1 ?_)) hs.1
      rw [← hσ, h9, abs_mul, Real.abs_exp]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 hη)
    rw [hs0] at hts
    have hsmall : ∀ᶠ r in (l : Filter ℝ), Real.exp (t r) < 2 := by
      have := (Real.continuous_exp.tendsto 0).comp hts
      rw [Real.exp_zero] at this
      exact this.eventually (eventually_lt_nhds one_lt_two)
    obtain ⟨r, hr, hr2, hr'⟩ := (hsmall.and ((hl0.eventually (eventually_lt_nhds two_pos)).and
      hex)).exists
    have hr2 : r < 2 := hr2
    have h10 : (ζ r, σ) ∈ box := ⟨(h1 r hr').trans hr2.le, hbσ.2⟩
    have h11 : (Real.exp (-t r) • ζ r, Real.exp (t r) * σ) ∈ box := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (by linarith [h4 r hr']))).trans h10.1
      · rw [abs_mul, Real.abs_exp, hσ, mul_one]
        exact hr.le
    have h12 := hc.inj j j _ ⟨(h2 r hr').trans hr2.le, (h3 r hr').trans one_le_two⟩ _ h11
      ((h5 r hr').eq h.smooth (hc.reaches j (ζ r, σ) (t r) h10 h11))
    have h13 := h3 r hr'
    rw [h12.2, abs_mul, Real.abs_exp, hσ, mul_one, Real.exp_le_one_iff] at h13
    exact absurd h13 (not_le.2 (h4 r hr'))
  · have htop : Tendsto t (l : Filter ℝ) atTop := tendsto_atTop.2 fun B => by
      have := (not_exists.1 hB) B
      exact (Ultrafilter.eventually_not.2 this).mono fun i hi => (not_le.1 hi).le
    obtain ⟨C, hC, hC0, -⟩ := exists_endless_of_tendsto h.smooth (hex.mono fun r hr => h5 r hr)
      hx htop
    obtain ⟨T, y, hT, hy, hxy⟩ := axis_reaches_top h hc (j := j) hσ0 hbσ.2
    have h6 := CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici
      (mem_Ici.2 (by linarith : 0 ≤ T + 1))
    rw [hC0, sub_zero] at h6
    exact h.toIsClimb.top hy (by linarith : 0 < T + 1 - T) (curveReaches_between h.smooth hxy h6)

omit hc in
/-- **The saddles of a side have tubes.** -/
theorem _root_.Checks.Handles.IsSide.exists_tubes : ∃ c r τ, IsTubes u g b c r τ := by
  obtain ⟨c, hc⟩ := h.exists_boxes
  set T : Set M := {x | ∃ t y, 0 ≤ t ∧ g y = 1 ∧ CurveReaches u x t y}
  obtain ⟨τ, hτ, hτT⟩ := exists_stopTime (K := T) (N := univ) (F := {y | g y = 1}) h.smooth
    isClosed_univ (isClosed_eq h.continuous continuous_const) (fun _ _ _ _ _ _ => mem_univ _)
    (fun z hz y _ t ht => h.top hz ht)
      fun x ⟨t, y, ht, hy, hxy⟩ => ⟨t, ht, y, ⟨hy, mem_univ y⟩, hxy⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s : Bool, ∀ j, (∀ ζ, ‖ζ‖ ≤ r → c j (ζ, cond s 1 (-1)) ∈ T) ∧
      ∀ k ζ p t, ‖ζ‖ ≤ r → ‖p.1‖ ≤ r → |p.2| ≤ 1 → 0 < t →
        ¬ CurveReaches u (c j (ζ, cond s 1 (-1))) t (c k p) := by
    refine eventually_all.2 fun s => eventually_all.2 fun j => ?_
    have hs : |(cond s 1 (-1) : ℝ)| = 1 := by cases s <;> simp
    have hbox : ((0 : Plane), (cond s 1 (-1) : ℝ)) ∈ box := ⟨by simp, by rw [hs]; norm_num⟩
    refine Filter.Eventually.and ?_ (eventually_all.2 fun k => eventually_no_return h hc j k hs)
    have h1 : ContinuousAt (fun ζ : Plane => c j (ζ, cond s 1 (-1))) 0 :=
      (hc.continuousAt j _ hbox).comp (f := fun ζ : Plane => (ζ, (cond s 1 (-1) : ℝ)))
        (by fun_prop)
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      (h1.eventually (h.eventually_top (axis_reaches_top h hc (fun e => by
        rw [e] at hs; simp at hs) hbox.2)))
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hε)] with r hr ζ hζ
    exact hsub (mem_closedBall_zero_iff.2 (hζ.trans hr))
  obtain ⟨r, hr, hr1, hr0⟩ := (hev.and (Filter.Eventually.and
    (nhdsWithin_le_nhds (Iic_mem_nhds one_pos)) self_mem_nhdsWithin)).exists
  have hσ : ∀ σ : ℝ, |σ| = 1 → ∃ s : Bool, σ = cond s 1 (-1) := fun σ hσ =>
    ((abs_eq zero_le_one).1 hσ).elim (fun e => ⟨true, e⟩) fun e => ⟨false, e⟩
  refine ⟨c, r, τ, hc, ⟨hr0, hr1⟩, fun j σ h1 => ?_, fun j ζ σ h1 hζ => ?_,
    fun j k ζ σ p t h1 => ?_⟩
  · obtain ⟨s, rfl⟩ := hσ σ h1
    refine hτ.comp (fun ζ hζ => ?_) fun ζ hζ => (hr s j).1 ζ (mem_closedBall_zero_iff.1 hζ)
    have hζ' : ‖ζ‖ ≤ 1 := (mem_closedBall_zero_iff.1 hζ).trans hr1
    exact ((hc.continuousAt j (ζ, cond s 1 (-1)) ⟨hζ'.trans one_le_two, by
      show |(cond s 1 (-1) : ℝ)| ≤ 2
      rw [h1]; norm_num⟩).comp (f := fun ζ : Plane => (ζ, (cond s 1 (-1) : ℝ)))
        (by fun_prop)).continuousWithinAt
  · obtain ⟨s, rfl⟩ := hσ σ h1
    obtain ⟨h2, y, hy, hxy⟩ := hτT _ ((hr s j).1 ζ hζ)
    refine ⟨h2.lt_of_ne fun e => ?_, y, hy.1, hxy⟩
    rw [← e] at hxy
    obtain ⟨C, -, h3, h4⟩ := hxy
    have h5 := (abs_lt.1 (h.abs_lt _ (hc.mem_interior j (ζ, cond s 1 (-1))
      ⟨(hζ.trans hr1).trans one_le_two, by
        show |(cond s 1 (-1) : ℝ)| ≤ 2
        rw [h1]; norm_num⟩))).2
    rw [← h3, h4, hy.1] at h5
    exact lt_irrefl _ h5
  · obtain ⟨s, rfl⟩ := hσ σ h1
    exact (hr s j).2 k ζ p t

end

end Checks.Handles

end
