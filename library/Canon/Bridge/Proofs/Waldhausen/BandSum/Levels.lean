/-
Parallels at small levels about two arcs.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Junction
import Canon.Bridge.Proofs.Waldhausen.BandSum.TurnLoop

/-!
# Small levels about two arcs

What holds of the parallels of two cores at all small levels, near two arcs with common ends.

## Main results

* `WaldhausenSphere.Band.Tube.eventually_arc_off`: the parallels of the second arc are off the
  first core and its parallel.
* `WaldhausenSphere.Band.periodicHomotopic_turnPath`: lowering the level of a turning path.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

/-- A condition open about a segment holds on moving segments with nearly the same ends. -/
theorem eventually_forall_Icc {P : ℝ → ℝ → Prop} {f g : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (hfg : f 0 ≤ g 0)
    (hP : ∀ y ∈ Icc (f 0) (g 0), ∀ᶠ p in 𝓝 ((0 : ℝ), y), P p.1 p.2) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ y ∈ Icc (f e) (g e), P e y := by
  have key : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, P e (f e + s * (g e - f e)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
      have hy : f 0 + s * (g 0 - f 0) ∈ Icc (f 0) (g 0) :=
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      have hc : ContinuousAt (fun q : ℝ × ℝ => (q.1, f q.1 + q.2 * (g q.1 - f q.1)))
          ((0 : ℝ), s) :=
        continuousAt_fst.prodMk ((hf.comp_of_eq continuousAt_fst rfl).add
          (continuousAt_snd.mul
            ((hg.comp_of_eq continuousAt_fst rfl).sub (hf.comp_of_eq continuousAt_fst rfl))))
      exact (hc.tendsto.eventually (hP _ hy) :)
  filter_upwards [key] with e he y hy
  obtain ⟨h1, h2⟩ := hy
  rcases (h1.trans h2).eq_or_lt with h | h
  · convert he 0 (left_mem_Icc.2 zero_le_one) using 1
    linarith
  · convert he ((y - f e) / (g e - f e))
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ using 1
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne'), add_sub_cancel]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band

/-- Parallels of a core at a small level stay where the core is, if that is open. -/
theorem eventually_strip_mem (a : Band h) {U : Set N} (hU : IsOpen U) {y : ℝ}
    (hy : a.strip (0, y) ∈ U) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y), |p.1| < Real.log 2 ∧ a.strip p ∈ U := by
  have hl : |((0 : ℝ), y).1| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hl,
    (a.contMDiffAt_strip hl).continuousAt.eventually_mem (hU.mem_nhds hy)] with p h1 h2
  exact ⟨h1, h2⟩

/-- Where a radius has positive slope along a core it keeps it on nearby parallels. -/
theorem Tube.eventually_slope_pos {a c : Band h} (T : c.Tube) {y : ℝ} (σ : ℝ)
    (hd : a.strip (0, y) ∈ T.dom)
    (hy : 0 < σ * deriv (fun u => T.radial (a.strip (0, u))) y) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y), |p.1| < Real.log 2 ∧ a.strip p ∈ T.dom ∧
      0 < σ * deriv (fun u => T.radial (a.strip (p.1, u))) p.2 := by
  filter_upwards [a.eventually_strip_mem T.isOpen_dom hd,
    ((T.continuousAt_deriv_radial (p := ((0 : ℝ), y)) (by simpa using Real.log_pos one_lt_two)
      hd).tendsto.const_mul σ).eventually_const_lt hy] with p h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-- A radius of positive slope between two points of a parallel increases. -/
theorem Tube.strictMonoOn_radial {a c : Band h} (T : c.Tube) {e l r : ℝ} (σ : ℝ)
    (hs : ∀ y ∈ Icc l r, |e| < Real.log 2 ∧ a.strip (e, y) ∈ T.dom ∧
      0 < σ * deriv (fun u => T.radial (a.strip (e, u))) y) :
    StrictMonoOn (fun y => σ * T.radial (a.strip (e, y))) (Icc l r) := by
  have hd : ∀ y ∈ Icc l r, ContDiffAt ℝ ∞ (fun u => T.radial (a.strip (e, u))) y := fun y hy =>
    T.contDiffAt_radial_strip (hs y hy).1 (g := fun u => u) contDiffAt_id (hs y hy).2.1
  refine strictMonoOn_of_deriv_pos (convex_Icc l r) (fun y hy =>
    ((hd y hy).continuousAt.const_mul σ).continuousWithinAt) fun y hy => ?_
  rw [deriv_const_mul _ ((hd y (interior_subset hy)).differentiableAt (by simp))]
  exact (hs y (interior_subset hy)).2.2

/-- **The parallels of an arc leaving another core to its positive side** are, between their
meetings with the parallel of that core at a small positive level, off both. -/
theorem Tube.eventually_arc_off [T2Space N] {a g : Band h} (Ta : a.Tube) {wa wb : ℝ}
    (hw : wa < wb) (hdwa : g.strip (0, wa) ∈ Ta.dom) (hdwb : g.strip (0, wb) ∈ Ta.dom)
    (hXa : 0 < deriv (fun u => Ta.radial (g.strip (0, u))) wa)
    (hXb : deriv (fun u => Ta.radial (g.strip (0, u))) wb < 0)
    (hint : ∀ w ∈ Ioo wa wb, g.strip (0, w) ∉ a.core) {waf wbf : ℝ → ℝ}
    (cwa : ContinuousAt waf 0) (cwb : ContinuousAt wbf 0) (hwa0 : waf 0 = wa) (hwb0 : wbf 0 = wb)
    (hmeet : ∀ᶠ e in 𝓝 (0 : ℝ),
      Ta.radial (g.strip (e, waf e)) = e ∧ Ta.radial (g.strip (e, wbf e)) = e) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ Ioo (waf ε) (wbf ε),
      g.strip (ε, w) ∉ a.core ∧ ∀ y, g.strip (ε, w) ≠ a.strip (ε, y) := by
  have hl0 : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  obtain ⟨ρ₁, hρ₁, hwin₁⟩ := Metric.eventually_nhds_iff_ball.1
    (Ta.eventually_slope_pos 1 hdwa (by simpa using hXa))
  obtain ⟨ρ₂, hρ₂, hwin₂⟩ := Metric.eventually_nhds_iff_ball.1
    (Ta.eventually_slope_pos (-1) hdwb (by simpa using neg_pos.2 hXb))
  set ρ := min (min ρ₁ ρ₂ / 2) ((wb - wa) / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by linarith)
  have hρ' : ρ < ρ₁ ∧ ρ < ρ₂ ∧ ρ ≤ (wb - wa) / 2 :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_left ρ₁ ρ₂]),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right ρ₁ ρ₂]), min_le_right _ _⟩
  have Ewin : ∀ᶠ e in 𝓝 (0 : ℝ),
      (∀ w ∈ Icc (waf e) (wa + ρ), |e| < Real.log 2 ∧ g.strip (e, w) ∈ Ta.dom ∧
        0 < 1 * deriv (fun u => Ta.radial (g.strip (e, u))) w) ∧
      ∀ w ∈ Icc (wb - ρ) (wbf e), |e| < Real.log 2 ∧ g.strip (e, w) ∈ Ta.dom ∧
        0 < -1 * deriv (fun u => Ta.radial (g.strip (e, u))) w := by
    refine .and ?_ ?_
    · refine eventually_forall_Icc cwa continuousAt_const (by rw [hwa0]; linarith) fun w hw1 => ?_
      rw [hwa0] at hw1
      refine eventually_of_mem (isOpen_ball.mem_nhds ?_) hwin₁
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, by linarith [hw1.1], by linarith [hw1.2, hρ'.1]⟩
    · refine eventually_forall_Icc continuousAt_const cwb (by rw [hwb0]; linarith) fun w hw1 => ?_
      rw [hwb0] at hw1
      refine eventually_of_mem (isOpen_ball.mem_nhds ?_) hwin₂
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, by linarith [hw1.1, hρ'.2.1], by linarith [hw1.2]⟩
  have hacl : IsClosed a.core := a.isCompact_core.isClosed
  have Emid : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ w ∈ Icc (wa + ρ) (wb - ρ),
      g.strip (e, w) ∉ a.core ∧ ∀ y ∈ Icc (0 : ℝ) 1, g.strip (e, w) ≠ a.strip (e, y) := by
    have hmid : ∀ w ∈ Icc (wa + ρ) (wb - ρ), g.strip (0, w) ∉ a.core := fun w hw1 =>
      hint w ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
    have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ q ∈ Icc (wa + ρ) (wb - ρ) ×ˢ Icc (0 : ℝ) 1,
        g.strip (e, q.1) ≠ a.strip (e, q.2) := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun q hq => ?_
      have hne : g.strip (0, q.1) ≠ a.strip (0, q.2) := fun he =>
        hmid _ hq.1 (he ▸ a.range_strip_zero ▸ mem_range_self q.2)
      have c1 : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => g.strip (z.1, z.2.1)) (0, q) :=
        (g.contMDiffAt_strip (p := ((0 : ℝ), q.1)) hl0).continuousAt.comp_of_eq
          (by fun_prop) rfl
      have c2 : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => a.strip (z.1, z.2.2)) (0, q) :=
        (a.contMDiffAt_strip (p := ((0 : ℝ), q.2)) hl0).continuousAt.comp_of_eq
          (by fun_prop) rfl
      exact (c1.prodMk c2).eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds hne)
    have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ w ∈ Icc (wa + ρ) (wb - ρ), g.strip (e, w) ∉ a.core :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun w hw1 =>
        (g.eventually_strip_mem hacl.isOpen_compl (hmid w hw1)).mono fun p hp => hp.2
    filter_upwards [h1, h2] with e h1 h2 w hw1
    exact ⟨h2 w hw1, fun y hy1 => h1 (w, y) ⟨hw1, hy1⟩⟩
  filter_upwards [self_mem_nhdsWithin, (hmeet.and (Ewin.and (Emid.and
    ((cwa.tendsto.eventually_lt_const (show waf 0 < wa + ρ by rw [hwa0]; linarith)).and
      ((cwb.tendsto.eventually_const_lt (show wb - ρ < wbf 0 by rw [hwb0]; linarith)).and
        ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
          Ta.width_pos)))))).filter_mono nhdsWithin_le_nhds]
    with ε (hε : 0 < ε) ⟨⟨hXa1, hXb1⟩, ⟨hwl, hwr⟩, hmid, o3, o4, o7⟩ w hw1
  have hεl : |ε| < Real.log 2 := Ta.abs_lt_log o7
  have mL := Ta.strictMonoOn_radial 1 hwl
  have mR := Ta.strictMonoOn_radial (-1) hwr
  have hoff : ∀ w, g.strip (ε, w) ∈ Ta.dom → ε < Ta.radial (g.strip (ε, w)) →
      g.strip (ε, w) ∉ a.core ∧ ∀ y, g.strip (ε, w) ≠ a.strip (ε, y) := fun w hd hlt =>
    ⟨fun hm => (hε.trans hlt).ne'
        ((Ta.mem_core_iff (g.map_strip (p := (ε, w)) hεl)).1 hm).2,
      fun y he => hlt.ne' (by rw [he, (Ta.strip_mem (p := (ε, y)) o7).2])⟩
  rcases le_or_gt w (wa + ρ) with h1 | h1
  · refine hoff w (hwl w ⟨hw1.1.le, h1⟩).2.1 ?_
    have h' := mL (left_mem_Icc.2 o3.le) ⟨hw1.1.le, h1⟩ hw1.1
    simp only [one_mul, hXa1] at h'
    exact h'
  rcases le_or_gt (wb - ρ) w with h2 | h2
  · refine hoff w (hwr w ⟨h2, hw1.2.le⟩).2.1 ?_
    have h' := mR ⟨h2, hw1.2.le⟩ (right_mem_Icc.2 o4.le) hw1.2
    simp only [neg_mul, one_mul, hXb1] at h'
    linarith
  refine ⟨(hmid w ⟨h1.le, h2.le⟩).1, fun y => ?_⟩
  have hy0 := a.strip_add_int ε (Int.fract y) ⌊y⌋
  rw [Int.fract_add_floor] at hy0
  rw [hy0]
  exact (hmid w ⟨h1.le, h2.le⟩).2 _ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩

/-- **The parallels of the middle of an arc** are off another arc with the same ends whose interior
is off the first core. -/
theorem eventually_middle_off [T2Space N] (a g : Band h) {ya yb wa wb δ : ℝ} (hy : ya < yb)
    (hy' : yb < ya + 1) (hδ : 0 < δ) (hb : a.strip (0, yb) = g.strip (0, wa))
    (ha : a.strip (0, ya) = g.strip (0, wb)) (hint : ∀ w ∈ Ioo wa wb, g.strip (0, w) ∉ a.core) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ y ∈ Icc (ya + δ) (yb - δ),
      a.strip (e, y) ∉ (fun w => g.strip (0, w)) '' Icc wa wb := by
  have hl0 : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hγc : IsClosed ((fun w => g.strip (0, w)) '' Icc wa wb) :=
    (isCompact_Icc.image_of_continuousOn fun w _ => ((g.contMDiffAt_strip_line hl0
      (g := fun u => u) contDiffAt_id).continuousAt (x := w)).continuousWithinAt).isClosed
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy1 =>
      (a.eventually_strip_mem hγc.isOpen_compl ?_).mono fun p hp => hp.2
  rintro ⟨w, hw1, he⟩
  have hsame : ∀ {u : ℝ}, u ∈ Icc ya yb → a.strip (0, y) ≠ a.strip (0, u) ∨ y = u := by
    intro u hu
    by_cases hyu : y = u
    · exact Or.inr hyu
    refine Or.inl fun he' => hyu ?_
    obtain ⟨-, n, hn⟩ := (a.strip_eq_strip_iff (p := (0, y)) (q := (0, u)) hl0 hl0).1 he'
    dsimp only at hn
    have b1 : (n : ℝ) < 1 := by linarith [hy1.1, hy1.2, hu.1, hu.2]
    have b2 : (-1 : ℝ) < n := by linarith [hy1.1, hy1.2, hu.1, hu.2]
    have b1' : n < 1 := by exact_mod_cast b1
    have b2' : -1 < n := by exact_mod_cast b2
    have hn0 : n = 0 := by omega
    rw [hn, hn0]
    simp
  rcases hw1.1.eq_or_lt with rfl | h1
  · rcases hsame (right_mem_Icc.2 hy.le) with h' | h'
    · exact h' (he.symm.trans hb.symm)
    · linarith [hy1.2]
  rcases hw1.2.eq_or_lt with rfl | h2
  · rcases hsame (left_mem_Icc.2 hy.le) with h' | h'
    · exact h' (he.symm.trans ha.symm)
    · linarith [hy1.1]
  exact hint w ⟨h1, h2⟩ (a.range_strip_zero ▸ ⟨y, he.symm⟩)

/-- **Lowering the level of a turning path**, and moving the time of its turn half way. -/
theorem periodicHomotopic_turnPath (a g : Band h) {ε r c : ℝ} (hε : 0 ≤ ε) (hεr : ε < r)
    (hc0 : 0 < c) (hc1 : c < 1) {O : Set N} {yaf ybf waf wbf : ℝ → ℝ}
    (hrE : ∀ e ∈ ball (0 : ℝ) r, |e| < Real.log 2 ∧
      (ContinuousAt yaf e ∧ ContinuousAt ybf e ∧ ContinuousAt waf e ∧ ContinuousAt wbf e) ∧
      (a.strip (e, ybf e) = g.strip (e, waf e) ∧ a.strip (e, yaf e) = g.strip (e, wbf e)) ∧
      (yaf e < ybf e ∧ waf e < wbf e) ∧
      (∀ y ∈ Icc (yaf e) (ybf e), a.strip (e, y) ∈ O) ∧
      ∀ w ∈ Icc (waf e) (wbf e), g.strip (e, w) ∈ O) :
    PeriodicHomotopic ({x | h x = 0} ∩ O)
      (fun t => turnPath a g ε c (yaf ε) (ybf ε) (waf ε) (wbf ε) (Int.fract t))
      (fun t => turnPath a g 0 (1 / 2) (yaf 0) (ybf 0) (waf 0) (wbf 0) (Int.fract t)) := by
  set e' : ℝ → ℝ := fun s => ε * (1 - s)
  set c' : ℝ → ℝ := fun s => c * (1 - s) + s / 2
  have hc' : ∀ s ∈ Icc (0 : ℝ) 1, 0 < c' s ∧ c' s < 1 := fun s hs => by
    constructor <;> simp only [c'] <;> nlinarith [hs.1, hs.2]
  have hes : ∀ s ∈ Icc (0 : ℝ) 1, e' s ∈ ball (0 : ℝ) r := fun s hs => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε (by linarith [hs.2]))]
    nlinarith [hs.1]
  have hH := periodicHomotopic_of_continuousOn (S := {x | h x = 0} ∩ O)
    (f := fun s x => turnPath a g (e' s) (c' s) (yaf (e' s)) (ybf (e' s)) (waf (e' s)) (wbf (e'
        s)) x)
    (by
      have ce : ContinuousOn (fun q : ℝ × ℝ => e' q.1) (Icc 0 1 ×ˢ Icc 0 1) := by
        refine Continuous.continuousOn ?_
        fun_prop
      have cf : ∀ f : ℝ → ℝ, (∀ e ∈ ball (0 : ℝ) r, ContinuousAt f e) →
          ContinuousOn (fun q : ℝ × ℝ => f (e' q.1)) (Icc 0 1 ×ˢ Icc 0 1) := fun f hf => by
        have hf' : ContinuousOn f (ball (0 : ℝ) r) := fun e he => (hf e he).continuousWithinAt
        exact hf'.comp ce fun q hq => hes _ hq.1
      have c1 := cf yaf fun e he => (hrE e he).2.1.1
      have c2 := cf ybf fun e he => (hrE e he).2.1.2.1
      have c3 := cf waf fun e he => (hrE e he).2.1.2.2.1
      have c4 := cf wbf fun e he => (hrE e he).2.1.2.2.2
      have cc : Continuous fun q : ℝ × ℝ => c' q.1 := by fun_prop
      refine continuousOn_ite_le (isClosed_Icc.prod isClosed_Icc) continuous_snd cc ?_ ?_
        fun q hq he => ?_
      · refine ContinuousOn.mono ?_ inter_subset_left
        exact (show ContinuousOn a.strip {p : ℝ × ℝ | |p.1| < Real.log 2} from fun p hp =>
          (a.contMDiffAt_strip hp).continuousAt.continuousWithinAt).comp
          (ce.prodMk (c1.add ((continuousOn_snd.div cc.continuousOn
            fun q hq => (hc' _ hq.1).1.ne').mul (c2.sub c1))))
          fun q hq => (hrE _ (hes _ hq.1)).1
      · refine ContinuousOn.mono ?_ inter_subset_left
        exact (show ContinuousOn g.strip {p : ℝ × ℝ | |p.1| < Real.log 2} from fun p hp =>
          (g.contMDiffAt_strip hp).continuousAt.continuousWithinAt).comp
          (ce.prodMk (c3.add (((continuousOn_snd.sub cc.continuousOn).div
            (continuousOn_const.sub cc.continuousOn)
            fun q hq => (sub_pos.2 (hc' _ hq.1).2).ne').mul (c4.sub c3))))
          fun q hq => (hrE _ (hes _ hq.1)).1
      · simp only [he, div_self (hc' _ hq.1).1.ne', one_mul, add_sub_cancel, sub_self, zero_div,
          zero_mul, add_zero]
        exact (hrE _ (hes _ hq.1)).2.2.1.1)
    (fun s hs => by
      simp only [turnPath, if_pos (hc' s hs).1.le, if_neg (hc' s hs).2.not_ge, zero_div, zero_mul,
        add_zero, div_self (sub_pos.2 (hc' s hs).2).ne', one_mul, add_sub_cancel]
      exact (hrE _ (hes s hs)).2.2.1.2)
    (fun s hs x hx => by
      obtain ⟨hl, _, _, ⟨hyord, hword⟩, hA, hG⟩ := hrE _ (hes s hs)
      have hcs := hc' s hs
      simp only [turnPath]
      split_ifs with h1
      · refine ⟨a.map_strip (p := (e' s, _)) hl, hA _ ?_⟩
        have t0 : 0 ≤ x / c' s := div_nonneg hx.1 hcs.1.le
        have t1 : x / c' s ≤ 1 := (div_le_one hcs.1).2 h1
        exact ⟨by nlinarith, by nlinarith⟩
      · refine ⟨g.map_strip (p := (e' s, _)) hl, hG _ ?_⟩
        have t0 : 0 ≤ (x - c' s) / (1 - c' s) :=
          div_nonneg (by linarith) (by linarith)
        have t1 : (x - c' s) / (1 - c' s) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hx.2])
        exact ⟨by nlinarith, by nlinarith⟩)
  convert hH using 1 <;> funext t <;> simp [e', c']

end Band

end WaldhausenSphere
