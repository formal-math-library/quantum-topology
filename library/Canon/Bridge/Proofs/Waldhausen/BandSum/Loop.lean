/-
The band beside two arcs meeting at their ends.
-/
import Canon.Bridge.Proofs.Waldhausen.BandSum.Levels

/-!
# The band beside two arcs

Two arcs of crossing cores with common ends, each leaving both ends to the positive side of the
other, give a band beside their union.

## Main definitions

* `WaldhausenSphere.Band.arcLoop`: the loop along the two arcs.

## Main results

* `WaldhausenSphere.Band.exists_loop`: for all small positive levels there is the band.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

namespace Band

/-- The closed path along the core of `a` from `ya` to `yb`, then along that of `g` from `wa` to
`wb`. -/
def arcLoop (a g : Band h) (ya yb wa wb t : ℝ) : N :=
  if Int.fract t ≤ 1 / 2 then a.strip (0, ya + 2 * Int.fract t * (yb - ya))
  else g.strip (0, wa + (2 * Int.fract t - 1) * (wb - wa))

/-- The loop along the arcs is the turning path at level zero with the turn half way. -/
theorem arcLoop_eq_turnPath (a g : Band h) (ya yb wa wb t : ℝ) :
    arcLoop a g ya yb wa wb t = turnPath a g 0 (1 / 2) ya yb wa wb (Int.fract t) := by
  simp only [arcLoop, turnPath]
  congr 3 <;> ring

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- **The band beside two arcs.**  An arc of the core of `a` and one of that of `g` with the same
ends, each leaving them to the positive side of the other core, give for every small positive
level a band through the parallel of the first arc and otherwise close to the second arc and to
the ends of the first, on the positive side of `g`. -/
theorem exists_loop (o : Manifold.Orientation (𝓡 3) N)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {a g : Band h} (Ta : a.Tube) (Tg : g.Tube) (hag : a.IsTransverse g)
    {ya yb wa wb δ : ℝ} (hy : ya < yb) (hy' : yb < ya + 1) (hw : wa < wb) (hw' : wb < wa + 1)
    (hδ : 0 < δ) (hδ' : ya + δ ≤ yb - δ)
    (hb : a.strip (0, yb) = g.strip (0, wa)) (ha : a.strip (0, ya) = g.strip (0, wb))
    (hXa : 0 < deriv (fun u => Ta.radial (g.strip (0, u))) wa)
    (hXb : deriv (fun u => Ta.radial (g.strip (0, u))) wb < 0)
    (hint : ∀ w ∈ Ioo wa wb, g.strip (0, w) ∉ a.core)
    (hUa : ∀ y ∈ Icc ya (ya + δ), a.strip (0, y) ∈ Tg.dom ∧
      0 < deriv (fun u => Tg.radial (a.strip (0, u))) y)
    (hUb : ∀ y ∈ Icc (yb - δ) yb, a.strip (0, y) ∈ Tg.dom ∧
      deriv (fun u => Tg.radial (a.strip (0, u))) y < 0)
    {W O : Set N} (hW : IsOpen W) (hO : IsOpen O) (hWO : W ⊆ O)
    (hγW : ∀ w ∈ Icc wa wb, g.strip (0, w) ∈ W)
    (haW : ∀ y ∈ Icc ya (ya + δ) ∪ Icc (yb - δ) yb, a.strip (0, y) ∈ W)
    (hαO : ∀ y ∈ Icc ya yb, a.strip (0, y) ∈ O) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ l : Band h,
      (fun y => a.strip (ε, y)) '' Icc (ya + δ) (yb - δ) ⊆ l.core ∧
      l.core ⊆ (fun y => a.strip (ε, y)) '' Icc (ya + δ) (yb - δ) ∪ W ∩ g.posSide ∧
      Disjoint l.core a.core ∧
      Disjoint l.core ((fun w => g.strip (0, w)) '' Icc wa wb) ∧
      (∀ y ∈ Icc (ya + δ) (yb - δ), ∀ t, l.strip (0, t) = a.strip (ε, y) → ∃ κ : ℝ, κ ≠ 0 ∧
        curveVelocity (fun u => l.strip (0, u)) t =
          κ • curveVelocity (fun u => a.strip (ε, u)) y) ∧
      PeriodicHomotopic ({x | h x = 0} ∩ O) (fun t => l.strip (0, t))
        (arcLoop a g ya yb wa wb) := by
  have hl0 : |(0 : ℝ)| < Real.log 2 := by simpa using Real.log_pos one_lt_two
  have hstrip : Continuous fun y => a.strip (0, y) := continuous_iff_continuousAt.2 fun y =>
    (a.contMDiffAt_strip_line hl0 (g := fun u => u) contDiffAt_id).continuousAt (x := y)
  -- the two corners lie apart
  have hne : a.strip (0, yb) ≠ a.strip (0, ya) := fun he => by
    obtain ⟨-, n, hn⟩ := (a.strip_eq_strip_iff (p := (0, yb)) (q := (0, ya)) hl0 hl0).1 he
    dsimp only at hn
    have b1 : (n : ℝ) < 1 := by linarith
    have b2 : (0 : ℝ) < n := by linarith
    have b1' : n < 1 := by exact_mod_cast b1
    have b2' : 0 < n := by exact_mod_cast b2
    omega
  obtain ⟨Ub, Ua, hUb', hUa', hbU, haU, hUab⟩ := t2_separation hne
  obtain ⟨ybf, waf, hyb0, hwa0, hmb, hcb⟩ := Ta.exists_junction Tg hag hb (hW.inter hUb')
    ⟨haW yb (Or.inr (right_mem_Icc.2 (by linarith))), hbU⟩
  obtain ⟨yaf, wbf, hya0, hwb0, hma, hca⟩ := Ta.exists_junction Tg hag ha (hW.inter hUa')
    ⟨haW ya (Or.inl (left_mem_Icc.2 (by linarith))), haU⟩
  have cyb : ContinuousAt ybf 0 := hmb.self_of_nhds.1
  have cwa : ContinuousAt waf 0 := hmb.self_of_nhds.2.1
  have cya : ContinuousAt yaf 0 := hma.self_of_nhds.1
  have cwb : ContinuousAt wbf 0 := hma.self_of_nhds.2.1
  have hUya := (hUa ya (left_mem_Icc.2 (by linarith))).2
  have hUyb := (hUb yb (right_mem_Icc.2 (by linarith))).2
  -- the time of the turn
  set XA := deriv (fun u => Ta.radial (g.strip (0, u))) wa
  set XB := deriv (fun u => Ta.radial (g.strip (0, u))) wb
  set UA := deriv (fun u => Tg.radial (a.strip (0, u))) ya
  set UB := deriv (fun u => Tg.radial (a.strip (0, u))) yb
  obtain ⟨c, ⟨hc1, hc2⟩, hc0, hc1'⟩ : ∃ c : ℝ,
      (0 < XA * (wb - wa) * c + UB * (yb - ya) * (1 - c) ∧
        0 < -XB * (wb - wa) * c + -UA * (yb - ya) * (1 - c)) ∧ 0 < c ∧ c < 1 := by
    have h1 : ∀ {X U : ℝ}, 0 < X * (wb - wa) → ∀ᶠ c in 𝓝[<] (1 : ℝ),
        0 < X * (wb - wa) * c + U * (yb - ya) * (1 - c) := fun {X U} hX =>
      ((Continuous.tendsto' (by fun_prop) 1 (X * (wb - wa)) (by simp)).eventually_const_lt
        hX).filter_mono nhdsWithin_le_nhds
    exact (((h1 (mul_pos hXa (by linarith))).and (h1 (mul_pos (neg_pos.2 hXb) (by linarith)))).and
      (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
  have hc1p : 0 < 1 - c := by linarith
  set sA : ℝ → ℝ := fun e => (ybf e - yaf e) / c with hsA
  set sB : ℝ → ℝ := fun e => (wbf e - waf e) / (1 - c) with hsB
  have csA : ContinuousAt sA 0 := (cyb.sub cya).div_const c
  have csB : ContinuousAt sB 0 := (cwb.sub cwa).div_const (1 - c)
  have hsA0 : sA 0 = (yb - ya) / c := by simp [sA, hyb0, hya0]
  have hsB0 : sB 0 = (wb - wa) / (1 - c) := by simp [sB, hwb0, hwa0]
  have hsA0' : 0 < sA 0 := hsA0 ▸ div_pos (by linarith) hc0
  have hsB0' : 0 < sB 0 := hsB0 ▸ div_pos (by linarith) hc1p
  have hcomb : ∀ X U : ℝ, 0 < X * (wb - wa) * c + U * (yb - ya) * (1 - c) →
      0 < X * sB 0 + U * sA 0 := fun X U hpos => by
    rw [hsA0, hsB0, show X * ((wb - wa) / (1 - c)) + U * ((yb - ya) / c) =
      (X * (wb - wa) * c + U * (yb - ya) * (1 - c)) / ((1 - c) * c) by field_simp]
    positivity
  have hturnb := hcb sA sB csA csB (mul_neg_of_neg_of_pos hUyb hsA0') (mul_pos hXa hsB0')
    (hcomb _ _ hc1)
  have hturna := hca (fun e => -sA e) (fun e => -sB e) csA.neg csB.neg
    (mul_neg_of_pos_of_neg hUya (neg_neg_of_pos hsA0'))
    (mul_pos_of_neg_of_neg hXb (neg_neg_of_pos hsB0'))
    (by linarith [hcomb _ _ hc2])
  -- the windows at the ends of the second arc
  have hdwa : g.strip (0, wa) ∈ Ta.dom := hb ▸ (Ta.strip_mem (p := (0, yb))
    (by simpa using Ta.width_pos)).1
  have hdwb : g.strip (0, wb) ∈ Ta.dom := ha ▸ (Ta.strip_mem (p := (0, ya))
    (by simpa using Ta.width_pos)).1
  have hGA' := Ta.eventually_arc_off hw hdwa hdwb hXa hXb hint cwa cwb hwa0 hwb0
    (hmb.and hma |>.mono fun e he => ⟨he.1.2.2.2.2, he.2.2.2.2.2⟩)
  have EM := eventually_middle_off a g hy hy' hδ hb ha hint
  -- what holds at all small levels
  have E : ∀ᶠ e in 𝓝 (0 : ℝ), |e| < Real.log 2 ∧
      (ContinuousAt ybf e ∧ ContinuousAt waf e ∧ a.strip (e, ybf e) = g.strip (e, waf e) ∧
        Tg.radial (a.strip (e, ybf e)) = e ∧ Ta.radial (g.strip (e, waf e)) = e) ∧
      (ContinuousAt yaf e ∧ ContinuousAt wbf e ∧ a.strip (e, yaf e) = g.strip (e, wbf e) ∧
        Tg.radial (a.strip (e, yaf e)) = e ∧ Ta.radial (g.strip (e, wbf e)) = e) ∧
      (yaf e < ybf e ∧ waf e < wbf e) ∧
      (∀ y ∈ Icc (yaf e) (ybf e), a.strip (e, y) ∈ O) ∧
      ∀ w ∈ Icc (waf e) (wbf e), g.strip (e, w) ∈ W := by
    refine ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
      (Real.log_pos one_lt_two)).and (hmb.and (hma.and (.and
        ((cya.eventually_lt cyb (by rwa [hya0, hyb0])).and
          (cwa.eventually_lt cwb (by rwa [hwa0, hwb0]))) (.and ?_ ?_))))
    · refine eventually_forall_Icc cya cyb (by rw [hya0, hyb0]; exact hy.le) fun y hy1 => ?_
      rw [hya0, hyb0] at hy1
      exact (a.eventually_strip_mem hO (hαO y hy1)).mono fun p hp => hp.2
    · refine eventually_forall_Icc cwa cwb (by rw [hwa0, hwb0]; exact hw.le) fun w hw1 => ?_
      rw [hwa0, hwb0] at hw1
      exact (g.eventually_strip_mem hW (hγW w hw1)).mono fun p hp => hp.2
  have hend : ∀ {σ : ℝ} {y : ℝ}, y ∈ Icc ya (ya + δ) ∪ Icc (yb - δ) yb → a.strip (0, y) ∈ Tg.dom →
      0 < σ * deriv (fun u => Tg.radial (a.strip (0, u))) y →
      ∀ᶠ p in 𝓝 ((0 : ℝ), y), (|p.1| < Real.log 2 ∧ a.strip p ∈ Tg.dom ∧
        0 < σ * deriv (fun u => Tg.radial (a.strip (p.1, u))) p.2) ∧ a.strip p ∈ W :=
    fun {σ y} hy1 hd hs => (Tg.eventually_slope_pos σ hd hs).and
      ((a.eventually_strip_mem hW (haW y hy1)).mono fun p hp => hp.2)
  have Eends : ∀ᶠ e in 𝓝 (0 : ℝ),
      (∀ y ∈ Icc (yaf e) (ya + δ), (|e| < Real.log 2 ∧ a.strip (e, y) ∈ Tg.dom ∧
        0 < 1 * deriv (fun u => Tg.radial (a.strip (e, u))) y) ∧ a.strip (e, y) ∈ W) ∧
      ∀ y ∈ Icc (yb - δ) (ybf e), (|e| < Real.log 2 ∧ a.strip (e, y) ∈ Tg.dom ∧
        0 < -1 * deriv (fun u => Tg.radial (a.strip (e, u))) y) ∧ a.strip (e, y) ∈ W := by
    refine .and ?_ ?_
    · refine eventually_forall_Icc cya continuousAt_const (by rw [hya0]; linarith) fun y hy1 => ?_
      rw [hya0] at hy1
      exact hend (Or.inl hy1) (hUa y hy1).1 (by simpa using (hUa y hy1).2)
    · refine eventually_forall_Icc continuousAt_const cyb (by rw [hyb0]; linarith) fun y hy1 => ?_
      rw [hyb0] at hy1
      exact hend (Or.inr hy1) (hUb y hy1).1 (by simpa using neg_pos.2 (hUb y hy1).2)
  have Eord : ∀ᶠ e in 𝓝 (0 : ℝ), yaf e < ya + δ ∧ yb - δ < ybf e ∧
      ybf e - yaf e < 1 ∧ wbf e - waf e < 1 ∧ |e| < Ta.width ∧ |e| < Tg.width :=
    (cya.tendsto.eventually_lt_const (by rw [hya0]; linarith)).and <|
      (cyb.tendsto.eventually_const_lt (by rw [hyb0]; linarith)).and <|
      ((cyb.sub cya).tendsto.eventually_lt_const
        (by simp only [Pi.sub_apply, hyb0, hya0]; linarith)).and <|
      ((cwb.sub cwa).tendsto.eventually_lt_const
        (by simp only [Pi.sub_apply, hwb0, hwa0]; linarith)).and <|
      ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const Ta.width_pos).and
        ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const Tg.width_pos)
  obtain ⟨r, hr, hrE⟩ := Metric.eventually_nhds_iff_ball.1 E
  filter_upwards [self_mem_nhdsWithin, hturnb, hturna,
    (E.and (Eends.and (EM.and Eord))).filter_mono nhdsWithin_le_nhds, hGA',
    ((tendsto_id (α := ℝ)).eventually_lt_const hr).filter_mono nhdsWithin_le_nhds]
    with ε (hε : 0 < ε) hb1 ha1
    ⟨⟨hεl, ⟨_, _, _, hUb1, _⟩, ⟨_, _, _, hUa1, _⟩, ⟨hyl, hwl'⟩, hAO, hGW⟩, ⟨hea, heb⟩, 
      hMΓ, o1, o2, o5, o6, o7, o8⟩ hGA hεr
  obtain ⟨η, ⟨⟨⟨Cb, Kb, b1, b2, b3, b4, b5, b6, b7⟩, ⟨Ca, Ka, a1, a2, a3, a4, a5, a6, a7⟩⟩,
      hη'⟩, hη⟩ := (((hb1.and ha1).and ((tendsto_id (α := ℝ)).eventually_lt_const
        (show 0 < (1 - c) / 2 by linarith) |>.filter_mono nhdsWithin_le_nhds)).and
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- the monotone windows
  have mA := Tg.strictMonoOn_radial 1 fun y hy1 => (hea y hy1).1
  have mB := Tg.strictMonoOn_radial (-1) fun y hy1 => (heb y hy1).1
  have hends : ∀ y ∈ Icc (yaf ε) (ybf ε), y ∉ Icc (ya + δ) (yb - δ) →
      a.strip (ε, y) ∈ W ∩ g.posSide := fun y hy1 hnot => by
    rcases le_or_gt y (ya + δ) with h1 | h1
    · obtain ⟨⟨-, hd, -⟩, hw'⟩ := hea y ⟨hy1.1, h1⟩
      refine ⟨hw', (Tg.mem_posSide_iff hd (a.map_strip (p := (ε, y)) hεl)).2 ?_⟩
      have := mA.monotoneOn (left_mem_Icc.2 o1.le) ⟨hy1.1, h1⟩ hy1.1
      simp only [one_mul, hUa1] at this
      linarith
    · have h2 : yb - δ < y := lt_of_not_ge fun h2 => hnot ⟨h1.le, h2⟩
      obtain ⟨⟨-, hd, -⟩, hw'⟩ := heb y ⟨h2.le, hy1.2⟩
      refine ⟨hw', (Tg.mem_posSide_iff hd (a.map_strip (p := (ε, y)) hεl)).2 ?_⟩
      have := mB.monotoneOn ⟨h2.le, hy1.2⟩ (right_mem_Icc.2 o2.le) hy1.2
      simp only [neg_mul, one_mul, hUb1] at this
      linarith
  simp only [sA, sB] at b5 b6 b7 a5 a6 a7
  obtain ⟨l, l1, l2, l3, l4, l5, l6⟩ := exists_band_of_turns o hh hreg Ta Tg (ε := ε) (c := c)
    (ya := yaf ε) (yb := ybf ε) (wa := waf ε) (wb := wbf ε) (W := W) (O := O)
    (M := Icc (ya + δ) (yb - δ)) (Γ := (fun w => g.strip (0, w)) '' Icc wa wb)
    o7 o8 hε hc0 hη (by simp only [id] at hη'; linarith) hyl (by linarith) hwl' (by linarith)
    (hWab := (hUab.symm.mono inter_subset_right inter_subset_right)) inter_subset_left
    inter_subset_left hWO hAO hGW hGA (fun y hy1 => ⟨by linarith [hy1.1], by linarith [hy1.2]⟩)
    hends (image_subset_iff.2 fun w _ => g.range_strip_zero ▸ mem_range_self w) hMΓ
    b1 b2 b3 b4 b5 b6 b7 a1 a2 a3 a4 a5 a6 a7
  refine ⟨l, l1, l2, l3, l4, l5, l6.trans ?_⟩
  rw [show arcLoop a g ya yb wa wb = fun t =>
    turnPath a g 0 (1 / 2) (yaf 0) (ybf 0) (waf 0) (wbf 0) (Int.fract t) from
    funext fun t => by rw [arcLoop_eq_turnPath, hya0, hyb0, hwa0, hwb0]]
  exact periodicHomotopic_turnPath a g hε.le (show ε < r from hεr) hc0 hc1' fun e he => by
    obtain ⟨h1, ⟨h2, h3, h4, -, -⟩, ⟨h5, h6, h7, -, -⟩, h8, h9, h10⟩ := hrE e he
    exact ⟨h1, ⟨h5, h2, h3, h6⟩, ⟨h4, h7⟩, h8, h9, fun w hw1 => hWO (h10 w hw1)⟩

end Band

end WaldhausenSphere
