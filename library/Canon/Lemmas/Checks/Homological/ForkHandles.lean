import Canon.BraidRep.Homological.Bigelow
import Canon.Lemmas.Braid.Homological.Conf.TwistFamily
import Canon.Lemmas.Checks.Homological.ConnectedCover

/-!
# The handles of the standard fork diagram

In a fork diagram of Bigelow the handles are disjoint embedded paths `E'_i` from the boundary points
`d_i` to interior points of the tine edges, and the lift `γ̃` of the path `s ↦ {E'_i(s)}` picks the
lift of the product of the tine edges.  The library takes straight handles.  This file proves that
they are disjoint, as a fork diagram requires, and that the choice is harmless: for all disjoint
handles that run below the real axis, as in the figure of the standard fork diagram, the lift ends
in the same ball `S̃`, and it ends in the point `Braid.PlatDisc.handleEnd` if the handles end in the
middles of the tine edges.

## Main results

* `Checks.ForkHandles.handlePoint_ne`: the straight handles are disjoint.
* `Checks.ForkHandles.end_eq_standardBall`: other handles lead to the same ball.
* `Checks.ForkHandles.end_eq_handleEnd`: other handles to the middles lead to the same point.
-/

open Set Metric UnorderedConfigurationSpace Complex

namespace Checks.ForkHandles

open Braid Braid.PlatDisc

noncomputable section

variable {n : ℕ} {D : PlatDisc n}

/-! ### The straight handles -/

/-- Let `p` and `d` be points of the lower half of the unit circle, `p` to the left of `d`.  The
point of the segment from `d` to an interior point `m` of the real diameter that is at the height
of `p` is to the right of `p`. -/
theorem re_lt_of_segment {p d : ℂ} {m a : ℝ} (hp : ‖p‖ = 1) (hd : ‖d‖ = 1)
    (hpd : p.re < d.re) (hm : |m| < 1) (ha0 : 0 ≤ a) (ha : a ≤ 1) (him : p.im = a * d.im) :
    p.re < a * d.re + (1 - a) * m := by
  have hp2 : p.re ^ 2 + p.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hp, Complex.sq_norm, normSq_apply]
    ring
  have hd2 : d.re ^ 2 + d.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hd, Complex.sq_norm, normSq_apply]
    ring
  obtain ⟨hm1, hm2⟩ := abs_lt.1 hm
  rcases eq_or_lt_of_le ha with rfl | ha1
  · linarith
  have hneg : p.re < 0 := by
    by_contra h
    have h1 : p.re ^ 2 < d.re ^ 2 := by nlinarith
    have h2 : p.im ^ 2 ≤ d.im ^ 2 := by
      rw [him, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha0 ha)
    linarith
  have hx : m * d.re < 1 := by
    have h1 : |d.re| ≤ 1 := (Complex.abs_re_le_norm d).trans hd.le
    calc m * d.re ≤ |m| * |d.re| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |m| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
      _ < 1 := by rwa [mul_one]
  have hq : (a * d.re + (1 - a) * m) ^ 2 + (a * d.im) ^ 2 < 1 := by
    have h1 : 0 ≤ a * (1 - a) * (1 - m * d.re) :=
      mul_nonneg (mul_nonneg ha0 (by linarith)) (by linarith)
    have h2 : 0 < (1 - a) ^ 2 * (1 - m ^ 2) := mul_pos (by nlinarith) (by nlinarith)
    nlinarith
  rw [← him] at hq
  by_contra h
  nlinarith [not_lt.1 h]

/-- The middles are ordered from left to right. -/
theorem mid_lt_mid {i j : Fin n} (hij : i < j) : D.mid i < D.mid j := by
  have h := D.strictMono_re_handlePoint 1 hij
  simpa [handlePoint] using h

/-- A mean of two positive numbers is not zero. -/
theorem mean_ne_zero {a x y : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    a * x + (1 - a) * y ≠ 0 := by
  rcases eq_or_lt_of_le ha0 with rfl | h
  · simpa using hy.ne'
  · exact (add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg (by linarith) hy.le)).ne'

/-- Handles further to the left do not meet those further to the right. -/
theorem handlePoint_ne_of_lt {i j : Fin n} (hij : i < j) (s t : unitInterval) :
    D.handlePoint s i ≠ D.handlePoint t j := by
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  simp only [handlePoint, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
    add_zero] at hre him
  have hs := s.2
  have ht := t.2
  have hm := mid_lt_mid (D := D) hij
  have hd : (D.bdry i).re < (D.bdry j).re := D.strictMono_bdry_re hij
  have hi := D.bdry_im_neg i
  have hj := D.bdry_im_neg j
  generalize hsa : 1 - (s : ℝ) = a at hre him
  generalize htb : 1 - (t : ℝ) = b at hre him
  have ha : 0 ≤ a := by linarith [hs.2]
  have hb : 0 ≤ b := by linarith [ht.2]
  have hs' : (s : ℝ) = 1 - a := by linarith
  have ht' : (t : ℝ) = 1 - b := by linarith
  rw [hs', ht'] at hre
  have hi' : (D.bdry i).im ≠ 0 := hi.ne
  have hj' : (D.bdry j).im ≠ 0 := hj.ne
  rcases le_total (D.bdry j).im (D.bdry i).im with hle | hle
  · have h1 : (D.bdry i).im / (D.bdry j).im ≤ 1 := (div_le_one_of_neg hj).2 hle
    have h2 := re_lt_of_segment (D.norm_bdry i) (D.norm_bdry j) hd (D.abs_mid_lt j)
      (div_nonneg_of_nonpos hi.le hj.le) h1 (div_mul_cancel₀ _ hj').symm
    have hba : b = a * ((D.bdry i).im / (D.bdry j).im) := by
      field_simp
      exact him.symm
    refine mean_ne_zero ha (by linarith [hs.1]) (sub_pos.2 h2) (sub_pos.2 hm) ?_
    rw [hba] at hre
    linear_combination -hre
  · have h1 : (D.bdry j).im / (D.bdry i).im ≤ 1 := (div_le_one_of_neg hi).2 hle
    have hconj : ∀ z : ℂ, ‖-(starRingEnd ℂ) z‖ = ‖z‖ := fun z => by rw [norm_neg, RCLike.norm_conj]
    have h2 := re_lt_of_segment (p := -(starRingEnd ℂ) (D.bdry j))
      (d := -(starRingEnd ℂ) (D.bdry i)) (m := -D.mid i) (a := (D.bdry j).im / (D.bdry i).im)
      ((hconj _).trans (D.norm_bdry j)) ((hconj _).trans (D.norm_bdry i))
      (by simpa using hd) (by rw [abs_neg]; exact D.abs_mid_lt i)
      (div_nonneg_of_nonpos hj.le hi.le) h1 (by simp [div_mul_cancel₀ _ hi'])
    have hab : a = b * ((D.bdry j).im / (D.bdry i).im) := by
      field_simp
      exact him
    simp only [neg_re, conj_re] at h2
    refine mean_ne_zero hb (by linarith [ht.1]) (sub_pos.2 h2) (sub_pos.2 hm) ?_
    rw [hab] at hre
    linear_combination -hre

/-- **The straight handles are disjoint.** -/
theorem handlePoint_ne {i j : Fin n} (hij : i ≠ j) (s t : unitInterval) :
    D.handlePoint s i ≠ D.handlePoint t j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact handlePoint_ne_of_lt h s t
  · exact (handlePoint_ne_of_lt h t s).symm

/-! ### Other handles -/

section Handles

variable {w : C(unitInterval, Config.Tuples D.marked n)}

/-- Along handles below the real axis the first logarithm changes by the difference of the values of
the branch that is cut upwards. -/
theorem logChange_zero (him : ∀ s i, (Config.point (w s) i).im ≤ 0) :
    logChange (fun s => Config.funs 0 (mk (w s))) =
      (∑ i, D.prodLower (Config.point (w 1) i)) - ∑ i, D.prodLower (Config.point (w 0) i) := by
  have hc : ∀ i, Continuous fun s => Config.point (w s) i := fun i =>
    (Config.continuous_point i).comp w.continuous
  refine logChange_eq (ℓ := fun s => ∑ i, D.prodLower (Config.point (w s) i))
    (continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun s =>
      (D.continuousAt_prodLower ((w s).1 i).2 (Or.inl (him s i))).comp
        (f := fun s => Config.point (w s) i) (hc i).continuousAt) fun s => ?_
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => D.exp_prodLower ((w s).1 i).2

/-- The same for the difference of two points on disjoint handles that start on the boundary circle
and end on the real axis. -/
theorem logChange_sub (h0 : ∀ i, Config.point (w 0) i = D.bdry i)
    (him : ∀ s i, (Config.point (w s) i).im ≤ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, Config.point (w s) i ≠ Config.point (w t) j)
    (h1 : ∀ i, (Config.point (w 1) i).im = 0) {i j : Fin n} (hij : i ≠ j) :
    logChange (fun s => Config.point (w s) i - Config.point (w s) j) =
      LKCover.lowerLog (Config.point (w 1) i - Config.point (w 1) j) -
        LKCover.lowerLog (Config.point (w 0) i - Config.point (w 0) j) := by
  have hc : ∀ i, Continuous fun s => Config.point (w s) i := fun i =>
    (Config.continuous_point i).comp w.continuous
  have hG := logChange_diag
    (G := fun p : unitInterval × unitInterval => Config.point (w p.1) i - Config.point (w p.2) j)
    (((hc i).comp continuous_fst).sub ((hc j).comp continuous_snd))
    fun p => sub_ne_zero.2 (hdisj i j hij p.1 p.2)
  have e1 := LKCover.logChange_eq_lowerLog
    (γ := fun u => Config.point (w 0) i - Config.point (w u) j) (continuous_const.sub (hc j)) ?_
  have e2 := LKCover.logChange_eq_lowerLog
    (γ := fun s => Config.point (w s) i - Config.point (w 1) j) ((hc i).sub continuous_const) ?_
  · refine (hG.trans (congrArg₂ (· + ·) e1 e2)).trans ?_
    ring
  · rintro s ⟨hre, hi⟩
    refine hdisj i j hij s 1 (Complex.ext (by simpa [sub_eq_zero] using hre) ?_)
    rw [sub_im, h1 j, sub_zero] at hi
    rw [h1 j]
    exact le_antisymm (him s i) hi
  · rintro u ⟨hre, hi⟩
    rw [h0 i, sub_re, sub_eq_zero] at hre
    rw [h0 i, sub_im, sub_nonneg] at hi
    have hn : ‖Config.point (w u) j‖ ^ 2 ≤ ‖D.bdry i‖ ^ 2 := by
      rw [D.norm_bdry i]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ((w u).1 j).1.2) 2
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, ← hre] at hn
    have hneg := D.bdry_im_neg i
    refine hdisj i j hij 0 u ((h0 i).trans (Complex.ext hre ?_))
    nlinarith

/-- The logarithms at the end of a lift of disjoint handles. -/
theorem log_end (h0 : ∀ i, Config.point (w 0) i = D.bdry i)
    (him : ∀ s i, (Config.point (w s) i).im ≤ 0)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, Config.point (w s) i ≠ Config.point (w t) j)
    (h1 : ∀ i, (Config.point (w 1) i).im = 0) {Γ : C(unitInterval, D.Cover)}
    (hΓ : ∀ s, LogCover.proj (Γ s) = mk (w s)) :
    LogCover.log (Γ 1) 0 = LogCover.log (Γ 0) 0 +
        ((∑ i, D.prodLower (Config.point (w 1) i)) - ∑ i, D.prodLower (D.bdry i)) ∧
      LogCover.log (Γ 1) 1 = LogCover.log (Γ 0) 1 +
        ((∑ i, ∑ j ∈ Finset.Ioi i,
            2 * LKCover.lowerLog (Config.point (w 1) i - Config.point (w 1) j)) -
          ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog (D.bdry i - D.bdry j)) := by
  have h : ∀ a, logChange (fun s => Config.funs a (mk (w s))) =
      LogCover.log (Γ 1) a - LogCover.log (Γ 0) a := fun a =>
    logChange_eq (ℓ := fun s => LogCover.log (Γ s) a)
      ((LogCover.continuous_log a).comp Γ.continuous) fun s => by rw [LogCover.exp_log, hΓ]
  constructor
  · have h' := (h 0).symm.trans (logChange_zero him)
    simp only [h0] at h'
    linear_combination h'
  · have h' := (h 1).symm.trans (ConnectedCover.logChange_funs_one w)
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      rw [logChange_sub h0 him hdisj h1 (Finset.mem_Ioi.1 hj).ne, mul_sub]] at h'
    simp only [Finset.sum_sub_distrib, h0] at h'
    linear_combination h'

end Handles

/-- The straight handles, as a path of tuples. -/
def straight (D : PlatDisc n) : C(unitInterval, Config.Tuples D.marked n) :=
  ⟨D.handleTuple, continuous_tuple fun i => Continuous.subtype_mk (Continuous.subtype_mk
    (by unfold handlePoint; fun_prop) _) _⟩

/-- The straight handles run from the boundary points to the middles of the tine edges, below the
real axis. -/
theorem straight_spec (i : Fin n) :
    Config.point (straight D 0) i = D.bdry i ∧ Config.point (straight D 1) i = (D.mid i : ℂ) ∧
      ∀ s, (Config.point (straight D s) i).im ≤ 0 := by
  refine ⟨?_, ?_, fun s => ?_⟩
  · show D.handlePoint 0 i = _
    simp [handlePoint]
  · show D.handlePoint 1 i = _
    simp [handlePoint]
  · show (D.handlePoint s i).im ≤ 0
    simp only [handlePoint, add_im, im_ofReal_mul, ofReal_im, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s.2.2) (D.bdry_im_neg i).le

/-- The lift of the straight handles from `c̃` ends in `γ̃(1)`. -/
theorem exists_lift_straight (c : D.BaseLift) :
    ∃ Γ : C(unitInterval, D.Cover), Γ 0 = c.1 ∧ (∀ s, LogCover.proj (Γ s) = mk (straight D s)) ∧
      Γ 1 = D.handleEnd c :=
  have hcov := LogCover.isCoveringMap_proj (Config.continuous_funs (P := D.marked) (n := n))
    Config.funs_ne_zero
  have hlift := D.handlePath_zero.trans c.2.symm
  ⟨hcov.liftPath D.handlePath c.1 hlift, hcov.liftPath_zero D.handlePath c.1 hlift,
    fun s => congrFun (hcov.liftPath_lifts D.handlePath c.1 hlift) s, rfl⟩

/-- The entry in the `i`-th strip of a tuple with its `i`-th point there is that point. -/
theorem stripEntry_mk {w : Config.Tuples D.marked n} (hw : ∀ i, w.1 i ∈ D.strip i) (i : Fin n) :
    D.stripEntry i ⟨mk w, mem_image_of_mem _ hw⟩ = Config.point w i :=
  congrArg (fun u : UnmarkedPoint D.marked => (u.1 : ℂ))
    (slotEntry_mk D.disjoint_strip D.isOpen_strip i w hw)

/-- The entries of the configuration of the middles. -/
theorem stripEntry_middles (i : Fin n) :
    D.stripEntry i D.middles = Config.point (straight D 1) i :=
  stripEntry_mk D.handleTuple_one_mem i

section

variable (c : D.BaseLift) {w : C(unitInterval, Config.Tuples D.marked n)}
  (h0 : ∀ i, Config.point (w 0) i = D.bdry i) (him : ∀ s i, (Config.point (w s) i).im ≤ 0)
  (hdisj : ∀ i j, i ≠ j → ∀ s t, Config.point (w s) i ≠ Config.point (w t) j)
  {Γ : C(unitInterval, D.Cover)} (hΓ0 : Γ 0 = c.1) (hΓ : ∀ s, LogCover.proj (Γ s) = mk (w s))

include h0 him hdisj hΓ0 hΓ

/-- **Other handles lead to the same ball.**  Let `w` be a family of `n` disjoint paths in the
punctured disc below the real axis, from the boundary points `d_i` to points `t_i` of the tine
edges.  The lift of the path of configurations from `c̃` ends in the point of the ball `S̃` over the
`t_i`. -/
theorem end_eq_standardBall (t : D.tineBox) (h1 : ∀ i, Config.point (w 1) i = (t.1 i : ℂ)) :
    Γ 1 = D.standardBall c t := by
  have hw1 : w 1 = D.edgeTuple t :=
    Subtype.ext (funext fun i => Subtype.ext (Subtype.ext (h1 i)))
  obtain ⟨hA, hB⟩ := log_end h0 him hdisj (fun i => by rw [h1, ofReal_im]) hΓ
  obtain ⟨Δ, hΔ0, hΔ, hΔ1⟩ := exists_lift_straight c
  obtain ⟨hA', hB'⟩ := log_end (fun i => (straight_spec i).1) (fun s i => (straight_spec i).2.2 s)
    (fun i j hij s t => handlePoint_ne hij s t)
    (fun i => by rw [(straight_spec i).2.1, ofReal_im]) hΔ
  rw [hΔ0, hΔ1] at hA' hB'
  rw [hΓ0, hw1] at hA hB
  have hmem : ∀ i, (D.edgeTuple t).1 i ∈ D.strip i := fun i => by
    show ((t.1 i : ℝ) : ℂ).re ∈ Ioo _ _
    simpa using t.2 i
  refine LogCover.ext ((hΓ 1).trans (congrArg UnorderedConfigurationSpace.mk hw1))
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show _ = (∑ i, D.prodLower (D.stripEntry i ⟨mk (D.edgeTuple t), mem_image_of_mem _ hmem⟩)) +
      (LogCover.log (D.handleEnd c) 0 - ∑ i, D.prodLower (D.stripEntry i D.middles))
    simp only [stripEntry_mk hmem, stripEntry_middles]
    linear_combination hA - hA'
  · show _ = (∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog
        (D.stripEntry i ⟨mk (D.edgeTuple t), mem_image_of_mem _ hmem⟩ -
          D.stripEntry j ⟨mk (D.edgeTuple t), mem_image_of_mem _ hmem⟩)) +
      (LogCover.log (D.handleEnd c) 1 - ∑ i, ∑ j ∈ Finset.Ioi i, 2 * LKCover.lowerLog
        (D.stripEntry i D.middles - D.stripEntry j D.middles))
    simp only [stripEntry_mk hmem, stripEntry_middles]
    linear_combination hB - hB'

/-- **Other handles lead to the same point.**  If such handles end in the middles of the tine edges,
the lift ends in `γ̃(1)`. -/
theorem end_eq_handleEnd (h1 : ∀ i, Config.point (w 1) i = (D.mid i : ℂ)) :
    Γ 1 = D.handleEnd c := by
  have hm : D.mid ∈ D.tineBox := fun i => by
    have h := D.handleTuple_one_mem i
    have e : Config.point (straight D 1) i = (D.mid i : ℂ) := (straight_spec i).2.1
    change (Config.point (straight D 1) i).re ∈ Ioo _ _ at h
    rwa [e, ofReal_re] at h
  obtain ⟨Δ, hΔ0, hΔ, hΔ1⟩ := exists_lift_straight c
  rw [← hΔ1, end_eq_standardBall c h0 him hdisj hΓ0 hΓ ⟨D.mid, hm⟩ h1,
    end_eq_standardBall c (fun i => (straight_spec i).1) (fun s i => (straight_spec i).2.2 s)
      (fun i j hij s t => handlePoint_ne hij s t) hΔ0 hΔ ⟨D.mid, hm⟩
      fun i => (straight_spec i).2.1]

end

end

end Checks.ForkHandles
