import Canon.BraidRep.Homological.Bigelow
import Canon.Lemmas.Braid.Homological.Conf.PlatTransfer

/-!
# The end of the handles among the standard punctures

Below the real axis and in their horizontal order the moving points meet no cut of the branches
`lowerLog`, so along the lifted handles the logarithms less the sums of these branches are
constant.  Hence the homeomorphism of the covers to the standard punctures carries the end of the
handles to the point above the middles of the standard pairs with the logarithms `lowerLog`.

## Main results

* `Braid.PlatDisc.log_handleEnd`: the logarithms at the end of the handles.
* `Braid.PlatDisc.log_toStandardCover_handleEnd`: those of its image.
* `Braid.PlatDisc.toStandard_middle`: the middles go to the middles of the standard pairs.
-/

open Set Metric Function UnorderedConfigurationSpace

open scoped Real

namespace Knots

variable {m : ℕ} {P Q : Fin (m + 1) → ℝ}

/-- Between neighbouring knots the interpolation is linear: at their middle it is the middle of
the two values. -/
theorem interpolate_middle (hP : StrictMono P) (k : Fin m) :
    interpolate P Q ((P k.castSucc + P k.succ) / 2) = (Q k.castSucc + Q k.succ) / 2 := by
  rw [← interpolate_apply (Q := Q) hP k.castSucc, ← interpolate_apply (Q := Q) hP k.succ]
  simp only [interpolate]
  have hc : ∀ l : Fin m,
      max 0 (min 1 (((P k.castSucc + P k.succ) / 2 - P l.castSucc) /
        (P l.succ - P l.castSucc))) * 2 =
      max 0 (min 1 ((P k.castSucc - P l.castSucc) / (P l.succ - P l.castSucc))) +
        max 0 (min 1 ((P k.succ - P l.castSucc) / (P l.succ - P l.castSucc))) := by
    intro l
    have hd : 0 < P l.succ - P l.castSucc := sub_pos.2 (hP Fin.castSucc_lt_succ)
    have hk : P k.castSucc < P k.succ := hP Fin.castSucc_lt_succ
    rcases lt_trichotomy l k with h | rfl | h
    · have h1 : P l.succ ≤ P k.castSucc := hP.monotone
        (Fin.le_iff_val_le_val.2 (show (l : ℕ) + 1 ≤ (k : ℕ) from h))
      rw [min_eq_left ((one_le_div hd).2 (by linarith)),
        min_eq_left ((one_le_div hd).2 (by linarith)),
        min_eq_left ((one_le_div hd).2 (by linarith))]
      norm_num
    · rw [sub_self, zero_div, div_self hd.ne',
        show ((P l.castSucc + P l.succ) / 2 - P l.castSucc) / (P l.succ - P l.castSucc) = 1 / 2 by
          field_simp
          ring]
      norm_num
    · have h1 : P k.succ ≤ P l.castSucc := hP.monotone
        (Fin.le_iff_val_le_val.2 (show (k : ℕ) + 1 ≤ (l : ℕ) from h))
      have h0 : ∀ x ≤ P l.castSucc, max 0 (min 1 ((x - P l.castSucc) /
          (P l.succ - P l.castSucc))) = 0 := fun x hx =>
        max_eq_left ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
      rw [h0 _ (by linarith), h0 _ (by linarith), h0 _ h1]
      norm_num
  rw [eq_div_iff two_ne_zero, add_mul, Finset.sum_mul, mul_two,
    Finset.sum_congr rfl fun l _ => (mul_assoc _ _ (2 : ℝ)).trans
      (congrArg ((Q l.succ - Q l.castSucc) * ·) (hc l))]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

end Knots

namespace Braid

open LKCover

namespace PlatDisc

variable {n : ℕ} (D : PlatDisc n) (c : D.BaseLift)

/-- The handles meet no vertical ray going up from a puncture. -/
theorem handlePoint_off (s : unitInterval) (i : Fin n) {p : ball (0 : ℂ) 1} (hp : p ∈ D.marked) :
    ¬((D.handlePoint s i - p).re = 0 ∧ 0 ≤ (D.handlePoint s i - p).im) := by
  rintro ⟨hre, him⟩
  obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 (mem_image_of_mem _ hp)
  refine D.handlePoint_notMem s i ⟨p, hp, ?_⟩
  rw [← hj] at hre him ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    at hre him
  refine (Complex.ext (by rw [Complex.ofReal_re]; linarith) ?_).symm
  rw [Complex.ofReal_im]
  refine le_antisymm ?_ him
  simp only [handlePoint, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s.2.2) (D.bdry_im_neg i).le

/-- **The logarithms at the end of the handles**: from the boundary points to the middles they
change as the sums of `lowerLog` do. -/
theorem log_handleEnd :
    LogCover.log (D.handleEnd c) 0 - LogCover.log c.1 0 =
        (∑ i, ∑ p ∈ D.marked, lowerLog (D.handlePoint 1 i - p)) -
          ∑ i, ∑ p ∈ D.marked, lowerLog (D.bdry i - p) ∧
      LogCover.log (D.handleEnd c) 1 - LogCover.log c.1 1 =
        (∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.handlePoint 1 i) (D.handlePoint 1 j)) -
          ∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.bdry i) (D.bdry j) := by
  have hcov := LogCover.isCoveringMap_proj (g := Config.funs (P := D.marked) (n := n))
    Config.continuous_funs Config.funs_ne_zero
  let Γ : C(unitInterval, D.Cover) :=
    hcov.liftPath D.handlePath c.1 (D.handlePath_zero.trans c.2.symm)
  have hΓ0 : Γ 0 = c.1 := hcov.liftPath_zero _ _ _
  have hΓp : ∀ s, LogCover.proj (Γ s) = D.handlePath s :=
    congrFun (hcov.liftPath_lifts _ _ _)
  have hpt : ∀ i, Continuous fun s : unitInterval => D.handlePoint s i := fun i => by
    unfold handlePoint
    fun_prop
  have hz : ∀ i, D.handlePoint 0 i = D.bdry i := fun i => by simp [handlePoint]
  let S : Fin 2 → unitInterval → ℂ :=
    ![fun s => ∑ i, ∑ p ∈ D.marked, lowerLog (D.handlePoint s i - p),
      fun s => ∑ i, ∑ j ∈ Finset.Ioi i,
        Config.lowerSep (D.handlePoint s i) (D.handlePoint s j)]
  have hS : ∀ k, Continuous (S k) := fun k => by
    fin_cases k
    · show Continuous fun s : unitInterval =>
        ∑ i, ∑ p ∈ D.marked, lowerLog (D.handlePoint s i - p)
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun p hp =>
        continuous_lowerLog_comp ((hpt i).sub continuous_const) fun s => D.handlePoint_off s i hp
    · show Continuous fun s : unitInterval => ∑ i, ∑ j ∈ Finset.Ioi i,
        Config.lowerSep (D.handlePoint s i) (D.handlePoint s j)
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j hj => ?_
      exact continuous_const.mul (continuous_lowerLog_comp ((hpt j).sub (hpt i)) fun s h => by
        have := D.strictMono_re_handlePoint s (Finset.mem_Ioi.1 hj)
        simp only [Complex.sub_re] at h
        linarith [h.1])
  have hexp : ∀ k s, Complex.exp (S k s) = Config.funs k (D.handlePath s) := fun k s => by
    fin_cases k
    · show Complex.exp (∑ i, ∑ p ∈ D.marked, lowerLog (D.handlePoint s i - p)) =
        Config.punctureProd (UnorderedConfigurationSpace.mk (D.handleTuple s))
      rw [Complex.exp_sum, Config.punctureProd_mk]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun p hp => exp_lowerLog (sub_ne_zero.2 fun e =>
        D.handlePoint_notMem s i ⟨p, hp, e.symm⟩)
    · show Complex.exp (∑ i, ∑ j ∈ Finset.Ioi i,
          Config.lowerSep (D.handlePoint s i) (D.handlePoint s j)) =
        Config.sepSq (UnorderedConfigurationSpace.mk (D.handleTuple s))
      rw [Complex.exp_sum, Config.sepSq_mk]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Config.lowerSep, two_mul, Complex.exp_add, exp_lowerLog (sub_ne_zero.2 fun e =>
        (D.strictMono_re_handlePoint s (Finset.mem_Ioi.1 hj)).ne' (congrArg Complex.re e))]
      show _ = (D.handlePoint s i - D.handlePoint s j) ^ 2
      ring
  have key : ∀ k, LogCover.log (Γ 1) k - S k 1 = LogCover.log (Γ 0) k - S k 0 := fun k =>
    Complex.eq_of_continuous_of_forall_exists_int_mul
      (g := fun s => LogCover.log (Γ s) k - S k s)
      (((LogCover.continuous_log k).comp Γ.continuous).sub (hS k))
      (fun s => by
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
          (show Complex.exp (LogCover.log (Γ s) k) = Complex.exp (S k s) by
            rw [LogCover.exp_log, hΓp, hexp])
        exact ⟨m, by rw [hm]; ring⟩) 1 0
  have k0 := key 0
  have k1 := key 1
  simp only [hΓ0, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hz]
    at k0 k1
  refine ⟨?_, ?_⟩
  · show LogCover.log (Γ 1) 0 - _ = _
    linear_combination k0
  · show LogCover.log (Γ 1) 1 - _ = _
    linear_combination k1

/-- **The image of the end of the handles**: its logarithms are the sums of `lowerLog` at the
images of the middles. -/
theorem log_toStandardCover_handleEnd :
    LogCover.log (D.toStandardCover c (D.handleEnd c)) 0 =
        ∑ i, Config.rayLog (2 * n) (D.toStandard ((D.handleTuple 1).1 i).1) ∧
      LogCover.log (D.toStandardCover c (D.handleEnd c)) 1 =
        ∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.toStandard ((D.handleTuple 1).1 i).1)
          (D.toStandard ((D.handleTuple 1).1 j).1) := by
  obtain ⟨e0, e1⟩ := D.log_handleEnd c
  obtain ⟨f0, f1⟩ := D.log_toStandardCover c (w := D.handleTuple 1) (D.proj_handleEnd c)
  simp only [show ∀ i, Config.point (D.handleTuple 1) i = D.handlePoint 1 i from fun i => rfl]
    at f0 f1
  exact ⟨by linear_combination f0 + e0, by linear_combination f1 + e1⟩

/-- **The middles go to the middles of the standard pairs.** -/
theorem toStandard_middle (i : Fin n) :
    (D.toStandard ((D.handleTuple 1).1 i).1 : ℂ) =
      (((4 * (i : ℕ) + 2 - 2 * n) / (2 * n + 1) : ℝ) : ℂ) := by
  let k : Fin (2 * n + 1) := ⟨2 * i + 1, by omega⟩
  let p : Fin (2 * n) → ℝ := fun j => standardCoord (2 * n) j
  have hl : ∀ r : Fin (2 * n) → ℝ, Knots.withEnds r k.castSucc = r (leftIdx i) := fun r => by
    rw [show k.castSucc = (leftIdx i).castSucc.succ from Fin.ext rfl]
    simp [Knots.withEnds]
  have hr : ∀ r : Fin (2 * n) → ℝ, Knots.withEnds r k.succ = r (rightIdx i) := fun r => by
    rw [show k.succ = (rightIdx i).castSucc.succ from Fin.ext rfl]
    simp [Knots.withEnds]
  have h := Knots.interpolate_middle (Q := Knots.withEnds p)
    (Knots.strictMono_withEnds D.strictMono_point D.point_mem) k
  rw [hl, hr, hl, hr] at h
  have hre : D.handlePoint 1 i = ((D.mid i : ℝ) : ℂ) := by simp [handlePoint]
  show Complex.chordMap _ (D.handlePoint 1 i) = _
  rw [hre]
  refine Complex.ext ?_ (by rw [Complex.ofReal_im]; simp [Complex.chordMap])
  show Knots.interpolate _ _ ((D.mid i : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re, mid, h, Complex.ofReal_re]
  simp only [p, leftIdx, rightIdx, standardCoord]
  push_cast
  ring

end PlatDisc

end Braid
