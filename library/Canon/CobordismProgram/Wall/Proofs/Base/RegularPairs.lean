import Canon.CobordismProgram.Fold.Proofs.Frame
import Canon.CobordismProgram.Wall.Proofs.Slices.Condition

/-!
# The condition at the wall under shears along the last vector

The condition on last times and first coordinates at a point of the wall is that the times of the
wall, read in the vectors moved along the last one into the wall, pair positively with the times of
the vectors before the last.  Shearing the vectors along the last one by a share of the whole move
keeps it, so the shears and pullbacks of frames by which walls are straightened keep it.

## Main results

* `CobordismProgram.Walls.isRegularPair_iff`
* `CobordismProgram.Walls.IsRegularPair.of_share`: shears by a share keep the condition.
* `CobordismProgram.Walls.IsRegularPair.shearFrame`, `foldFrame`.
-/

open Set Canon.Bordism Matrix
open CobordismGeneral.Slices (lastTimes)

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {b d b' d' : Fin (n + 1) → ℝ}

/-- The condition as a sum over the entries before the last. -/
theorem isRegularPair_iff :
    IsRegularPair b d ↔ 0 < d (Fin.last n) ∧ 0 < ∑ i : Fin n,
      b i.castSucc * (d (Fin.last n) * b i.castSucc - d i.castSucc * b (Fin.last n)) := by
  refine and_congr_right fun _ ↦ ?_
  rw [← sub_pos]
  refine Eq.to_iff (congrArg (0 < ·) ?_)
  simp only [dotProduct, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib]
  simp only [mul_comm, mul_left_comm]
  ring

/-- With no first coordinates before the last the condition is that some of these last times is
not zero. -/
theorem isRegularPair_iff_of_eq_zero (hd : 0 < d (Fin.last n))
    (h : ∀ i : Fin n, d i.castSucc = 0) : IsRegularPair b d ↔ ∃ i : Fin n, b i.castSucc ≠ 0 := by
  simp only [isRegularPair_iff, hd, true_and, h, zero_mul, sub_zero]
  refine ⟨fun hs ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra! hz
    simp [hz] at hs
  · refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · nlinarith [mul_self_nonneg (b j.castSucc)]
    · nlinarith [mul_self_pos.2 hi]

/-- **Shears along the last vector by a share of the move into the wall keep the condition.** -/
theorem IsRegularPair.of_share (h : IsRegularPair b d) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hlast : d' (Fin.last n) = d (Fin.last n))
    (hb : ∀ i : Fin n, d (Fin.last n) * b' i.castSucc =
      d (Fin.last n) * b i.castSucc - μ * (d i.castSucc * b (Fin.last n)))
    (hd : ∀ i : Fin n, d' i.castSucc * b' (Fin.last n) =
      (1 - μ) * (d i.castSucc * b (Fin.last n))) :
    IsRegularPair b' d' := by
  obtain ⟨hpos, hsum⟩ := isRegularPair_iff.1 h
  refine isRegularPair_iff.2 ⟨hlast ▸ hpos, pos_of_mul_pos_right ?_ hpos.le⟩
  let X : Fin n → ℝ := fun i ↦ d (Fin.last n) * b i.castSucc
  let Y : Fin n → ℝ := fun i ↦ d i.castSucc * b (Fin.last n)
  have e : ∀ i : Fin n, d (Fin.last n) * (b' i.castSucc * (d' (Fin.last n) * b' i.castSucc -
      d' i.castSucc * b' (Fin.last n))) =
      (1 - μ) * (X i * (X i - Y i)) + μ * ((X i - Y i) * (X i - Y i)) := fun i ↦ by
    rw [hd i, hlast, ← mul_assoc, hb i]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h₀ : 0 < ∑ i, X i * (X i - Y i) := by
    rw [show (∑ i, X i * (X i - Y i)) = d (Fin.last n) * ∑ i : Fin n, b i.castSucc *
      (d (Fin.last n) * b i.castSucc - d i.castSucc * b (Fin.last n)) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [X, Y]; ring]
    exact mul_pos hpos hsum
  have h₁ : 0 < ∑ i, (X i - Y i) * (X i - Y i) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun hz ↦ ?_
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 hz.symm
    exact h₀.ne' (Finset.sum_eq_zero fun i hi ↦ by rw [mul_self_eq_zero.1 (hz' i hi), mul_zero])
  rcases eq_or_lt_of_le hμ.2 with rfl | hμ₁
  · simpa using h₁
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hμ₁) h₀) (mul_nonneg hμ.1 h₁.le)

variable {e : Fin (n + 1) → Ambient (n + 1)}

/-- **Sheared frames keep the condition.** -/
theorem IsRegularPair.shearFrame (h : IsRegularPair (lastTimes e) (wallDiff e)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    IsRegularPair (lastTimes (Fold.shearFrame s e)) (wallDiff (Fold.shearFrame s e)) := by
  have hpos := h.1
  set t : ℝ := wallDiff e (Fin.last n) with ht
  have hw : 0 < t ^ 2 + 1 := by positivity
  have hcr : Fold.crossing e = t := max_eq_left hpos.le
  have hmul : ∀ i : Fin n, s * Fold.foldShear 1 e i.castSucc * t =
      s * (t ^ 2 / (t ^ 2 + 1)) * wallDiff e i.castSucc := fun i ↦ by
    rw [Fold.foldShear, Fold.foldWeight, hcr, one_pow]
    change s * (wallDiff e i.castSucc * t / (t ^ 2 + 1)) * t = _
    ring
  refine h.of_share (μ := s * (t ^ 2 / (t ^ 2 + 1)))
    ⟨mul_nonneg hs.1 (by positivity), mul_le_one₀ hs.2 (by positivity)
      ((div_le_one hw).2 (by linarith))⟩ ?_ (fun i ↦ ?_) fun i ↦ ?_
  · simp [wallDiff, Fold.shearFrame]
  · simp only [lastTimes, Fold.shearFrame, (Fin.castSucc_lt_last i).ne, if_false, Prod.snd_sub,
      Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(e (Fin.last n)).2 (Fin.last n)) * hmul i
  · simp only [lastTimes, wallDiff, wallCoord, Fold.shearFrame, (Fin.castSucc_lt_last i).ne,
      if_false, if_true, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := hmul i
    simp only [wallDiff, wallCoord, ht] at this ⊢
    linear_combination (-(e (Fin.last n)).2 (Fin.last n)) * this

/-- **Pulled back frames keep the condition.** -/
theorem IsRegularPair.foldFrame (h : IsRegularPair (lastTimes e) (wallDiff e)) (c : ℝ) :
    IsRegularPair (lastTimes (Fold.foldFrame c e)) (wallDiff (Fold.foldFrame c e)) := by
  have hpos := h.1
  set t : ℝ := wallDiff e (Fin.last n) with ht
  have hw : 0 < t ^ 2 + c ^ 2 := by positivity
  have hcr : Fold.crossing e = t := max_eq_left hpos.le
  have hw' : Fold.foldWeight c e = t ^ 2 + c ^ 2 := by rw [Fold.foldWeight, hcr]
  refine h.of_share (μ := t ^ 2 / (t ^ 2 + c ^ 2))
    ⟨by positivity, (div_le_one hw).2 (le_add_of_nonneg_right (sq_nonneg c))⟩ ?_ (fun i ↦ ?_)
    fun i ↦ ?_
  · simp [wallDiff, wallCoord, Fold.foldFrame, Fold.height, Fold.heightUnit]
    ring
  · simp only [lastTimes, Fold.foldFrame, (Fin.castSucc_lt_last i).ne, if_false, Prod.snd_add,
      Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fold.heightUnit, Pi.zero_apply, mul_zero, add_zero, Fold.foldShear, hcr, hw']
    change t * _ = _
    simp only [wallDiff, wallCoord, Fold.height]
    field_simp
    rw [show (e (Fin.last n)).1 0 = t from rfl]
    ring
  · simp only [lastTimes, wallDiff, wallCoord, Fold.foldFrame, (Fin.castSucc_lt_last i).ne,
      if_false, if_true, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fold.heightUnit, Pi.zero_apply,
      Pi.single_eq_same, mul_zero, add_zero, mul_one, Fold.foldShear, hcr, hw', Fold.height, ht]
    simp only [ht, wallDiff, wallCoord] at hw
    field_simp
    ring

end CobordismProgram.Walls
