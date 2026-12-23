import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Scan
import Canon.CobordismProgram.MadsenTillmann
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates of the ball compatible with suspension

The open unit ball of `ℝ^N` is stretched coordinate by coordinate, from the last one down: with
`Tᵢ = ∑_{j ≥ i} wⱼ²` the coordinate `wᵢ` goes to `4 wᵢ √(1 - Tᵢ₊₁) / (1 - Tᵢ)`.  Raising a vector
at the height `u` becomes adding the coordinate of speed `speed u`, exactly; and the pairing of a
vector with its image tends to infinity at the sphere.

## Main definitions

* `CobordismProgram.Collapse.tailSq w i`: the sum `Tᵢ`.
* `CobordismProgram.Collapse.footCoords w`: the stretched vector.

## Main results

* `CobordismProgram.Collapse.footCoords_raiseVector`
* `CobordismProgram.Collapse.exists_one_sub_norm_sq_ge`
-/

open CobordismProgram.Stages CobordismProgram.MadsenTillmann CobordismProgram.Submanifolds
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace CobordismProgram.Collapse

variable {N : ℕ} (w : EuclideanSpace ℝ (Fin N))

/-- The sum of the squares of the coordinates from the index `k` on. -/
def tailSq (k : ℕ) : ℝ :=
  ∑ i : Fin N, if k ≤ (i : ℕ) then w i ^ 2 else 0

/-- From the first index on it is the square length. -/
theorem tailSq_zero : tailSq w 0 = ‖w‖ ^ 2 := by
  simp [tailSq, EuclideanSpace.real_norm_sq_eq]

/-- Past the last index it is zero. -/
theorem tailSq_of_le {k : ℕ} (h : N ≤ k) : tailSq w k = 0 :=
  Finset.sum_eq_zero fun i _ ↦ if_neg (not_le.2 (i.2.trans_le h))

/-- One coordinate split off. -/
theorem tailSq_eq_add (i : Fin N) : tailSq w i = w i ^ 2 + tailSq w (i + 1) := by
  rw [tailSq, tailSq, ← Finset.sum_ite_eq' Finset.univ i (fun j ↦ w j ^ 2) |>.trans
    (if_pos (Finset.mem_univ i)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (j : ℕ) i with h | h | h
  · have : j ≠ i := fun e ↦ by simp [e] at h
    simp [this, not_le.2 h, not_le.2 (Nat.lt_succ_of_lt h)]
  · obtain rfl := Fin.ext h
    simp
  · have : j ≠ i := fun e ↦ by simp [e] at h
    simp [this, h.le, Nat.succ_le_of_lt h]

/-- It is at most the square length. -/
theorem tailSq_le (k : ℕ) : tailSq w k ≤ ‖w‖ ^ 2 := by
  rw [← tailSq_zero]
  exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> first | rfl | omega | exact sq_nonneg _

/-- It is not negative. -/
theorem tailSq_nonneg (k : ℕ) : 0 ≤ tailSq w k :=
  Finset.sum_nonneg fun i _ ↦ by split_ifs <;> first | rfl | exact sq_nonneg _

/-- For a vector of length less than one it is less than one. -/
theorem tailSq_lt_one (hw : ‖w‖ < 1) (k : ℕ) : tailSq w k < 1 :=
  (tailSq_le w k).trans_lt (pow_lt_one₀ (norm_nonneg _) hw two_ne_zero)

/-- It depends continuously on the vector. -/
theorem continuous_tailSq (k : ℕ) :
    Continuous fun v : EuclideanSpace ℝ (Fin N) ↦ tailSq v k :=
  continuous_finsetSum _ fun i _ ↦ by
    split_ifs
    · exact (PiLp.continuous_apply 2 _ i).pow 2
    · exact continuous_const

/-- The stretched vector. -/
def footCoords : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ 4 * w i * √(1 - tailSq w (i + 1)) / (1 - tailSq w i)

/-- Stretching is continuous on the open ball. -/
theorem continuous_footCoords {P : Type*} [TopologicalSpace P]
    {f : P → EuclideanSpace ℝ (Fin N)} (hf : Continuous f) (h : ∀ p, ‖f p‖ < 1) :
    Continuous fun p ↦ footCoords (f p) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp hf)).mul
      (continuous_const.sub ((continuous_tailSq _).comp hf)).sqrt).div
        (continuous_const.sub ((continuous_tailSq _).comp hf))
        fun p ↦ (sub_pos.2 (tailSq_lt_one _ (h p) _)).ne')

/-- The pairing of a vector with its stretched vector. -/
theorem inner_footCoords : ⟪w, footCoords w⟫ =
    ∑ i : Fin N, 4 * w i ^ 2 * √(1 - tailSq w (i + 1)) / (1 - tailSq w i) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [footCoords]; ring

/-- The squares of a raised vector from an index on. -/
theorem tailSq_raiseVector (t : I) {k : ℕ} (hk : k ≤ N) :
    tailSq (raiseVector t w) k =
      (1 - (2 * (t : ℝ) - 1) ^ 2) * tailSq w k + (2 * (t : ℝ) - 1) ^ 2 := by
  have ht : 0 ≤ 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [t.2.1, t.2.2]
  rw [tailSq, Fin.sum_univ_castSucc, tailSq, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc]
    split_ifs <;> simp [raiseVector, mul_pow, Real.sq_sqrt ht]
  · simp [hk, raiseVector]

/-- Stretching turns raising into adding the coordinate of the speed. -/
theorem footCoords_raiseVector {t : I} (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    footCoords (raiseVector t w) =
      inclSucc N (footCoords w) + speed t • axis (Fin.last N) := by
  have hA : 0 < 1 - (2 * (t : ℝ) - 1) ^ 2 := by nlinarith [ht.1, ht.2]
  ext i
  induction i using Fin.lastCases with
  | last =>
    have h := tailSq_raiseVector w t (le_refl N)
    rw [tailSq_of_le w le_rfl, mul_zero, zero_add] at h
    have hl : raiseVector t w (Fin.last N) = 2 * (t : ℝ) - 1 := by simp [raiseVector]
    have hu : (t : ℝ) * (1 - t) ≠ 0 := (mul_pos ht.1 (sub_pos.2 ht.2)).ne'
    simp only [footCoords, Fin.val_last, h, hl, tailSq_of_le _ le_rfl, sub_zero, Real.sqrt_one,
      mul_one, PiLp.add_apply, PiLp.smul_apply, inclSucc_last, PiLp.single_eq_same, smul_eq_mul,
      zero_add, speed]
    rw [show (1 : ℝ) - (2 * (t : ℝ) - 1) ^ 2 = 4 * ((t : ℝ) * (1 - t)) by ring]
    field_simp
  | cast j =>
    have h₁ := tailSq_raiseVector w t (k := j) j.2.le
    have h₂ := tailSq_raiseVector w t (k := j + 1) j.2
    set A := 1 - (2 * (t : ℝ) - 1) ^ 2 with hAdef
    have e : ∀ T : ℝ, 1 - (A * T + (2 * (t : ℝ) - 1) ^ 2) = A * (1 - T) := fun T ↦ by
      rw [hAdef]; ring
    have hv : raiseVector t w j.castSucc = √A * w j := by simp [raiseVector, A]
    simp only [footCoords, Fin.val_castSucc, PiLp.add_apply, PiLp.smul_apply,
      inclSucc_castSucc, PiLp.single_apply, (Fin.castSucc_lt_last j).ne, if_false, smul_zero,
      add_zero, h₁, h₂, e, hv, Real.sqrt_mul hA.le]
    rw [show 4 * (√A * w j) * (√A * √(1 - tailSq w (↑j + 1))) =
      (√A * √A) * (4 * w j * √(1 - tailSq w (↑j + 1))) by ring, Real.mul_self_sqrt hA.le,
      mul_div_mul_left _ _ hA.ne']

/-- Vectors whose pairing with the stretched vector is bounded stay away from the sphere. -/
theorem exists_one_sub_norm_sq_ge (N : ℕ) (K : ℝ) : ∃ c > 0, ∀ w : EuclideanSpace ℝ (Fin N),
    ‖w‖ < 1 → ⟪w, footCoords w⟫ ≤ K → c ≤ 1 - ‖w‖ ^ 2 := by
  suffices h : ∀ j, ∃ c > 0, ∀ w : EuclideanSpace ℝ (Fin N),
      ‖w‖ < 1 → ⟪w, footCoords w⟫ ≤ K → c ≤ 1 - tailSq w (N - j) by
    simpa [tailSq_zero] using h N
  intro j
  induction j with
  | zero => exact ⟨1, one_pos, fun w _ _ ↦ by simp [tailSq_of_le]⟩
  | succ j ih =>
    obtain ⟨c, hc, hcw⟩ := ih
    by_cases hj : N ≤ j
    · exact ⟨c, hc, fun w hw hK ↦ by
        simpa [Nat.sub_eq_zero_of_le hj, Nat.sub_eq_zero_of_le (Nat.le_succ_of_le hj)] using
          hcw w hw hK⟩
    have hk : N - (j + 1) < N := by omega
    let i : Fin N := ⟨N - (j + 1), hk⟩
    have hik : (i : ℕ) + 1 = N - j := by show N - (j + 1) + 1 = N - j; omega
    refine ⟨4 * (c * √c) / (|K| + 4), by positivity, fun w hw hK ↦ ?_⟩
    have hP : c ≤ 1 - tailSq w (i + 1) := hik ▸ hcw w hw hK
    have hQ : 0 < 1 - tailSq w i := sub_pos.2 (tailSq_lt_one w hw _)
    have hterm : 4 * w i ^ 2 * √(1 - tailSq w (i + 1)) / (1 - tailSq w i) ≤ K := by
      refine le_trans ?_ hK
      rw [inner_footCoords]
      exact Finset.single_le_sum (f := fun i : Fin N ↦
        4 * w i ^ 2 * √(1 - tailSq w (i + 1)) / (1 - tailSq w i))
        (fun l _ ↦ div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (Real.sqrt_nonneg _)) (sub_pos.2 (tailSq_lt_one w hw _)).le) (Finset.mem_univ i)
    rw [div_le_iff₀ hQ] at hterm
    have hs : √(1 - tailSq w (i + 1)) ≤ 1 :=
      Real.sqrt_le_one.2 (by linarith [tailSq_nonneg w (i + 1)])
    have hcs : c * √c ≤ (1 - tailSq w (i + 1)) * √(1 - tailSq w (i + 1)) :=
      mul_le_mul hP (Real.sqrt_le_sqrt hP) (Real.sqrt_nonneg _) (hc.le.trans hP)
    rw [show w i ^ 2 = (1 - tailSq w (i + 1)) - (1 - tailSq w i) by
      rw [tailSq_eq_add]; ring] at hterm
    show 4 * (c * √c) / (|K| + 4) ≤ 1 - tailSq w i
    rw [div_le_iff₀ (by positivity)]
    have hKle := mul_le_mul_of_nonneg_right (le_abs_self K) hQ.le
    have hsQ := mul_le_mul_of_nonneg_left hs hQ.le
    linarith

end CobordismProgram.Collapse
