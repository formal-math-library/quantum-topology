import Canon.Lemmas.Braid.Homological.Conf.FigureEightValue

/-!
# The figure eights around the pairs of standard punctures

For the `2n` standard punctures the figure eight number `k` has its node midway between the
punctures `2k` and `2k + 1`, half width `3 / (2 (2n + 1))` and height `1 / (4 (2n + 1))`.

## Main definitions and results

* `Braid.Config.standardEights n`: the data.
* `Braid.Config.inPair_standardEights_iff`: the pair of a puncture.
* `Braid.Config.leftCount_standardEights`: the left punctures are the even ones.
-/

open Set Metric Function

namespace Braid.Config

/-- The standard puncture number `j` as a point of the open disc. -/
noncomputable def standardPoint (d : ℕ) (j : Fin d) : ball (0 : ℂ) 1 :=
  ⟨(standardCoord d j : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, standardCoord, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < d + 1), div_lt_one (by positivity), abs_lt]
    have h : ((j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast j.isLt
    have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    constructor <;> linarith⟩

/-- It is a puncture. -/
theorem standardPoint_mem (d : ℕ) (j : Fin d) : standardPoint d j ∈ standardPunctures d := by
  obtain ⟨p, hp, he⟩ := mem_punctures_standardPunctures.2 ⟨j, rfl⟩
  exact (Subtype.ext he : p = standardPoint d j) ▸ hp

/-- Every standard puncture is one of them. -/
theorem exists_standardPoint_eq {d : ℕ} {p : ball (0 : ℂ) 1} (hp : p ∈ standardPunctures d) :
    ∃ j, standardPoint d j = p := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1
    (⟨p, hp, rfl⟩ : (p : ℂ) ∈ punctures (standardPunctures d))
  exact ⟨j, Subtype.ext hj⟩

/-- **The figure eights around the pairs `2k`, `2k + 1`.** -/
noncomputable def standardEights (n : ℕ) : EightData (standardPunctures (2 * n)) n where
  node k := (4 * (k : ℕ) + 2 - 2 * n) / (2 * n + 1)
  width _ := 3 / (2 * (2 * n + 1))
  height _ := 1 / (4 * (2 * n + 1))
  width_pos _ := by positivity
  height_pos _ := by positivity
  node_add_lt i j hij := by
    have h : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_sub_div _ _ (by positivity) (by positivity)]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    nlinarith [sq_nonneg ((2 : ℝ) * n + 1)]
  norm_le k θ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    have h1 : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have hre : |(Lemniscate.curve ((4 * ((k : ℕ) : ℝ) + 2 - 2 * n) / (2 * n + 1))
        (3 / (2 * (2 * n + 1))) (1 / (4 * (2 * n + 1))) θ).re| ≤
        |(4 * ((k : ℕ) : ℝ) + 2 - 2 * n) / (2 * n + 1)| + 3 / (2 * (2 * n + 1)) := by
      have := Lemniscate.abs_re_curve_sub_le (m := (4 * ((k : ℕ) : ℝ) + 2 - 2 * n) / (2 * n + 1))
        (h := 1 / (4 * (2 * n + 1))) (by positivity : (0 : ℝ) ≤ 3 / (2 * (2 * n + 1))) θ
      exact (abs_sub_abs_le_abs_sub _ _ |>.trans this |> sub_le_iff_le_add'.1)
    have him : |(Lemniscate.curve ((4 * ((k : ℕ) : ℝ) + 2 - 2 * n) / (2 * n + 1))
        (3 / (2 * (2 * n + 1))) (1 / (4 * (2 * n + 1))) θ).im| ≤ 1 / (4 * (2 * n + 1)) := by
      show |-(1 / (4 * (2 * (n : ℝ) + 1)) * Real.sin (4 * Real.pi * θ))| ≤ _
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (2 * n + 1)))]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    refine (add_le_add hre him).trans ?_
    have hm : |(4 * ((k : ℕ) : ℝ) + 2 - 2 * n) / (2 * n + 1)| ≤ (2 * n - 2) / (2 * n + 1) := by
      rw [abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hpos.le
    refine (add_le_add (add_le_add hm le_rfl) le_rfl).trans ?_
    rw [div_add_div _ _ hpos.ne' (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg ((2 : ℝ) * n + 1)]
  left k := standardPoint (2 * n) ⟨2 * (k : ℕ), by omega⟩
  right k := standardPoint (2 * n) ⟨2 * (k : ℕ) + 1, by omega⟩
  left_mem _ := standardPoint_mem _ _
  right_mem _ := standardPoint_mem _ _
  left_re k := by
    show standardCoord (2 * n) (2 * (k : ℕ)) ∈ _
    rw [standardCoord]
    push_cast
    constructor
    · rw [div_sub_div _ _ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((2 : ℝ) * n + 1)]
    · exact div_lt_div_of_pos_right (by linarith) (by positivity)
  left_add_right k := by
    show standardCoord (2 * n) (2 * (k : ℕ)) + standardCoord (2 * n) (2 * (k : ℕ) + 1) = _
    rw [standardCoord, standardCoord]
    push_cast
    ring
  im_eq_zero p hp := by
    obtain ⟨j, rfl⟩ := exists_standardPoint_eq hp
    exact Complex.ofReal_im _
  outside k p hp hl hr := by
    obtain ⟨j, rfl⟩ := exists_standardPoint_eq hp
    show _ < |standardCoord (2 * n) j - _|
    have h1 : (j : ℕ) + 1 ≤ 2 * (k : ℕ) ∨ 2 * (k : ℕ) + 2 ≤ (j : ℕ) := by
      by_contra h
      rcases (by omega : (j : ℕ) = 2 * k ∨ (j : ℕ) = 2 * k + 1) with e | e
      · exact hl (congrArg _ (Fin.ext e))
      · exact hr (congrArg _ (Fin.ext e))
    rw [standardCoord]
    push_cast
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1),
      lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    rcases h1 with h1 | h1
    · have h2 : ((j : ℕ) : ℝ) + 1 ≤ 2 * (k : ℕ) := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith)]
      nlinarith
    · have h2 : (2 : ℝ) * (k : ℕ) + 2 ≤ (j : ℕ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith)]
      nlinarith

variable {n : ℕ}

/-- A puncture belongs to the figure eight of its half index. -/
theorem inPair_standardEights_iff (k : Fin n) (j : Fin (2 * n)) :
    (standardEights n).InPair k j ↔ (j : ℕ) / 2 = k := by
  have hinj : ∀ a b : ℕ, standardCoord (2 * n) a = standardCoord (2 * n) b ↔ a = b := fun a b => by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rw [standardCoord, standardCoord, div_left_inj' (by positivity)] at h
    exact_mod_cast (by linarith : (a : ℝ) = b)
  show standardCoord (2 * n) j = standardCoord (2 * n) (2 * (k : ℕ)) ∨
    standardCoord (2 * n) j = standardCoord (2 * n) (2 * (k : ℕ) + 1) ↔ _
  rw [hinj, hinj]
  omega

/-- The left punctures are the even ones. -/
theorem leftCount_standardEights (J : Fin n → Fin (2 * n))
    (hJ : ∀ k, (standardEights n).InPair k (J k)) :
    (standardEights n).leftCount J =
      (Finset.univ.filter fun k => Even (J k : ℕ)).card := by
  classical
  rw [EightData.leftCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  refine congrArg _ (Finset.filter_congr fun k _ => ?_)
  have h := (inPair_standardEights_iff k (J k)).1 (hJ k)
  show standardCoord (2 * n) (J k) = standardCoord (2 * n) (2 * (k : ℕ)) ↔ _
  rw [standardCoord, standardCoord, div_left_inj' (by positivity), Nat.even_iff]
  constructor
  · intro e
    have : (J k : ℕ) = 2 * k := by
      exact_mod_cast (by linarith : ((J k : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ))
    omega
  · intro e
    rw [show (J k : ℕ) = 2 * k by omega]

end Braid.Config
