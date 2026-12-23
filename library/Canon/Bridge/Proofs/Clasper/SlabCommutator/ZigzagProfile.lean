/-
The profile of the standard zigzag, towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The profile of the zigzag

The functions of one real variable behind the zigzag of `2 * R + 1` passes: the phase, the number
of turns passed, the tilt and the height.  The height is strictly monotone on each pass, with
alternating directions, and between the passes the number of turns passed increases strictly.

## Main definitions

* `Canon.SlabTangle.zigPhase`, `Canon.SlabTangle.zigStep`, `Canon.SlabTangle.zigTilt`,
  `Canon.SlabTangle.zigHeight`.

## Main results

* `Canon.SlabTangle.zigHeight_strictMonoOn`;
* `Canon.SlabTangle.eq_of_zigStep_eq_of_zigHeight_eq`;
* `Canon.SlabTangle.exists_pass_of_zigHeight_mem`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter

namespace Canon.SlabTangle

/-- The phase along a strand: it runs from `0` to `2 * R + 1` over the passes. -/
def zigPhase (R : ℕ) (t : ℝ) : ℝ := (t - 1 / 50) * (25 / 24) * (2 * R + 1)

/-- The number of turns passed at a phase, in steps beside the turns. -/
def zigStep (R : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * R), smoothTransition (2 * (u - (k + 1)) + 1 / 2)

/-- The tilt: the signed distance to a turn, cut off beside it. -/
def zigTilt (R : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * R), smoothTransition (4 * (u - (k + 1)) + 1) *
    smoothTransition (1 - 4 * (u - (k + 1))) * (u - (k + 1))

/-- The weight of the wave of the passes. -/
def zigBlend (R : ℕ) (u : ℝ) : ℝ :=
  smoothTransition (8 * u - 1) * smoothTransition (8 * (2 * R + 1 - u) - 1)

/-- The height of a strand. -/
def zigHeight (R : ℕ) (t : ℝ) : ℝ :=
  t + zigBlend R (zigPhase R t) * (1 / 2 - cos (π * zigPhase R t) / 4 - t)

variable {R k : ℕ} {s t u w : ℝ}

/-! ### The smooth transition at its ends -/

/-! ### The phase -/

theorem contDiff_zigPhase : ContDiff ℝ ∞ (zigPhase R) :=
  ((contDiff_id.sub contDiff_const).mul contDiff_const).mul contDiff_const

theorem hasDerivAt_zigPhase (R : ℕ) (t : ℝ) :
    HasDerivAt (zigPhase R) (25 / 24 * (2 * (R : ℝ) + 1)) t :=
  ((((hasDerivAt_id' t).sub_const (1 / 50)).mul_const (25 / 24)).mul_const
    (2 * (R : ℝ) + 1)).congr_deriv (by ring)

theorem zigPhase_strictMono (R : ℕ) : StrictMono (zigPhase R) := fun s t h =>
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by norm_num)) (by positivity)

theorem zigPhase_one_div_fifty (R : ℕ) : zigPhase R (1 / 50) = 0 := by simp [zigPhase]

theorem zigPhase_top (R : ℕ) : zigPhase R (49 / 50) = 2 * (R : ℝ) + 1 := by
  rw [zigPhase]
  ring

/-- The parameter at a phase in the first quarter is at most `26 / 100`. -/
theorem le_of_zigPhase_le (h : zigPhase R t ≤ 1 / 4) : t ≤ 26 / 100 := by
  by_contra ht
  have hR : (0 : ℝ) ≤ R := by positivity
  rw [zigPhase] at h
  nlinarith

/-- The parameter at a phase in the last quarter is at least `74 / 100`. -/
theorem ge_of_le_zigPhase (h : 2 * (R : ℝ) + 1 - 1 / 4 ≤ zigPhase R t) : 74 / 100 ≤ t := by
  by_contra ht
  have hR : (0 : ℝ) ≤ R := by positivity
  rw [zigPhase] at h
  nlinarith

/-! ### The number of turns passed -/

theorem contDiff_zigStep : ContDiff ℝ ∞ (zigStep R) :=
  ContDiff.sum fun _ _ => smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)

theorem zigStep_monotone (R : ℕ) : Monotone (zigStep R) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => smoothTransition.monotone (by linarith)

theorem zigStep_nonneg (R : ℕ) (u : ℝ) : 0 ≤ zigStep R u :=
  Finset.sum_nonneg fun _ _ => smoothTransition.nonneg _

theorem zigStep_le (R : ℕ) (u : ℝ) : zigStep R u ≤ 2 * (R : ℝ) :=
  (Finset.sum_le_sum fun _ _ => smoothTransition.le_one _).trans (le_of_eq (by simp))

/-- Away from the turns the number of turns passed is that of the pass. -/
theorem zigStep_eq (hk : k ≤ 2 * R) (h1 : k ≠ 0 → (k : ℝ) + 1 / 4 ≤ u)
    (h2 : k ≠ 2 * R → u ≤ (k : ℝ) + 3 / 4) : zigStep R u = k := by
  have hterm : ∀ j ∈ Finset.range (2 * R),
      smoothTransition (2 * (u - (j + 1)) + 1 / 2) = if j < k then (1 : ℝ) else 0 := by
    intro j hj
    split_ifs with hjk
    · have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      exact smoothTransition.one_of_one_le (by linarith [h1 (by omega)])
    · have h : (k : ℝ) ≤ j := by exact_mod_cast not_lt.1 hjk
      exact smoothTransition.zero_of_nonpos (by
        linarith [h2 (by have := Finset.mem_range.1 hj; omega)])
  rw [zigStep, Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range (2 * R)).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [this]

theorem hasDerivAt_zigStep (R : ℕ) (u : ℝ) : HasDerivAt (zigStep R)
    (∑ k ∈ Finset.range (2 * R), deriv smoothTransition (2 * (u - (k + 1)) + 1 / 2) * 2) u :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_smoothTransition _).comp u
    (h := fun y => 2 * (y - ((k : ℝ) + 1)) + 1 / 2)
    ((((hasDerivAt_id' u).sub_const ((k : ℝ) + 1)).const_mul 2).add_const (1 / 2 : ℝ)
      |>.congr_deriv (mul_one 2))

theorem deriv_zigStep_nonneg (R : ℕ) (u : ℝ) :
    0 ≤ ∑ k ∈ Finset.range (2 * R), deriv smoothTransition (2 * (u - (k + 1)) + 1 / 2) * 2 :=
  Finset.sum_nonneg fun _ _ => mul_nonneg smoothTransition.monotone.deriv_nonneg zero_le_two

/-- At a turn the number of turns passed increases. -/
theorem deriv_zigStep_pos {j : ℕ} (hj : j < 2 * R) (hu : u = (j : ℝ) + 1) :
    0 < ∑ k ∈ Finset.range (2 * R), deriv smoothTransition (2 * (u - (k + 1)) + 1 / 2) * 2 := by
  refine Finset.sum_pos' (fun k _ => mul_nonneg smoothTransition.monotone.deriv_nonneg zero_le_two)
    ⟨j, Finset.mem_range.2 hj, mul_pos (deriv_smoothTransition_pos ?_ ?_) two_pos⟩ <;>
  · rw [hu]
    norm_num

/-! ### The tilt -/

theorem contDiff_zigTilt : ContDiff ℝ ∞ (zigTilt R) :=
  ContDiff.sum fun _ _ => ((smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))).mul (contDiff_id.sub contDiff_const)

/-- A summand of the tilt vanishes away from its turn. -/
theorem zigTilt_term_eq_zero {v : ℝ} (hv : v ≤ -(1 / 4) ∨ 1 / 4 ≤ v) :
    smoothTransition (4 * v + 1) * smoothTransition (1 - 4 * v) * v = 0 := by
  rcases hv with hv | hv
  · rw [smoothTransition.zero_of_nonpos (show 4 * v + 1 ≤ 0 by linarith)]
    ring
  · rw [smoothTransition.zero_of_nonpos (show 1 - 4 * v ≤ 0 by linarith)]
    ring

/-- Away from the turns there is no tilt. -/
theorem zigTilt_eq_zero (h1 : k ≠ 0 → (k : ℝ) + 1 / 4 ≤ u)
    (h2 : k ≠ 2 * R → u ≤ (k : ℝ) + 3 / 4) : zigTilt R u = 0 := by
  refine Finset.sum_eq_zero fun j hj => zigTilt_term_eq_zero ?_
  rcases lt_or_ge j k with hjk | hjk
  · have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    exact Or.inr (by linarith [h1 (by omega)])
  · have h : (k : ℝ) ≤ j := by exact_mod_cast hjk
    exact Or.inl (by linarith [h2 (by have := Finset.mem_range.1 hj; omega)])

/-- At a turn the tilt has unit slope. -/
theorem hasDerivAt_zigTilt_turn {j : ℕ} (hj : j < 2 * R) :
    HasDerivAt (zigTilt R) 1 ((j : ℝ) + 1) := by
  set f : ℝ → ℝ := fun y =>
    smoothTransition (4 * (y - (j + 1)) + 1) * smoothTransition (1 - 4 * (y - (j + 1))) with hf
  have hd : Differentiable ℝ f := ((smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))) |>.differentiable one_ne_zero
  have hmain : HasDerivAt (fun y => f y * (y - ((j : ℝ) + 1))) 1 ((j : ℝ) + 1) := by
    have hval : f ((j : ℝ) + 1) = 1 := by simp [hf]
    refine ((hd ((j : ℝ) + 1)).hasDerivAt.mul
      ((hasDerivAt_id' ((j : ℝ) + 1)).sub_const ((j : ℝ) + 1))).congr_deriv ?_
    rw [hval, sub_self]
    ring
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (j : ℝ) + 1 - 1 / 2 < j + 1 by linarith)
    (show (j : ℝ) + 1 < j + 1 + 1 / 2 by linarith)] with y hy
  refine Finset.sum_eq_single j (fun i _ hij => zigTilt_term_eq_zero ?_) (fun h => ?_)
  · rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact Or.inr (by linarith [hy.1])
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      exact Or.inl (by linarith [hy.2])
  · exact absurd (Finset.mem_range.2 hj) h

/-! ### The weight of the wave -/

theorem contDiff_zigBlend : ContDiff ℝ ∞ (zigBlend R) :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul
      (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem zigBlend_mem (R : ℕ) (u : ℝ) : zigBlend R u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

theorem zigBlend_eq_zero (h : u ≤ 1 / 8 ∨ 2 * (R : ℝ) + 1 - 1 / 8 ≤ u) : zigBlend R u = 0 := by
  rcases h with h | h
  · rw [zigBlend, smoothTransition.zero_of_nonpos (show 8 * u - 1 ≤ 0 by linarith)]
    ring
  · rw [zigBlend,
      smoothTransition.zero_of_nonpos (show 8 * (2 * (R : ℝ) + 1 - u) - 1 ≤ 0 by linarith)]
    ring

theorem zigBlend_eq_one (h : u ∈ Icc (1 / 4 : ℝ) (2 * (R : ℝ) + 1 - 1 / 4)) :
    zigBlend R u = 1 := by
  rw [zigBlend, smoothTransition.one_of_one_le (by linarith [h.1]),
    smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

/-! ### Signs of sine and cosine -/

/-- The sine has the sign of the half period. -/
theorem neg_one_pow_mul_sin_pos (h1 : (k : ℝ) < u) (h2 : u < k + 1) :
    0 < (-1 : ℝ) ^ k * sin (π * u) := by
  have hs := sin_pos_of_pos_of_lt_pi (x := π * (u - k)) (mul_pos pi_pos (sub_pos.2 h1))
    (by nlinarith [pi_pos])
  rw [mul_sub, mul_comm π (k : ℝ), sin_sub_nat_mul_pi] at hs
  exact hs

/-- The cosine at least an eighth of a half period away from the start. -/
theorem cos_pi_mul_le (h1 : 1 / 8 ≤ u) (h2 : u ≤ 1) : cos (π * u) ≤ 94 / 100 := by
  have hle : cos (π * u) ≤ cos (3 / 8) := cos_le_cos_of_nonneg_of_le_pi (by norm_num)
    (by nlinarith [pi_pos]) (by nlinarith [pi_gt_three])
  have hb := abs_le.1 (cos_bound (x := 3 / 8) (by norm_num [abs_of_pos]))
  norm_num [abs_of_pos] at hb
  linarith [hb.2]

/-- The cosine in the first quarter of a half period. -/
theorem le_cos_pi_mul (h1 : 0 ≤ u) (h2 : u ≤ 1 / 4) : 7 / 10 ≤ cos (π * u) := by
  have hle : cos (π / 4) ≤ cos (π * u) := cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le h1) (by linarith [pi_pos]) (by nlinarith [pi_pos])
  have h4 : 14 / 10 ≤ sqrt 2 := le_sqrt_of_sq_le (by norm_num)
  rw [cos_pi_div_four] at hle
  linarith

theorem cos_pi_mul_sub (R : ℕ) (v : ℝ) :
    cos (π * (2 * (R : ℝ) + 1 - v)) = -cos (π * v) := by
  rw [show π * (2 * (R : ℝ) + 1 - v) = (π - π * v) + (R : ℕ) * (2 * π) by ring,
    cos_add_nat_mul_two_pi, cos_pi_sub]

/-! ### The height -/

theorem contDiff_zigHeight : ContDiff ℝ ∞ (zigHeight R) :=
  contDiff_id.add ((contDiff_zigBlend.comp contDiff_zigPhase).mul
    ((contDiff_const.sub
      ((contDiff_cos.comp (contDiff_const.mul contDiff_zigPhase)).div_const 4)).sub contDiff_id))

/-- The height is between the parameter and the wave. -/
theorem zigHeight_eq (R : ℕ) (t : ℝ) : zigHeight R t =
    (1 - zigBlend R (zigPhase R t)) * t +
      zigBlend R (zigPhase R t) * (1 / 2 - cos (π * zigPhase R t) / 4) := by
  rw [zigHeight]
  ring

theorem zigHeight_le {b : ℝ} (ht : t ≤ b) (hb : 1 / 2 - cos (π * zigPhase R t) / 4 ≤ b) :
    zigHeight R t ≤ b := by
  obtain ⟨h0, h1⟩ := zigBlend_mem R (zigPhase R t)
  rw [zigHeight_eq]
  nlinarith

theorem le_zigHeight {b : ℝ} (ht : b ≤ t) (hb : b ≤ 1 / 2 - cos (π * zigPhase R t) / 4) :
    b ≤ zigHeight R t := by
  obtain ⟨h0, h1⟩ := zigBlend_mem R (zigPhase R t)
  rw [zigHeight_eq]
  nlinarith

theorem zigHeight_of_le (ht : t ≤ 1 / 50) : zigHeight R t = t := by
  have h : zigPhase R t ≤ 0 :=
    zigPhase_one_div_fifty R ▸ (zigPhase_strictMono R).monotone ht
  rw [zigHeight, zigBlend_eq_zero (Or.inl (by linarith))]
  ring

theorem zigHeight_of_ge (ht : 49 / 50 ≤ t) : zigHeight R t = t := by
  have h : 2 * (R : ℝ) + 1 ≤ zigPhase R t :=
    zigPhase_top R ▸ (zigPhase_strictMono R).monotone ht
  rw [zigHeight, zigBlend_eq_zero (Or.inr (by linarith))]
  ring

theorem zigHeight_mem_Ioo (ht : t ∈ Ioo (0 : ℝ) 1) : zigHeight R t ∈ Ioo (0 : ℝ) 1 := by
  have h1 := neg_one_le_cos (π * zigPhase R t)
  have h2 := cos_le_one (π * zigPhase R t)
  constructor
  · exact (lt_min ht.1 (by norm_num)).trans_le
      (le_zigHeight (b := min t (1 / 4)) (min_le_left _ _)
        ((min_le_right _ _).trans (by linarith)))
  · exact (zigHeight_le (b := max t (3 / 4)) (le_max_left _ _)
      ((show _ ≤ (3 / 4 : ℝ) by linarith).trans (le_max_right _ _))).trans_lt
      (max_lt ht.2 (by norm_num))

theorem zigHeight_le_of_le (ht : t ≤ 98 / 100) : zigHeight R t ≤ 98 / 100 :=
  zigHeight_le ht (by linarith [neg_one_le_cos (π * zigPhase R t)])

/-- The wave is above the parameter where the blend increases and below it where it decreases. -/
theorem blend_mul_gap_nonneg (R : ℕ) (t : ℝ) :
    0 ≤ deriv smoothTransition (8 * zigPhase R t - 1) *
        (1 / 2 - cos (π * zigPhase R t) / 4 - t) ∧
      deriv smoothTransition (8 * (2 * (R : ℝ) + 1 - zigPhase R t) - 1) *
        (1 / 2 - cos (π * zigPhase R t) / 4 - t) ≤ 0 := by
  constructor
  · rcases le_or_gt (8 * zigPhase R t - 1) 0 with h | h
    · rw [deriv_smoothTransition_eq_zero (Or.inl h), zero_mul]
    rcases le_or_gt 1 (8 * zigPhase R t - 1) with h' | h'
    · rw [deriv_smoothTransition_eq_zero (Or.inr h'), zero_mul]
    refine mul_nonneg smoothTransition.monotone.deriv_nonneg ?_
    linarith [le_of_zigPhase_le (R := R) (t := t) (by linarith),
      cos_pi_mul_le (u := zigPhase R t) (by linarith) (by linarith)]
  · rcases le_or_gt (8 * (2 * (R : ℝ) + 1 - zigPhase R t) - 1) 0 with h | h
    · rw [deriv_smoothTransition_eq_zero (Or.inl h), zero_mul]
    rcases le_or_gt 1 (8 * (2 * (R : ℝ) + 1 - zigPhase R t) - 1) with h' | h'
    · rw [deriv_smoothTransition_eq_zero (Or.inr h'), zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg ?_
    have hc := cos_pi_mul_sub R (2 * (R : ℝ) + 1 - zigPhase R t)
    rw [sub_sub_cancel] at hc
    linarith [ge_of_le_zigPhase (R := R) (t := t) (by linarith),
      cos_pi_mul_le (u := 2 * (R : ℝ) + 1 - zigPhase R t) (by linarith) (by linarith)]

/-- The slope of the height. -/
theorem exists_hasDerivAt_zigHeight (R : ℕ) (t : ℝ) : ∃ v, HasDerivAt (zigHeight R) v t ∧
    1 - zigBlend R (zigPhase R t) + zigBlend R (zigPhase R t) *
      (π / 4 * sin (π * zigPhase R t) * (25 / 24 * (2 * (R : ℝ) + 1))) ≤ v ∧
    (zigPhase R t ∈ Icc (1 / 4 : ℝ) (2 * (R : ℝ) + 1 - 1 / 4) →
      v = π / 4 * sin (π * zigPhase R t) * (25 / 24 * (2 * (R : ℝ) + 1))) := by
  obtain ⟨hp, hn⟩ := blend_mul_gap_nonneg R t
  set L : ℝ := 2 * (R : ℝ) + 1 with hL
  set φ := zigPhase R t with hφ
  set D : ℝ := 25 / 24 * L
  have hP := hasDerivAt_zigPhase R t
  have hA : HasDerivAt (fun y => smoothTransition (8 * zigPhase R y - 1))
      (deriv smoothTransition (8 * φ - 1) * (8 * D)) t :=
    (hasDerivAt_smoothTransition _).comp t ((hP.const_mul 8).sub_const 1)
  have hB : HasDerivAt (fun y => smoothTransition (8 * (L - zigPhase R y) - 1))
      (deriv smoothTransition (8 * (L - φ) - 1) * (8 * -D)) t :=
    (hasDerivAt_smoothTransition _).comp t (((hP.const_sub L).const_mul 8).sub_const 1)
  have hC : HasDerivAt (fun y => 1 / 2 - cos (π * zigPhase R y) / 4 - y)
      (π / 4 * sin (π * φ) * D - 1) t :=
    ((((hP.const_mul π).cos.div_const 4).const_sub (1 / 2)).sub (hasDerivAt_id' t)).congr_deriv
      (by ring)
  have hH : HasDerivAt (zigHeight R) _ t := (hasDerivAt_id' t).add ((hA.mul hB).mul hC)
  refine ⟨_, hH, ?_, fun hu => ?_⟩
  · have hA0 := smoothTransition.nonneg (8 * φ - 1)
    have hB0 := smoothTransition.nonneg (8 * (L - φ) - 1)
    have hD : 0 ≤ D := by positivity
    show 1 - smoothTransition (8 * φ - 1) * smoothTransition (8 * (L - φ) - 1) +
      smoothTransition (8 * φ - 1) * smoothTransition (8 * (L - φ) - 1) *
        (π / 4 * sin (π * φ) * D) ≤ _
    simp only [Pi.mul_apply, ← hφ]
    nlinarith [mul_nonneg (mul_nonneg hB0 hD) hp,
      mul_nonneg (mul_nonneg hA0 hD) (neg_nonneg.2 hn)]
  · simp only [Pi.mul_apply]
    rw [← hφ, deriv_smoothTransition_eq_zero (Or.inr <| show 1 ≤ 8 * φ - 1 by linarith [hu.1]),
      deriv_smoothTransition_eq_zero (Or.inr <| show 1 ≤ 8 * (L - φ) - 1 by linarith [hu.2]),
      smoothTransition.one_of_one_le (show 1 ≤ 8 * φ - 1 by linarith [hu.1]),
      smoothTransition.one_of_one_le (show 1 ≤ 8 * (L - φ) - 1 by linarith [hu.2])]
    ring

/-- Inside the pass `k`, the first and the last one unbounded, the height has the sign of the
direction of the pass. -/
theorem neg_one_pow_mul_deriv_zigHeight_pos (hk : k ≤ 2 * R)
    (h1 : k ≠ 0 → (k : ℝ) < zigPhase R t) (h2 : k ≠ 2 * R → zigPhase R t < k + 1) :
    0 < (-1 : ℝ) ^ k * deriv (zigHeight R) t := by
  obtain ⟨v, hv, hlow, heq⟩ := exists_hasDerivAt_zigHeight R t
  rw [hv.deriv]
  have hD : 0 < 25 / 24 * (2 * (R : ℝ) + 1) := by positivity
  obtain ⟨hb0, hb1⟩ := zigBlend_mem R (zigPhase R t)
  have hend : k = 0 ∨ k = 2 * R → (zigPhase R t ≤ 1 / 8 ∨
      2 * (R : ℝ) + 1 - 1 / 8 ≤ zigPhase R t ∨
      0 < sin (π * zigPhase R t)) → 0 < (-1 : ℝ) ^ k * v := fun hk' hu => by
    have hsign : (-1 : ℝ) ^ k = 1 := by
      rcases hk' with rfl | rfl <;> simp [pow_mul]
    rw [hsign, one_mul]
    rcases hu with hu | hu | hu
    · rw [zigBlend_eq_zero (Or.inl hu)] at hlow
      linarith
    · rw [zigBlend_eq_zero (Or.inr hu)] at hlow
      linarith
    · have hc : 0 < π / 4 * sin (π * zigPhase R t) * (25 / 24 * (2 * (R : ℝ) + 1)) :=
        mul_pos (mul_pos (by positivity) hu) hD
      rcases hb0.lt_or_eq with hb | hb
      · linarith [mul_pos hb hc]
      · rw [← hb] at hlow
        linarith
  by_cases hlo : zigPhase R t < 1 / 4
  · have hk0 : k = 0 := by
      by_contra h
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      linarith [h1 h]
    refine hend (Or.inl hk0) ?_
    rcases le_or_gt (zigPhase R t) (1 / 8) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith))
        (by nlinarith [pi_pos])))
  by_cases hhi : 2 * (R : ℝ) + 1 - 1 / 4 < zigPhase R t
  · have hkR : k = 2 * R := by
      by_contra h
      have : (k : ℝ) + 1 ≤ (2 * R : ℕ) := by exact_mod_cast lt_of_le_of_ne hk h
      push_cast at this
      linarith [h2 h]
    refine hend (Or.inr hkR) ?_
    rcases le_or_gt (2 * (R : ℝ) + 1 - 1 / 8) (zigPhase R t) with h | h
    · exact Or.inr (Or.inl h)
    · have hs := neg_one_pow_mul_sin_pos (k := 2 * R) (u := zigPhase R t)
        (by push_cast; linarith) (by push_cast; linarith)
      exact Or.inr (Or.inr (by simpa [pow_mul] using hs))
  · push Not at hlo hhi
    rw [heq ⟨hlo, hhi⟩]
    have hlow' : (k : ℝ) < zigPhase R t := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · push_cast
        linarith
      · exact h1 h.ne'
    have hhigh' : zigPhase R t < k + 1 := by
      rcases hk.lt_or_eq with h | rfl
      · exact h2 h.ne
      · push_cast
        linarith
    calc (0 : ℝ) < (-1 : ℝ) ^ k * sin (π * zigPhase R t) *
          (π / 4 * (25 / 24 * (2 * (R : ℝ) + 1))) :=
            mul_pos (neg_one_pow_mul_sin_pos hlow' hhigh') (by positivity)
      _ = _ := by ring

/-- The parameters of the pass `k`, the first and the last one unbounded. -/
def passSet (R k : ℕ) : Set ℝ :=
  {t | (k ≠ 0 → (k : ℝ) ≤ zigPhase R t) ∧ (k ≠ 2 * R → zigPhase R t ≤ k + 1)}

/-- On each pass the height is strictly monotone, alternately upwards and downwards. -/
theorem zigHeight_strictMonoOn (hk : k ≤ 2 * R) :
    StrictMonoOn (fun t => (-1 : ℝ) ^ k * zigHeight R t) (passSet R k) := by
  intro a ha b hb hab
  have hd : ∀ x ∈ interior (Icc a b),
      0 < deriv (fun t => (-1 : ℝ) ^ k * zigHeight R t) x := fun x hx => by
    rw [interior_Icc] at hx
    rw [deriv_const_mul _ (contDiff_zigHeight.differentiable (by simp) x)]
    exact neg_one_pow_mul_deriv_zigHeight_pos hk
      (fun h => (ha.1 h).trans_lt (zigPhase_strictMono R hx.1))
      (fun h => (zigPhase_strictMono R hx.2).trans_le (hb.2 h))
  exact strictMonoOn_of_deriv_pos (convex_Icc a b)
    (continuous_const.mul contDiff_zigHeight.continuous).continuousOn hd
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- Two parameters are on one pass or on the two sides of a turn. -/
theorem exists_turn_or_passSet (R : ℕ) (hst : s ≤ t) :
    (∃ j < 2 * R, zigPhase R s ≤ (j : ℝ) + 1 ∧ (j : ℝ) + 1 ≤ zigPhase R t) ∨
      ∃ k ≤ 2 * R, s ∈ passSet R k ∧ t ∈ passSet R k := by
  have hmono := (zigPhase_strictMono R).monotone hst
  set k := min (2 * R) ⌊max (zigPhase R s) 0⌋₊ with hk
  have hkf : (k : ℝ) ≤ max (zigPhase R s) 0 :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (le_max_right _ _))
  have hlow : k ≠ 0 → (k : ℝ) ≤ zigPhase R s := fun h => by
    rcases le_max_iff.1 hkf with h' | h'
    · exact h'
    · exact absurd (by exact_mod_cast le_antisymm h' (Nat.cast_nonneg k)) h
  rcases (min_le_left (2 * R) ⌊max (zigPhase R s) 0⌋₊).lt_or_eq with hlt | heq
  · have hs : zigPhase R s < k + 1 := by
      have h := Nat.lt_floor_add_one (max (zigPhase R s) 0)
      have hkeq : k = ⌊max (zigPhase R s) 0⌋₊ := by
        rw [hk]
        exact min_eq_right (by omega)
      rw [← hkeq] at h
      exact (le_max_left _ _).trans_lt h
    rcases le_or_gt (zigPhase R t) (k + 1) with ht | ht
    · exact Or.inr ⟨k, hlt.le, ⟨hlow, fun _ => hs.le⟩,
        fun h => (hlow h).trans hmono, fun _ => ht⟩
    · exact Or.inl ⟨k, hlt, hs.le, ht.le⟩
  · exact Or.inr ⟨k, heq.le, ⟨hlow, fun h => absurd heq h⟩,
      fun h => (hlow h).trans hmono, fun h => absurd heq h⟩

/-- A parameter with the turns passed and the height of another is that one. -/
theorem eq_of_zigStep_eq_of_zigHeight_eq
    (hstep : zigStep R (zigPhase R s) = zigStep R (zigPhase R t))
    (hz : zigHeight R s = zigHeight R t) : s = t := by
  wlog hst : s ≤ t generalizing s t with H
  · exact (H hstep.symm hz.symm (le_of_not_ge hst)).symm
  rcases exists_turn_or_passSet R hst with ⟨j, hj, hsj, hjt⟩ | ⟨k, hk, hs, ht⟩
  · have hterm := (Finset.sum_eq_sum_iff_of_le fun (i : ℕ) (_ : i ∈ Finset.range (2 * R)) =>
      smoothTransition.monotone
      (show 2 * (zigPhase R s - (i + 1)) + 1 / 2 ≤ 2 * (zigPhase R t - (i + 1)) + 1 / 2 by
        linarith [(zigPhase_strictMono R).monotone hst])).1
      (show ∑ i ∈ Finset.range (2 * R), smoothTransition (2 * (zigPhase R s - (i + 1)) + 1 / 2) =
        ∑ i ∈ Finset.range (2 * R), smoothTransition (2 * (zigPhase R t - (i + 1)) + 1 / 2)
        from hstep) j (Finset.mem_range.2 hj)
    refine (zigPhase_strictMono R).injective ?_
    rcases hsj.lt_or_eq with h | h
    · linarith [smoothTransition_lt_half
        (show 2 * (zigPhase R s - (j + 1)) + 1 / 2 < 1 / 2 by linarith),
        smoothTransition_half, smoothTransition.monotone
          (show (1 / 2 : ℝ) ≤ 2 * (zigPhase R t - (j + 1)) + 1 / 2 by linarith)]
    rcases hjt.lt_or_eq with h' | h'
    · linarith [half_lt_smoothTransition
        (show (1 / 2 : ℝ) < 2 * (zigPhase R t - (j + 1)) + 1 / 2 by linarith),
        smoothTransition_half, smoothTransition.monotone
          (show 2 * (zigPhase R s - (j + 1)) + 1 / 2 ≤ (1 / 2 : ℝ) by linarith)]
    rw [h, h']
  · exact (zigHeight_strictMonoOn hk).injOn hs ht
      (congrArg (fun z => (-1 : ℝ) ^ k * z) hz)

/-- Where the height is stationary there is a turn. -/
theorem exists_turn_of_deriv_zigHeight_eq_zero (h : deriv (zigHeight R) t = 0) :
    ∃ j < 2 * R, zigPhase R t = (j : ℝ) + 1 := by
  rcases exists_turn_or_passSet R (le_refl t) with ⟨j, hj, h1, h2⟩ | ⟨k, hk, ⟨h1, h2⟩, -⟩
  · exact ⟨j, hj, le_antisymm h1 h2⟩
  by_cases hlo : k ≠ 0 ∧ (k : ℝ) = zigPhase R t
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlo.1
    exact ⟨j, by omega, by rw [← hlo.2]; push_cast; ring⟩
  by_cases hhi : k ≠ 2 * R ∧ zigPhase R t = k + 1
  · exact ⟨k, lt_of_le_of_ne hk hhi.1, hhi.2⟩
  push Not at hlo hhi
  have := neg_one_pow_mul_deriv_zigHeight_pos hk
    (fun hk0 => (h1 hk0).lt_of_ne (hlo hk0)) (fun hk0 => (h2 hk0).lt_of_ne (hhi hk0))
  simp [h] at this

/-- A middle height is taken in the middle half of a pass. -/
theorem exists_pass_of_zigHeight_mem (ht : zigHeight R t ∈ Icc (2 / 5 : ℝ) (3 / 5)) :
    ∃ j : Fin (2 * R + 1), |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4 := by
  obtain ⟨h1, h2⟩ := ht
  set φ := zigPhase R t with hφ
  by_cases hlo : φ < 1 / 4
  · exfalso
    rcases le_or_gt φ (1 / 8) with h | h
    · rw [zigHeight, ← hφ, zigBlend_eq_zero (Or.inl h), zero_mul, add_zero] at h1
      linarith [le_of_zigPhase_le (R := R) (t := t) (by linarith)]
    · have hc := le_cos_pi_mul (u := φ) (by linarith) hlo.le
      linarith [zigHeight_le (R := R) (t := t) (b := 35 / 100)
        (by linarith [le_of_zigPhase_le (R := R) (t := t) hlo.le]) (by linarith)]
  by_cases hhi : 2 * (R : ℝ) + 1 - 1 / 4 < φ
  · exfalso
    rcases le_or_gt (2 * (R : ℝ) + 1 - 1 / 8) φ with h | h
    · rw [zigHeight, ← hφ, zigBlend_eq_zero (Or.inr h), zero_mul, add_zero] at h2
      linarith [ge_of_le_zigPhase (R := R) (t := t) (by linarith)]
    · have hc := le_cos_pi_mul (u := 2 * (R : ℝ) + 1 - φ) (by linarith) (by linarith)
      have hs := cos_pi_mul_sub R (2 * (R : ℝ) + 1 - φ)
      rw [sub_sub_cancel] at hs
      linarith [le_zigHeight (R := R) (t := t) (b := 65 / 100)
        (by linarith [ge_of_le_zigPhase (R := R) (t := t) hhi.le]) (by linarith)]
  push Not at hlo hhi
  rw [zigHeight, ← hφ, zigBlend_eq_one ⟨hlo, hhi⟩] at h1 h2
  set j := ⌊φ⌋₊ with hj
  have hj1 : (j : ℝ) ≤ φ := Nat.floor_le (by linarith)
  have hj2 : φ < j + 1 := Nat.lt_floor_add_one φ
  have hjlt : j < 2 * R + 1 := by
    by_contra h
    have : ((2 * R + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast not_lt.1 h
    push_cast at this
    linarith
  have habs : |cos (π * (φ - j))| ≤ 2 / 5 := by
    rw [mul_sub, mul_comm π (j : ℝ), cos_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_le]
    constructor <;> linarith
  refine ⟨⟨j, hjlt⟩, abs_lt.2 ⟨?_, ?_⟩⟩
  · by_contra h
    dsimp only at h
    have := le_cos_pi_mul (u := φ - j) (by linarith) (by linarith)
    linarith [(abs_le.1 habs).2]
  · by_contra h
    dsimp only at h
    have := le_cos_pi_mul (u := 1 - (φ - j)) (by linarith) (by linarith)
    rw [mul_sub, mul_one, cos_pi_sub] at this
    linarith [(abs_le.1 habs).1]

/-- The middle half of a pass is inside the wiggle, where the height is the wave. -/
theorem zigPhase_pass_bounds (j : Fin (2 * R + 1))
    (h : |zigPhase R t - ((j : ℝ) + 1 / 2)| < 1 / 4) :
    ((j : ℝ) + 1 / 4 < zigPhase R t ∧ zigPhase R t < (j : ℝ) + 3 / 4) ∧
      zigPhase R t ∈ Icc (1 / 4 : ℝ) (2 * (R : ℝ) + 1 - 1 / 4) ∧
        t ∈ Ioo (1 / 50) (49 / 50 : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hj : ((j : ℕ) : ℝ) + 1 ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  push_cast at hj
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · refine (zigPhase_strictMono R).lt_iff_lt.1 ?_
    rw [zigPhase_one_div_fifty]
    linarith
  · refine (zigPhase_strictMono R).lt_iff_lt.1 ?_
    rw [zigPhase_top]
    linarith

end Canon.SlabTangle

end
