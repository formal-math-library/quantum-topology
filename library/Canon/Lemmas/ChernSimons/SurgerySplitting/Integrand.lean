/-
The summand of a Seifert surgery sum as a function of one coordinate and on shifted contours.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Canon.Lemmas.ChernSimons.SurgerySplitting.PairRatio
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The summand on shifted contours

For `s = H = ± 1` the lines of direction `ω = exp (-iπ s / 4)` are the level sets of
`z ↦ Re z + s Im z`.  As a function of one coordinate the summand is meromorphic, analytic off the
walls and quasi-periodic of period `L = l P`; on a product of such lines that meet no wall it is
absolutely integrable.

## Main results

* `ChernSimons.SurgerySplitting.analyticAt_summand_update`
* `ChernSimons.SurgerySplitting.summand_update_add_period`
* `ChernSimons.SurgerySplitting.integrable_summand_line`
-/

noncomputable section

open Complex Filter Finset MeasureTheory
open scoped Real Topology

namespace ChernSimons.SurgerySplitting

variable {n N K : ℕ}

/-- The direction `exp (-iπ s / 4)` of the contour. -/
def dualLine (s : ℤ) : ℂ :=
  exp (-(π * I * (s : ℂ)) / 4)

/-- The real point in which the line of direction `dualLine s` through `z` meets the real axis. -/
def lineCoord (s : ℤ) (z : ℂ) : ℝ :=
  z.re + s * z.im

variable {s : ℤ}

/-- The direction in coordinates. -/
theorem dualLine_eq (hs : s = 1 ∨ s = -1) :
    dualLine s = ((√2 / 2 : ℝ) : ℂ) * (1 - I * s) := by
  rw [dualLine, show -(π * I * (s : ℂ)) / 4 = ((-(π / 4 * s) : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rcases hs with rfl | rfl <;>
    simp [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_neg, Real.sin_neg] <;> ring

/-- The imaginary part of the direction does not vanish. -/
theorem dualLine_im_ne_zero (hs : s = 1 ∨ s = -1) : (dualLine s).im ≠ 0 := by
  rw [dualLine_eq hs]
  rcases hs with rfl | rfl <;> simp

/-- The direction squares to `-is`. -/
theorem sq_dualLine (hs : s = 1 ∨ s = -1) : dualLine s ^ 2 = -(I * s) := by
  rw [dualLine, ← exp_nat_mul]
  rcases hs with rfl | rfl
  · rw [show ((2 : ℕ) : ℂ) * (-(π * I * ((1 : ℤ) : ℂ)) / 4) = -(π : ℂ) / 2 * I by push_cast; ring,
      exp_neg_pi_div_two_mul_I]
    simp
  · rw [show ((2 : ℕ) : ℂ) * (-(π * I * ((-1 : ℤ) : ℂ)) / 4) = (π : ℂ) / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
    simp

/-- Along a line the coordinate is constant. -/
theorem lineCoord_add_mul (hs : s = 1 ∨ s = -1) (z : ℂ) (v : ℝ) :
    lineCoord s (z + dualLine s * v) = lineCoord s z := by
  rw [dualLine_eq hs]
  rcases hs with rfl | rfl <;> simp [lineCoord] <;> ring

/-- The coordinate is additive. -/
theorem lineCoord_add (s : ℤ) (z w : ℂ) : lineCoord s (z + w) = lineCoord s z + lineCoord s w := by
  simp [lineCoord]; ring

/-- The coordinate of a difference. -/
theorem lineCoord_sub (s : ℤ) (z w : ℂ) : lineCoord s (z - w) = lineCoord s z - lineCoord s w := by
  simp [lineCoord]; ring

/-- The coordinate of a real point is the point. -/
theorem lineCoord_ofReal (s : ℤ) (b : ℝ) : lineCoord s (b : ℂ) = b := by simp [lineCoord]

/-- A point is its coordinate plus a multiple of the direction. -/
theorem exists_eq_lineCoord_add (hs : s = 1 ∨ s = -1) (z : ℂ) :
    ∃ v : ℝ, z = (lineCoord s z : ℂ) + dualLine s * v := by
  refine ⟨-(s : ℝ) * √2 * z.im, ?_⟩
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt two_pos.le
  rw [dualLine_eq hs]
  apply Complex.ext
  · rcases hs with rfl | rfl <;> simp [lineCoord]
    · linear_combination (z.im / 2) * h2
    · linear_combination -(z.im / 2) * h2
  · rcases hs with rfl | rfl <;> simp [lineCoord]
    · linear_combination -(z.im / 2) * h2
    · linear_combination -(z.im / 2) * h2

/-- A real number that is a multiple of `l` only as a multiple of `l P`. -/
def SeparatedCoord (l : ℕ) (p : Fin n → ℕ) (b : ℝ) : Prop :=
  ∀ t : ℤ, b = (l : ℝ) * t → ((∏ m, p m : ℕ) : ℤ) ∣ t

/-- A separated coordinate puts the point off the poles. -/
theorem SeparatedCoord.offPoles {l : ℕ} {p : Fin n → ℕ} {z : ℂ}
    (h : SeparatedCoord l p (lineCoord s z)) : OffPoles l p z := fun t ht => h t <| by
  rw [ht, show (l : ℂ) * t = (((l : ℝ) * t : ℝ) : ℂ) by push_cast; rfl, lineCoord_ofReal]

/-- The Gaussian and the pair factors of the summand. -/
theorem summand_eq (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (x : Fin N → ℂ) :
    seifertSurgerySummand k p q x =
      exp (-(π * I * (seifertH p q : ℂ) * ∑ i, x i ^ 2) /
          (((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ))) *
        ∏ i, ∏ j ∈ Ioi i, pairRatio (k + N) p K (x i - x j) := by
  simp only [seifertSurgerySummand, pairRatio, show (n : ℤ) - 2 = (K : ℤ) by omega, zpow_natCast]

/-- In each coordinate the summand is meromorphic. -/
theorem meromorphicAt_summand_update (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (x : Fin N → ℂ) (j : Fin N) (z : ℂ) :
    MeromorphicAt (fun w => seifertSurgerySummand k p q (Function.update x j w)) z := by
  have hu : ∀ i, AnalyticAt ℂ (fun w => Function.update x j w i) z := fun i => by
    rcases eq_or_ne i j with rfl | h
    · simp only [Function.update_self]
      exact analyticAt_id
    · simpa only [Function.update_of_ne h] using analyticAt_const
  simp only [summand_eq hn]
  refine MeromorphicAt.mul ?_ (MeromorphicAt.fun_prod fun i _ =>
    MeromorphicAt.fun_prod fun i' _ => ?_)
  · exact (analyticAt_cexp.fun_comp (((analyticAt_const.mul (Finset.analyticAt_fun_sum _
      fun i _ => (hu i).pow 2)).neg).div_const)).meromorphicAt
  · exact (meromorphicAt_pairRatio _ _ _ _).comp_analyticAt ((hu i).sub (hu i'))

/-- In each coordinate the summand is analytic off the walls through the other coordinates. -/
theorem analyticAt_summand_update (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (x : Fin N → ℂ) (j : Fin N) {z : ℂ}
    (hz : ∀ i, i ≠ j → OffPoles (k + N) p (z - x i)) :
    AnalyticAt ℂ (fun w => seifertSurgerySummand k p q (Function.update x j w)) z := by
  have hu : ∀ i, AnalyticAt ℂ (fun w => Function.update x j w i) z := fun i => by
    rcases eq_or_ne i j with rfl | h
    · simp only [Function.update_self]
      exact analyticAt_id
    · simpa only [Function.update_of_ne h] using analyticAt_const
  simp only [summand_eq hn]
  refine AnalyticAt.mul ?_ (Finset.analyticAt_fun_prod _ fun i _ =>
    Finset.analyticAt_fun_prod _ fun i' hi' => ?_)
  · exact analyticAt_cexp.fun_comp (((analyticAt_const.mul (Finset.analyticAt_fun_sum _
      fun i _ => (hu i).pow 2)).neg).div_const)
  have hne : i ≠ i' := (ne_of_lt (mem_Ioi.1 hi'))
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self, Function.update_of_ne hne.symm]
    exact (analyticAt_pairRatio (by simp [hn]) hl hp (hz i' hne.symm)).fun_comp_of_eq
      (analyticAt_id.sub analyticAt_const) rfl
  by_cases hij' : i' = j
  · subst hij'
    simp only [Function.update_self, Function.update_of_ne hne]
    exact (analyticAt_pairRatio (by simp [hn]) hl hp (hz i hne).neg).fun_comp_of_eq
      (analyticAt_const.sub analyticAt_id) (by simp)
  simp only [Function.update_of_ne hij, Function.update_of_ne hij']
  exact analyticAt_const

/-- Each coordinate occurs in `N - 1` pairs. -/
theorem sum_pairs_containing (j : Fin N) :
    ∑ i : Fin N, ((Ioi i).filter fun i' => i = j ∨ i' = j).card = N - 1 := by
  have hif : ∀ i : Fin N, ((Ioi i).filter fun i' => i = j ∨ i' = j).card =
      (if i = j then (Ioi j).card else 0) + if i < j then 1 else 0 := fun i => by
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp only [h, false_or, if_false, zero_add]
      rw [filter_eq', apply_ite Finset.card, card_singleton, card_empty]
      simp only [mem_Ioi]
  rw [sum_congr rfl fun i _ => hif i, sum_add_distrib, sum_ite_eq', if_pos (mem_univ j),
    sum_boole, show (univ.filter fun i => i < j) = Iio j by ext; simp]
  simp only [Fin.card_Ioi, Fin.card_Iio, Nat.cast_id]
  omega

/-- The summand has period `L` in each coordinate up to `exp (-2πi s (z - d / 2))`, for a shift
`d` of the right parity. -/
theorem summand_update_add_period (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1) {d : ℤ}
    (hd : Even ((((k + N) * ∏ m, p m : ℕ) : ℤ) + d +
      ((N - 1 : ℕ) : ℤ) * (((∑ m, (∏ m', p m') / p m) + n * ∏ m, p m : ℕ) : ℤ)))
    (x : Fin N → ℂ) (j : Fin N) (z : ℂ) :
    seifertSurgerySummand k p q
        (Function.update x j (z + (((k + N) * ∏ m, p m : ℕ) : ℂ))) =
      exp (-(2 * π * I * (seifertH p q : ℂ) * (z - (d : ℂ) / 2))) *
        seifertSurgerySummand k p q (Function.update x j z) := by
  set P := ∏ m, p m with hP
  set L : ℂ := (((k + N) * P : ℕ) : ℂ) with hL
  have hLne : L ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero hl (hP ▸ prod_ne_zero_iff.2 fun m _ => hp m))
  set ε : ℂ := (-1) ^ ((∑ m, P / p m) + K * P) with hε
  have hLl : ((k + N : ℕ) : ℂ) * (P : ℂ) = L := by rw [hL, Nat.cast_mul]
  have hflip : ∀ y : ℂ, pairRatio (k + N) p K (y + L) = ε * pairRatio (k + N) p K y ∧
      pairRatio (k + N) p K (y - L) = ε * pairRatio (k + N) p K y := fun y => by
    have hone : ∀ t : ℤ, t = 1 ∨ t = -1 →
        pairRatio (k + N) p K (y + t * L) = ε * pairRatio (k + N) p K y := fun t ht => by
      have hp1 : ∀ a : ℕ, (-1 : ℂ) ^ (t * (a : ℤ)) = (-1) ^ a := fun a => by
        rcases ht with rfl | rfl
        · rw [one_mul, zpow_natCast]
        · rw [neg_one_mul, zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
      have h := pairRatio_add_int_mul_period (p := p) (K := K) hl hp y t
      rw [← hP, hLl] at h
      rw [h, hε]
      simp only [hp1]
      rw [prod_pow_eq_pow_sum, div_eq_mul_inv, ← inv_pow, ← inv_pow, inv_neg_one, ← pow_mul,
        mul_comm P K, ← pow_add]
    exact ⟨by simpa using hone 1 (Or.inl rfl), by simpa [sub_eq_add_neg] using hone (-1) (Or.inr rfl)⟩
  simp only [summand_eq hn, ← hP, hLl]
  have hpair : ∀ i, ∀ i' ∈ Ioi i,
      pairRatio (k + N) p K (Function.update x j (z + L) i - Function.update x j (z + L) i') =
        (if i = j ∨ i' = j then ε else 1) *
          pairRatio (k + N) p K (Function.update x j z i - Function.update x j z i') := by
    intro i i' hi'
    have hne : i ≠ i' := ne_of_lt (mem_Ioi.1 hi')
    by_cases hij : i = j
    · subst hij
      rw [if_pos (Or.inl rfl)]
      simp only [Function.update_self, Function.update_of_ne hne.symm]
      rw [add_sub_right_comm, (hflip _).1]
    by_cases hij' : i' = j
    · subst hij'
      rw [if_pos (Or.inr rfl)]
      simp only [Function.update_self, Function.update_of_ne hne]
      rw [← sub_sub, (hflip _).2]
    rw [if_neg (by tauto), one_mul]
    simp only [Function.update_of_ne hij, Function.update_of_ne hij']
  rw [prod_congr rfl fun i _ => prod_congr rfl (hpair i)]
  simp only [prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const,
    prod_pow_eq_pow_sum, sum_pairs_containing]
  rw [← mul_assoc, ← mul_assoc (exp _) (exp _)]
  congr 1
  rw [← exp_add]
  obtain ⟨t, ht⟩ := hd
  have hεexp : ε ^ (N - 1) = exp (((((N - 1) * ((∑ m, P / p m) + K * P) : ℕ)) : ℂ) * (π * I)) := by
    rw [exp_nat_mul, exp_pi_mul_I, hε, ← pow_mul, mul_comm (N - 1)]
  rw [hεexp, ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ?_
  have hupd : ∀ w : ℂ, ∑ i, Function.update x j w i ^ 2 =
      w ^ 2 + ∑ i ∈ univ.erase j, x i ^ 2 := fun w => by
    rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])
  simp only [hupd]
  have hLe : L = ((k : ℂ) + N) * P := by rw [hL]; push_cast; ring
  generalize (∑ m, P / p m) = S at ht ⊢
  rcases hs with h | h <;> rw [h]
  · refine ⟨-((d : ℤ)) + t - (((k + N) * P : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ) * (P : ℤ), ?_⟩
    have htc := congrArg (Int.cast (R := ℂ)) ht
    subst hn
    push_cast at htc ⊢
    rw [← hLe] at htc
    field_simp
    linear_combination L * htc - 2 * L * hLe
  · refine ⟨t - ((N - 1 : ℕ) : ℤ) * (P : ℤ), ?_⟩
    have htc := congrArg (Int.cast (R := ℂ)) ht
    subst hn
    push_cast at htc ⊢
    rw [← hLe] at htc
    field_simp
    linear_combination L * htc

/-- The Gaussian of one coordinate on a line. -/
theorem norm_gaussian_line_le {L : ℕ} (hs : s = 1 ∨ s = -1) (z : ℂ) (v : ℝ) :
    ‖exp (-(π * I * (s : ℂ) * (z + dualLine s * v) ^ 2) / (L : ℂ))‖ ≤
      Real.exp (-(π / L) * v ^ 2 + 2 * π / L * ‖z‖ * |v| + π / L * ‖z‖ ^ 2) := by
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hI : (I * (s : ℂ)) ^ 2 = -1 := by rcases hs with rfl | rfl <;> simp [I_sq]
  have hω : ‖dualLine s‖ = 1 := by
    rw [dualLine, norm_exp]
    simp
  have e : -(π * I * (s : ℂ) * (z + dualLine s * v) ^ 2) / (L : ℂ) =
      ((-(π / L) * v ^ 2 : ℝ) : ℂ) + ((π / L : ℝ) : ℂ) *
        (-(I * (s : ℂ)) * (z ^ 2 + 2 * z * dualLine s * v)) := by
    push_cast
    linear_combination (-(π : ℂ) * I * (s : ℂ) * (v : ℂ) ^ 2 / L) * sq_dualLine hs +
      ((π : ℂ) * (v : ℂ) ^ 2 / L) * hI
  rw [e, add_re, ofReal_re, re_ofReal_mul, add_assoc]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (re_le_norm _) (by positivity)).trans ?_)
  have hIs : ‖-(I * (s : ℂ))‖ = 1 := by rcases hs with rfl | rfl <;> simp
  rw [norm_mul, hIs, one_mul]
  calc π / L * ‖z ^ 2 + 2 * z * dualLine s * v‖
      ≤ π / L * (‖z‖ ^ 2 + 2 * ‖z‖ * |v|) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (by positivity)
        simp [hω, norm_pow]
    _ = _ := by ring

/-- **Absolute convergence on shifted contours.**  Let the coordinates picked by `e` run over
lines through the corresponding entries of `x₀`; if no line meets a pole of the summand, the
summand is absolutely integrable. -/
theorem integrable_summand_line {M : ℕ} (hn : n = K + 2) (k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hl : k + N ≠ 0) (hp : ∀ m, p m ≠ 0) (hs : seifertH p q = 1 ∨ seifertH p q = -1)
    (x₀ : Fin N → ℂ) {e : Fin M → Fin N} (he : Function.Injective e)
    (hx : ∀ a, ∀ i, i ≠ e a →
      SeparatedCoord (k + N) p (lineCoord (seifertH p q) (x₀ (e a) - x₀ i))) :
    Integrable fun u : Fin M → ℝ => seifertSurgerySummand k p q
      fun i => x₀ i + dualLine (seifertH p q) * ((Function.extend e u 0 i : ℝ) : ℂ) := by
  set s := seifertH p q with hsdef
  set W : (Fin M → ℝ) → Fin N → ℝ := fun u => Function.extend e u 0 with hW
  have hcard : K + 2 = Fintype.card (Fin n) := by simp [hn]
  have hWin : ∀ u a, W u (e a) = u a := fun u a => he.extend_apply _ _ a
  have hWout : ∀ u i, (¬ ∃ a, e a = i) → W u i = 0 := fun u i hi =>
    Function.extend_apply' _ _ _ hi
  have hWle : ∀ u i, |W u i| ≤ ∑ a, |u a| := fun u i => by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      rw [hWin]
      exact single_le_sum (f := fun a => |u a|) (fun a _ => abs_nonneg _) (mem_univ a)
    · rw [hWout u i hi, abs_zero]
      exact sum_nonneg fun a _ => abs_nonneg _
  have hsq : ∀ u, ∑ i, W u i ^ 2 = ∑ a, u a ^ 2 := fun u => by
    rw [← sum_subset (subset_univ (univ.map ⟨e, he⟩)) fun i _ hi => by
      rw [hWout u i (by simpa using hi)]; ring, sum_map]
    simp [hWin]
  have hdiff : ∀ u i i', x₀ i + dualLine s * (W u i : ℂ) - (x₀ i' + dualLine s * (W u i' : ℂ)) =
      x₀ i - x₀ i' + dualLine s * ((W u i - W u i' : ℝ) : ℂ) := fun u i i' => by
    push_cast; ring
  have hoff : ∀ i i', i ≠ i' → ((∃ a, e a = i) ∨ ∃ a, e a = i') →
      ∀ v : ℝ, OffPoles (k + N) p (x₀ i - x₀ i' + dualLine s * v) := by
    rintro i i' hne (⟨a, rfl⟩ | ⟨a, rfl⟩) v
    · refine SeparatedCoord.offPoles (s := s) ?_
      rw [lineCoord_add_mul hs]
      exact hx a i' hne.symm
    · have h : OffPoles (k + N) p (x₀ (e a) - x₀ i + dualLine s * ((-v : ℝ) : ℂ)) := by
        refine SeparatedCoord.offPoles (s := s) ?_
        rw [lineCoord_add_mul hs]
        exact hx a i hne
      have := h.neg
      rwa [show -(x₀ (e a) - x₀ i + dualLine s * ((-v : ℝ) : ℂ)) =
        x₀ i - x₀ (e a) + dualLine s * v by push_cast; ring] at this
  have hWcont : ∀ i, Continuous fun u => W u i := fun i => by
    by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      simpa only [hWin] using continuous_apply a
    · simp only [hWout _ i hi]
      exact continuous_const
  have hpair : ∀ i, ∀ i' ∈ Ioi i,
      Continuous (fun u => pairRatio (k + N) p K
        (x₀ i + dualLine s * (W u i : ℂ) - (x₀ i' + dualLine s * (W u i' : ℂ)))) ∧
      ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ u, ‖pairRatio (k + N) p K
        (x₀ i + dualLine s * (W u i : ℂ) - (x₀ i' + dualLine s * (W u i' : ℂ)))‖ ≤
          C * Real.exp (c * ∑ a, |u a|) := by
    intro i i' hi'
    simp only [hdiff]
    by_cases h : (∃ a, e a = i) ∨ ∃ a, e a = i'
    · have ho := hoff i i' (ne_of_lt (mem_Ioi.1 hi')) h
      refine ⟨continuous_iff_continuousAt.2 fun u => ContinuousAt.comp
        (f := fun u => x₀ i - x₀ i' + dualLine s * ((W u i - W u i' : ℝ) : ℂ))
        (analyticAt_pairRatio hcard hl hp (ho _)).continuousAt
        (by have := hWcont i; have := hWcont i'; fun_prop), ?_⟩
      obtain ⟨C, c, hC, hc, hb⟩ :=
        exists_norm_pairRatio_line_le hcard hl hp (dualLine_im_ne_zero hs) ho
      refine ⟨C, c * 2, hC, by positivity, fun u => (hb _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)⟩
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hc
      linarith [hWle u i, hWle u i']
    · rw [not_or] at h
      simp only [hWout _ i h.1, hWout _ i' h.2, sub_zero, ofReal_zero, mul_zero, add_zero]
      exact ⟨continuous_const, ‖pairRatio (k + N) p K (x₀ i - x₀ i')‖, 0, norm_nonneg _, le_rfl,
        fun u => by simp⟩
  choose! C c hC hc hb using fun i i' hi' => (hpair i i' hi').2
  set L := (k + N) * ∏ m, p m with hL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero
    (mul_ne_zero hl (prod_ne_zero_iff.2 fun m _ => hp m)))
  set A : ℝ := (∑ i, ∑ i' ∈ Ioi i, c i i') + ∑ i, 2 * π / L * ‖x₀ i‖ with hA
  set B : ℝ := (∏ i, ∏ i' ∈ Ioi i, C i i') * ∏ i, Real.exp (π / L * ‖x₀ i‖ ^ 2) with hB
  have hg : Integrable fun u : Fin M → ℝ =>
      B * ∏ a, (Real.exp (-(π / L) * u a ^ 2) * Real.exp (A * |u a|)) :=
    (Integrable.fintype_prod fun _ =>
      RotatedContour.integrable_gaussian_mul_exp_abs (by positivity) A).const_mul B
  simp only [summand_eq hn]
  refine hg.mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun u => ?_)
  · refine Continuous.mul (Continuous.cexp ?_)
      (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun i' hi' => (hpair i i' hi').1)
    have : ∀ i, Continuous fun u => Function.extend e u 0 i := hWcont
    fun_prop
  rw [norm_mul, show (((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ)) = (L : ℂ) by rw [hL, Nat.cast_mul],
    mul_sum, ← sum_neg_distrib, sum_div, exp_sum, norm_prod, norm_prod]
  simp only [norm_prod]
  refine (mul_le_mul (prod_le_prod (fun i _ => norm_nonneg _) fun i _ =>
      norm_gaussian_line_le hs (x₀ i) (W u i))
    (prod_le_prod (fun i _ => prod_nonneg fun i' _ => norm_nonneg _) fun i _ =>
      prod_le_prod (fun i' _ => norm_nonneg _) fun i' hi' => hb i i' hi' u)
    (prod_nonneg fun i _ => prod_nonneg fun i' _ => norm_nonneg _)
    (prod_nonneg fun i _ => Real.exp_nonneg _)).trans ?_
  simp only [Real.exp_add, prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← sum_mul, hsq, hB]
  have hle : ∑ i, 2 * π / L * ‖x₀ i‖ * |W u i| + (∑ i, ∑ i' ∈ Ioi i, c i i') * ∑ a, |u a| ≤
      A * ∑ a, |u a| := by
    rw [hA, add_mul, add_comm, sum_mul (s := univ) (f := fun i => 2 * π / L * ‖x₀ i‖)]
    exact add_le_add le_rfl (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hWle u i) (by positivity))
  have hCnn : 0 ≤ ∏ i, ∏ i' ∈ Ioi i, C i i' :=
    prod_nonneg fun i _ => prod_nonneg fun i' hi' => hC i i' hi'
  calc _ = (∏ i, ∏ i' ∈ Ioi i, C i i') * Real.exp (π / L * ∑ i, ‖x₀ i‖ ^ 2) *
        (Real.exp (-(π / L) * ∑ a, u a ^ 2) *
          Real.exp (∑ i, 2 * π / L * ‖x₀ i‖ * |W u i| +
            (∑ i, ∑ i' ∈ Ioi i, c i i') * ∑ a, |u a|)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle)
          (Real.exp_nonneg _)) (mul_nonneg hCnn (Real.exp_nonneg _))

end ChernSimons.SurgerySplitting

end
