import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandlePattern
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Levels

/-!
# The rings of a necklace moved into a row

The clasped loops in the cover of degree `m` are `2 * m` graphs over the angle about the axis. An
isotopy that fixes the round circle brings all of them close to the angle one about the circle, in
a row ordered by their distances from it, where the ring of number zero travels from one end of
the row to the other round the circle and back in each turn.

## Main definitions

* `Canon.TorusNecklace.ringCurve`: graphs with given angle and depth;
* `Canon.TorusNecklace.ringPosition`, `Canon.TorusNecklace.ringDepth`: the clasped loops;
* `Canon.TorusNecklace.rowAngle`, `Canon.TorusNecklace.rowDepth`: the loops in the row;
* `Canon.TorusNecklace.rowSystem`: the motion of the round circle and the loops in the half plane.

## Main results

* `Canon.TorusNecklace.chartIsotopic_row`: the isotopy;
* `Canon.TorusNecklace.range_sweep_rowSystem`: the circles of the motion.
-/

noncomputable section

open Real Set Function
open scoped ContDiff

namespace Canon.TorusNecklace

variable {n : ℕ}

/-- Graphs over the angle `2πx`, given by the angle about the circle, in half turns, and the
depth, which is minus the logarithm of the distance in the disc. -/
def ringCurve (φ L : Fin n → ℝ → ℝ) (k : Fin n) (x : ℝ) : ℝ × ℂ :=
  (φ k x, (exp (-(L k x)) : ℝ) * Complex.exp ((2 * π * x : ℝ) * Complex.I))

theorem norm_ringCurve_snd (φ L : Fin n → ℝ → ℝ) (k : Fin n) (x : ℝ) :
    ‖(ringCurve φ L k x).2‖ = exp (-(L k x)) := by
  simp [ringCurve, Complex.norm_exp_ofReal_mul_I, abs_of_pos (exp_pos _), -Complex.ofReal_exp,
    -Complex.ofReal_mul]

/-- Graphs of positive depth which are apart at equal times are a system. -/
theorem isChartSystem_ringCurve {φ L : Fin n → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hφp : ∀ k, Periodic (φ k) 1) (hL : ∀ k, ContDiff ℝ ∞ (L k)) (hLp : ∀ k, Periodic (L k) 1)
    (hpos : ∀ k x, 0 < L k x)
    (hsep : ∀ k l x, ∀ i : ℤ, k ≠ l → L k x = L l x → φ k x - φ l x ≠ 2 * i) :
    IsChartSystem (ringCurve φ L) where
  smooth k := (hφ k).prodMk ((Complex.ofRealCLM.contDiff.comp (hL k).neg.exp).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)
  periodic k x := by simp only [ringCurve, hφp k x, hLp k x, HandleTarget.periodic_exp_two_pi]
  mem k x := ⟨by rw [norm_ringCurve_snd]; exact exp_lt_one_iff.2 (neg_lt_zero.2 (hpos k x)),
    fun h => absurd (norm_ringCurve_snd φ L k x ▸ norm_eq_zero.2 h) (exp_pos _).ne'⟩
  deriv_ne_zero k x h := by
    have hP : ContDiff ℝ ∞ (ringCurve φ L k) := (hφ k).prodMk
      ((Complex.ofRealCLM.contDiff.comp (hL k).neg.exp).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp)
    exact HandleTarget.deriv_mul_exp_ne_zero
      ((hL k).neg.exp.differentiable (by simp) x).hasDerivAt (exp_pos _).ne'
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x
        (hP.differentiable (by simp) x).hasDerivAt) (by rw [h]; simp)
  separated k l s t h1 h2 := by
    obtain ⟨he, j, rfl⟩ := HandleTarget.eq_of_mul_exp_eq (exp_pos _) (exp_pos _) h1
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h2
    have e1 : φ l (s + j) = φ l s := by simpa using (hφp l).int_mul j s
    have e2 : L l (s + j) = L l s := by simpa using (hLp l).int_mul j s
    simp only [ringCurve, e1] at hi
    rw [e2] at he
    refine ⟨by_contra fun hkl => hsep k l s i hkl (neg_injective (exp_injective he)) ?_, j, rfl⟩
    exact mul_left_cancel₀ pi_ne_zero (by linear_combination hi)

/-! ### The two shapes -/

/-- The angle which starts the turn midway between two exchanges. -/
def phase (x : ℝ) : ℝ := 2 * π * x - 3 * π / 4

/-- The parity of a number. -/
def parity (a : ℤ) : Fin 2 := if Even a then 0 else 1

/-- The level of the clasped loop with a given number, in half turns of the handle. -/
def ringPosition (a : ℤ) (x : ℝ) : ℝ :=
  a - (parity a : ℕ) + HandleTarget.lift (parity a) x

/-- The depth of the clasped loop with a given number. -/
def ringDepth (a : ℤ) (x : ℝ) : ℝ := -log (HandleTarget.modulus (parity a) x / 4)

/-- How much the loops of odd number are deeper in the row than the others, apart from one unit
for each number. -/
def exchangeShift (x : ℝ) : ℝ := -(sin (phase x) * (1 - cos (phase x) / 3))

/-- The place in the row of the loop with a given number. -/
def rowPosition (a : ℤ) (x : ℝ) : ℝ :=
  a + if Even a then -exchangeShift x / 2 else exchangeShift x / 2

/-- The share of its way that the ring of number zero has gone. -/
def tripShare (x : ℝ) : ℝ := smoothTransition ((1 - √2 * sin (phase x)) / 2)

variable (m : ℕ)

/-- The width of the window of angles of the row. -/
def rowWidth : ℝ := exp (-(100 + 50 * (2 * m + 2))) / (4 * (m + 1))

/-- The angle about the circle of a loop in the row. -/
def rowAngle (k : Fin (2 * m)) (x : ℝ) : ℝ :=
  1 + rowWidth m * (ringPosition k x - m) +
    if (k : ℕ) = 0 then tripShare x * (rowWidth m * (2 * m) - 2) else 0

/-- The depth of a loop in the row. -/
def rowDepth (k : Fin (2 * m)) (x : ℝ) : ℝ :=
  100 + 50 * (rowPosition k x +
    if (k : ℕ) = 0 then smoothTransition (2 * tripShare x - 1) * (2 * m) else 0)

variable {m}

theorem sin_two_pi_eq (x : ℝ) :
    sin (2 * π * x) = √2 / 2 * (cos (phase x) - sin (phase x)) ∧
      cos (2 * π * x) = -(√2 / 2) * (cos (phase x) + sin (phase x)) := by
  have e : 2 * π * x = phase x + (π - π / 4) := by simp only [phase]; ring
  constructor <;>
    simp only [e, sin_add, cos_add, sin_pi_sub, cos_pi_sub, sin_pi_div_four, cos_pi_div_four] <;>
    ring

theorem abs_lift_sub_le (a : ℤ) (x : ℝ) : |ringPosition a x - a| ≤ 3 / 4 := by
  have hs := abs_le.1 (abs_sin_le_one (2 * π * x))
  have hc := abs_le.1 (abs_cos_le_one (2 * π * x))
  rw [ringPosition, abs_le]
  rcases Int.even_or_odd a with h | h
  · simp [parity, h, HandleTarget.lift]; constructor <;> linarith
  · simp [parity, Int.not_even_iff_odd.2 h, HandleTarget.lift]; constructor <;> linarith

theorem abs_exchangeShift_le (x : ℝ) : |exchangeShift x| ≤ 4 / 3 := by
  have hc := abs_le.1 (abs_cos_le_one (phase x))
  rw [exchangeShift, abs_neg, abs_mul]
  calc |sin (phase x)| * |1 - cos (phase x) / 3| ≤ 1 * (4 / 3) :=
        mul_le_mul (abs_sin_le_one _) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
          zero_le_one
    _ = 4 / 3 := one_mul _

theorem abs_rowPosition_sub_le (a : ℤ) (x : ℝ) : |rowPosition a x - a| ≤ 2 / 3 := by
  have := abs_le.1 (abs_exchangeShift_le x)
  rw [rowPosition, abs_le]
  split_ifs <;> constructor <;> linarith

theorem rowWidth_pos : 0 < rowWidth m := div_pos (exp_pos _) (by positivity)

theorem rowWidth_mul_le : rowWidth m * (m + 1) ≤ 1 / 4 := by
  rw [rowWidth, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : exp (-(100 + 50 * (2 * (m : ℝ) + 2))) ≤ 1 :=
    exp_le_one_iff.2 (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]

theorem tripShare_mem (x : ℝ) : tripShare x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem tripShare_eq_zero {x : ℝ} (h : 1 ≤ √2 * sin (phase x)) : tripShare x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem tripShare_eq_one {x : ℝ} (h : √2 * sin (phase x) ≤ -1) : tripShare x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem ringDepth_pos (a : ℤ) (x : ℝ) : 0 < ringDepth a x :=
  neg_pos.2 (log_neg (div_pos (HandleTarget.modulus_pos _ _) four_pos) (by
    linarith [HandleTarget.modulus_le (parity a) x]))

theorem rowDepth_pos (k : Fin (2 * m)) (x : ℝ) : 0 < rowDepth m k x := by
  have h1 := abs_le.1 (abs_rowPosition_sub_le (k : ℤ) x)
  have h2 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  push_cast at h1
  have h3 := smoothTransition.nonneg (2 * tripShare x - 1)
  rw [rowDepth]
  split_ifs
  · nlinarith [mul_nonneg h3 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
  · linarith

/-! ### Where two loops change their order -/

/-- Two loops with equal levels have one number, or are neighbours that lie in one order of
depth in both shapes. -/
theorem depth_product_pos {a b : ℤ} {x : ℝ} (hab : a ≠ b)
    (h : ringPosition a x = ringPosition b x) :
    0 < (ringDepth a x - ringDepth b x) * (rowPosition a x - rowPosition b x) := by
  wlog hev : Even a generalizing a b
  · have ha := abs_le.1 (abs_lift_sub_le a x)
    have hb := abs_le.1 (abs_lift_sub_le b x)
    have hd : |((a - b : ℤ) : ℝ)| < 2 := by rw [abs_lt]; push_cast; constructor <;> linarith
    have hd' : |a - b| < 2 := by exact_mod_cast hd
    have hb' : Even b := by
      rw [Int.not_even_iff_odd] at hev
      obtain ⟨c, rfl⟩ := hev
      obtain ⟨h1, h2⟩ := abs_lt.1 hd'
      rcases (show b = 2 * c ∨ b = 2 * (c + 1) by omega) with rfl | rfl <;> simp
    have := this hab.symm h.symm hb'
    nlinarith
  have ha := abs_le.1 (abs_lift_sub_le a x)
  have hb := abs_le.1 (abs_lift_sub_le b x)
  have hd : |((b - a : ℤ) : ℝ)| < 2 := by rw [abs_lt]; push_cast; constructor <;> linarith
  have hd' : |b - a| < 2 := by exact_mod_cast hd
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ b = a + σ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hd'
    exact ⟨b - a, by omega, by ring⟩
  have hodd : ¬ Even (a + σ) := by
    rcases hσ with rfl | rfl <;> simp [← sub_eq_add_neg, hev, parity_simps]
  obtain ⟨e1, e2⟩ := sin_two_pi_eq x
  have hs2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  set S := sin (phase x) with hS
  set c := cos (phase x) with hc
  have hsc : S ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  simp [ringPosition, parity, hev, hodd, HandleTarget.lift, e1, e2] at h
  have hσ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσS : (σ : ℝ) * S = 2 * √2 / 3 := by
    linear_combination (2 * √2 / 3) * (σ : ℝ) * h + (2 * √2 / 3) * hσ2 -
      (σ : ℝ) * S / 2 * hs2
  have hc9 : c ^ 2 = 1 / 9 := by
    have : S ^ 2 = 8 / 9 := by
      have := congrArg (fun z : ℝ => z ^ 2) hσS
      simp only [mul_pow, hσ2, one_mul] at this
      rw [this, div_pow, mul_pow, sq, sq, hs2]
      norm_num
    linarith
  have hrow : rowPosition a x - rowPosition (a + σ) x =
      -((σ : ℝ) * (1 - 2 * √2 / 3 * (1 - c / 3))) := by
    simp only [rowPosition, hev, hodd, if_true, if_false, exchangeShift, ← hS, ← hc]
    push_cast
    linear_combination ((σ : ℝ) * (1 - c / 3)) * hσS - S * (1 - c / 3) * hσ2
  have hcos : cos (4 * π * x) = 2 * c * S := by
    rw [show 4 * π * x = 2 * (2 * π * x) by ring, cos_two_mul', e1, e2]
    linear_combination (c * S) * hs2
  have hr : 7 / 5 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hdep : ringDepth a x - ringDepth (a + σ) x =
      log (HandleTarget.modulus 1 x) - log (HandleTarget.modulus 0 x) := by
    simp only [ringDepth, parity, hev, hodd, if_true, if_false]
    rw [log_div (HandleTarget.modulus_pos _ _).ne' (by norm_num),
      log_div (HandleTarget.modulus_pos _ _).ne' (by norm_num)]
    ring
  rw [hdep, hrow]
  have hr3 : √2 < 3 / 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rcases (show c = 1 / 3 ∨ c = -(1 / 3) by
    rcases mul_self_eq_mul_self_iff.1 (show c * c = 1 / 3 * (1 / 3) by linarith) with e | e
    · exact Or.inl e
    · exact Or.inr e) with e | e <;> rcases hσ with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hσS ⊢ <;> rw [e] at hcos ⊢
  · have hS0 : 0 < S := by linarith
    have := HandleTarget.modulus_lt_of_cos_pos (x := x) (by rw [hcos]; linarith)
    refine mul_pos_of_neg_of_neg ?_ ?_
    · linarith [log_lt_log (HandleTarget.modulus_pos 1 x) this]
    · norm_num; linarith
  · have hS0 : S < 0 := by linarith
    have := HandleTarget.modulus_lt_of_cos_neg (x := x) (by rw [hcos]; linarith)
    refine mul_pos ?_ ?_
    · linarith [log_lt_log (HandleTarget.modulus_pos 0 x) this]
    · norm_num; linarith
  · have hS0 : 0 < S := by linarith
    have := HandleTarget.modulus_lt_of_cos_neg (x := x) (by rw [hcos]; linarith)
    refine mul_pos ?_ ?_
    · linarith [log_lt_log (HandleTarget.modulus_pos 0 x) this]
    · norm_num; linarith
  · have hS0 : S < 0 := by linarith
    have := HandleTarget.modulus_lt_of_cos_pos (x := x) (by rw [hcos]; linarith)
    refine mul_pos_of_neg_of_neg ?_ ?_
    · linarith [log_lt_log (HandleTarget.modulus_pos 1 x) this]
    · norm_num; linarith

theorem trip_of_le {l : ℤ} (hl : 1 ≤ l) {x : ℝ} (h : ringPosition l x ≤ ringPosition 0 x) :
    l = 1 ∧ tripShare x = 0 := by
  have h0 := abs_le.1 (abs_lift_sub_le 0 x)
  have h1 := abs_le.1 (abs_lift_sub_le l x)
  obtain rfl : l = 1 := by
    have : ((l : ℤ) : ℝ) < 2 := by push_cast at h0 ⊢; linarith
    have : l < 2 := by exact_mod_cast this
    omega
  refine ⟨rfl, tripShare_eq_zero ?_⟩
  obtain ⟨e1, e2⟩ := sin_two_pi_eq x
  simp [ringPosition, parity, HandleTarget.lift, e1, e2] at h
  linarith

theorem trip_of_ge {l : ℤ} (hl : l < 2 * (m : ℤ)) {x : ℝ}
    (h : ringPosition (2 * m) x ≤ ringPosition l x) :
    l = 2 * m - 1 ∧ tripShare x = 1 := by
  have h0 := abs_le.1 (abs_lift_sub_le (2 * m) x)
  have h1 := abs_le.1 (abs_lift_sub_le l x)
  obtain rfl : l = 2 * m - 1 := by
    have : ((2 * (m : ℤ) - 2 : ℤ) : ℝ) < l := by push_cast at h0 ⊢; linarith
    have : 2 * (m : ℤ) - 2 < l := by exact_mod_cast this
    omega
  refine ⟨rfl, tripShare_eq_one ?_⟩
  obtain ⟨e1, e2⟩ := sin_two_pi_eq x
  simp [ringPosition, parity, HandleTarget.lift, e1, e2,
    show ¬ Even (2 * (m : ℤ) - 1) by simp, -Int.not_even_iff_odd] at h
  linarith

theorem ringPosition_add_two_mul (a : ℤ) (i : ℤ) (x : ℝ) :
    ringPosition (a + 2 * i) x = ringPosition a x + 2 * i := by
  simp only [ringPosition, parity, show Even (a + 2 * i) ↔ Even a by simp [Int.even_add]]
  push_cast
  ring

theorem ringDepth_add_two_mul (a : ℤ) (i : ℤ) (x : ℝ) :
    ringDepth (a + 2 * i) x = ringDepth a x := by
  simp only [ringDepth, parity, show Even (a + 2 * i) ↔ Even a by simp [Int.even_add]]

theorem rowPosition_add_two_mul (a : ℤ) (i : ℤ) (x : ℝ) :
    rowPosition (a + 2 * i) x = rowPosition a x + 2 * i := by
  simp only [rowPosition, show Even (a + 2 * i) ↔ Even a by simp [Int.even_add]]
  push_cast
  ring

private theorem int_eq_zero {v : ℝ} {i : ℤ} (h : v = 2 * i) (h1 : -2 < v) (h2 : v < 2) : v = 0 := by
  obtain rfl : i = 0 := by
    have a : ((-1 : ℤ) : ℝ) < i := by push_cast; linarith
    have b : (i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have a' : (-1 : ℤ) < i := by exact_mod_cast a
    have b' : i < (1 : ℤ) := by exact_mod_cast b
    omega
  simpa using h

private theorem width_facts [NeZero m] {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u) / m + u * rowWidth m ∧ ((1 - u) / m + u * rowWidth m) * m ≤ 1 ∧
      (1 - u) / m + u * rowWidth m ≤ 1 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hδ := rowWidth_pos (m := m)
  have hδm := rowWidth_mul_le (m := m)
  have hσm : ((1 - u) / m + u * rowWidth m) * m = (1 - u) + u * (rowWidth m * m) := by
    field_simp
  have h0 : 0 < (1 - u) / m + u * rowWidth m := by
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using (show (0 : ℝ) < m by linarith)
    · exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith [hu.2]) (by linarith))
        (mul_pos h0 hδ)
  have h1 : ((1 - u) / m + u * rowWidth m) * m ≤ 1 := by rw [hσm]; nlinarith [hu.1]
  exact ⟨h0, h1, (le_mul_of_one_le_right h0.le hm).trans h1⟩

private theorem segment_ne {a b : ℤ} {x u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hne : a ≠ b)
    (hp : ringPosition a x = ringPosition b x) :
    (1 - u) * ringDepth a x + u * (100 + 50 * rowPosition a x) ≠
      (1 - u) * ringDepth b x + u * (100 + 50 * rowPosition b x) := fun he =>
  StrandSystem.segment_ne_zero (x := ringDepth a x - ringDepth b x)
    (y := 50 * (rowPosition a x - rowPosition b x))
    (by linarith [depth_product_pos hne hp]) hu (by linear_combination he)

/-- The ring that travels and one that does not. -/
private theorem row_separated_trip [NeZero m] {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (hk1 : 1 ≤ k) (hk2 : k < 2 * m) {x : ℝ} {i : ℤ}
    (hL : (1 - u) * ringDepth k x + u * (100 + 50 * rowPosition k x) =
      (1 - u) * ringDepth 0 x + u * (100 + 50 * (rowPosition 0 x +
        smoothTransition (2 * tripShare x - 1) * (2 * m))))
    (e : ((1 - u) / m + u * rowWidth m) * (ringPosition k x - ringPosition 0 x) +
      tripShare x * (2 - 2 * (((1 - u) / m + u * rowWidth m) * m)) = 2 * i) :
    False := by
  obtain ⟨hσ0, hσ1, hσ2⟩ := width_facts (m := m) hu
  set σ := (1 - u) / m + u * rowWidth m
  obtain ⟨hβ0, hβ1⟩ := tripShare_mem x
  have hb0 := abs_le.1 (abs_lift_sub_le 0 x)
  have hb := abs_le.1 (abs_lift_sub_le k x)
  push_cast at hb0
  set Q := ringPosition k x - ringPosition 0 x with hQ
  rcases le_or_gt Q 0 with hQ0 | hQ0
  · obtain ⟨rfl, h2⟩ := trip_of_le hk1 (show ringPosition k x ≤ ringPosition 0 x by linarith)
    rw [h2] at hL e
    rw [zero_mul, add_zero] at e
    push_cast at hb
    have hz : σ * Q = 0 := int_eq_zero e (by nlinarith)
      (by linarith [mul_nonpos_of_nonneg_of_nonpos hσ0.le hQ0])
    refine segment_ne hu (by norm_num : (1 : ℤ) ≠ 0)
      (sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hσ0.ne')) ?_
    rw [smoothTransition.zero_of_nonpos (by norm_num : 2 * (0 : ℝ) - 1 ≤ 0)] at hL
    linarith
  rcases le_or_gt (2 * (m : ℝ)) Q with hQ1 | hQ1
  · have hp : ringPosition (2 * (m : ℤ)) x = ringPosition 0 x + 2 * m := by
      simpa using ringPosition_add_two_mul 0 (m : ℤ) x
    have hr : rowPosition (2 * (m : ℤ)) x = rowPosition 0 x + 2 * m := by
      simpa using rowPosition_add_two_mul 0 (m : ℤ) x
    have hd : ringDepth (2 * (m : ℤ)) x = ringDepth 0 x := by
      simpa using ringDepth_add_two_mul 0 (m : ℤ) x
    obtain ⟨rfl, h2⟩ := trip_of_ge (m := m) hk2
      (show ringPosition (2 * (m : ℤ)) x ≤ ringPosition k x by linarith)
    rw [h2] at hL e
    push_cast at hb
    have hQ2 : Q ≤ 2 * m + 1 := by linarith
    have hz : σ * (Q - 2 * m) = 0 := int_eq_zero (i := i - 1)
      (by push_cast; linear_combination e) (by nlinarith) (by nlinarith)
    have hQm := (mul_eq_zero.1 hz).resolve_left hσ0.ne'
    refine segment_ne hu (by omega : 2 * (m : ℤ) - 1 ≠ 2 * m) (by rw [hp]; linarith) ?_
    rw [smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1)] at hL
    rw [hd, hr]
    linarith
  · have h3 : 0 < σ * Q + tripShare x * (2 - 2 * (σ * m)) :=
      add_pos_of_pos_of_nonneg (mul_pos hσ0 hQ0) (mul_nonneg hβ0 (by linarith))
    have h4 : σ * Q < σ * (2 * m) := mul_lt_mul_of_pos_left hQ1 hσ0
    have h5 : tripShare x * (2 - 2 * (σ * m)) ≤ 2 - 2 * (σ * m) :=
      mul_le_of_le_one_left (by linarith) hβ1
    linarith [int_eq_zero e (by linarith) (by linarith)]

/-- The stages between the clasped loops and the row keep the loops apart. -/
theorem row_separated [NeZero m] {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k l : Fin (2 * m)} {x : ℝ}
    {i : ℤ} (hkl : k ≠ l)
    (hL : (1 - u) * ringDepth k x + u * rowDepth m k x =
      (1 - u) * ringDepth l x + u * rowDepth m l x) :
    (1 - u) * (ringPosition k x / m) + u * rowAngle m k x -
      ((1 - u) * (ringPosition l x / m) + u * rowAngle m l x) ≠ 2 * i := by
  wlog hlk : (k : ℕ) ≠ 0 generalizing k l i
  · intro e
    rw [not_not] at hlk
    refine this (i := -i) hkl.symm hL.symm (fun hl => hkl (Fin.ext (hlk.trans hl.symm))) ?_
    push_cast
    linarith
  intro e
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hσ0, hσ1, -⟩ := width_facts (m := m) hu
  have hk := k.isLt
  have hl := l.isLt
  by_cases hl0 : (l : ℕ) = 0
  · simp only [rowAngle, rowDepth, hlk, hl0, if_true, if_false, add_zero, Nat.cast_zero] at e hL
    refine row_separated_trip hu (k := ((k : ℕ) : ℤ)) (by omega) (by omega) hL (i := i) ?_
    rw [← e]
    field_simp
    ring
  · simp only [rowAngle, rowDepth, hlk, hl0, if_false, add_zero] at e hL
    set σ := (1 - u) / (m : ℝ) + u * rowWidth m with hσ
    set D := ringPosition ((k : ℕ) : ℤ) x - ringPosition ((l : ℕ) : ℤ) x with hD
    have hv : σ * D = 2 * i := by rw [← e, hD, hσ]; ring
    have hbk := abs_le.1 (abs_lift_sub_le ((k : ℕ) : ℤ) x)
    have hbl := abs_le.1 (abs_lift_sub_le ((l : ℕ) : ℤ) x)
    have hDb : |D| < 2 * m := by
      have a1 : ((k : ℕ) : ℝ) + 2 ≤ 2 * m + (l : ℕ) := by
        exact_mod_cast (show (k : ℕ) + 2 ≤ 2 * m + l by omega)
      have a2 : ((l : ℕ) : ℝ) + 2 ≤ 2 * m + (k : ℕ) := by
        exact_mod_cast (show (l : ℕ) + 2 ≤ 2 * m + k by omega)
      rw [hD, abs_lt]
      push_cast at hbk hbl ⊢
      constructor <;> linarith
    have hσD : |σ * D| < 2 := by
      rw [abs_mul, abs_of_pos hσ0]
      nlinarith
    have hz := int_eq_zero hv (abs_lt.1 hσD).1 (abs_lt.1 hσD).2
    exact segment_ne hu (fun h => hkl (Fin.ext (by exact_mod_cast h)))
      (sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left hσ0.ne')) hL

/-! ### Smoothness -/

theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  (contDiff_const.mul contDiff_id).sub contDiff_const

theorem phase_add_one (x : ℝ) : phase (x + 1) = phase x + 2 * π := by simp only [phase]; ring

theorem contDiff_exchangeShift : ContDiff ℝ ∞ exchangeShift :=
  (contDiff_phase.sin.mul (contDiff_const.sub (contDiff_phase.cos.div_const 3))).neg

theorem periodic_exchangeShift : Periodic exchangeShift 1 := fun x => by
  simp [exchangeShift, phase_add_one]

theorem contDiff_tripShare : ContDiff ℝ ∞ tripShare :=
  smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul contDiff_phase.sin)).div_const 2)

theorem periodic_tripShare : Periodic tripShare 1 := fun x => by
  simp [tripShare, phase_add_one]

theorem contDiff_ringPosition (a : ℤ) : ContDiff ℝ ∞ (ringPosition a) :=
  contDiff_const.add (HandleTarget.contDiff_lift _)

theorem periodic_ringPosition (a : ℤ) : Periodic (ringPosition a) 1 := fun x => by
  simp only [ringPosition, HandleTarget.lift_periodic _ x]

theorem contDiff_ringDepth (a : ℤ) : ContDiff ℝ ∞ (ringDepth a) :=
  (((HandleTarget.contDiff_modulus _).div_const 4).log fun _ =>
    (div_pos (HandleTarget.modulus_pos _ _) four_pos).ne').neg

theorem periodic_ringDepth (a : ℤ) : Periodic (ringDepth a) 1 := fun x => by
  simp only [ringDepth, HandleTarget.modulus_periodic _ x]

theorem contDiff_rowAngle (k : Fin (2 * m)) : ContDiff ℝ ∞ (rowAngle m k) := by
  refine (contDiff_const.add (contDiff_const.mul
    ((contDiff_ringPosition _).sub contDiff_const))).add ?_
  split_ifs
  · exact contDiff_tripShare.mul contDiff_const
  · exact contDiff_const

theorem periodic_rowAngle (k : Fin (2 * m)) : Periodic (rowAngle m k) 1 := fun x => by
  simp only [rowAngle, periodic_ringPosition _ x, periodic_tripShare x]

theorem contDiff_rowDepth (k : Fin (2 * m)) : ContDiff ℝ ∞ (rowDepth m k) := by
  refine contDiff_const.add (contDiff_const.mul (ContDiff.add ?_ ?_))
  · refine contDiff_const.add ?_
    split_ifs
    · exact contDiff_exchangeShift.neg.div_const 2
    · exact contDiff_exchangeShift.div_const 2
  · split_ifs
    · exact (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_tripShare).sub contDiff_const)).mul contDiff_const
    · exact contDiff_const

theorem periodic_rowDepth (k : Fin (2 * m)) : Periodic (rowDepth m k) 1 := fun x => by
  simp only [rowDepth, rowPosition, periodic_exchangeShift x, periodic_tripShare x]

variable (m) [NeZero m]

/-- The clasped loops are carried into the row, the round circle onto itself. -/
theorem chartIsotopic_row :
    ChartIsotopic (ringCurve (fun k x => ringPosition (k : Fin (2 * m)) x / m)
      fun k x => ringDepth k x) (ringCurve (rowAngle m) (rowDepth m)) := by
  have h := chartIsotopic_of_family
    (fun u => ringCurve
      (fun (k : Fin (2 * m)) x => (1 - u) * (ringPosition k x / m) + u * rowAngle m k x)
      fun k x => (1 - u) * ringDepth k x + u * rowDepth m k x)
    (fun k => ?_) fun u hu => isChartSystem_ringCurve (fun k => ?_) (fun k x => ?_) (fun k => ?_)
      (fun k x => ?_) (fun k x => ?_) fun k l x i hkl e => row_separated hu hkl e
  · simpa using h
  · have := contDiff_ringPosition ((k : ℕ) : ℤ)
    have := contDiff_rowAngle k
    have := contDiff_ringDepth ((k : ℕ) : ℤ)
    have := contDiff_rowDepth k
    exact (((contDiff_const.sub contDiff_fst).mul
        (((contDiff_ringPosition _).comp contDiff_snd).div_const _)).add
      (contDiff_fst.mul ((contDiff_rowAngle k).comp contDiff_snd))).prodMk
      ((Complex.ofRealCLM.contDiff.comp ((((contDiff_const.sub contDiff_fst).mul
        ((contDiff_ringDepth _).comp contDiff_snd)).add
          (contDiff_fst.mul ((contDiff_rowDepth k).comp contDiff_snd))).neg.exp)).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const).cexp)
  · exact (contDiff_const.mul ((contDiff_ringPosition _).div_const _)).add
      (contDiff_const.mul (contDiff_rowAngle k))
  · simp only [periodic_ringPosition _ x, periodic_rowAngle k x]
  · exact (contDiff_const.mul (contDiff_ringDepth _)).add
      (contDiff_const.mul (contDiff_rowDepth k))
  · simp only [periodic_ringDepth _ x, periodic_rowDepth k x]
  · rcases hu.1.eq_or_lt with rfl | h0
    · simpa using ringDepth_pos _ x
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [hu.2]) (ringDepth_pos _ x).le) (mul_pos h0 (rowDepth_pos k x))

variable {m}

/-! ### The motion in the half plane -/

/-- The point of the half plane with the given angle about the circle and depth. -/
def halfPlanePoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (log (1 - fibreHeight (exp (-p.2) : ℝ) * cos (π * p.1)) + p.2,
    -(fibreHeight (exp (-p.2) : ℝ) * sin (π * p.1)) /
      (1 - fibreHeight (exp (-p.2) : ℝ) * cos (π * p.1)))

theorem fibreHeight_exp_lt_one {p : ℝ × ℝ} (hp : 0 < p.2) :
    fibreHeight (exp (-p.2) : ℝ) < 1 := by
  refine fibreHeight_lt_one (Complex.ofReal_ne_zero.2 (exp_pos _).ne') ?_
  rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  exact exp_lt_one_iff.2 (by linarith)

theorem halfPlane_den_pos {p : ℝ × ℝ} (hp : 0 < p.2) :
    0 < 1 - fibreHeight (exp (-p.2) : ℝ) * cos (π * p.1) := by
  nlinarith [fibreHeight_exp_lt_one hp, fibreHeight_nonneg ((exp (-p.2) : ℝ) : ℂ),
    cos_le_one (π * p.1)]

theorem sweep_halfPlanePoint {p : ℝ × ℝ} (hp : 0 < p.2) (a : ℝ) :
    StrandSystem.sweep a (halfPlanePoint p) =
      chartPoint (p.1, (exp (-p.2) : ℝ) * Complex.exp ((2 * π * a : ℝ) * Complex.I)) := by
  have hd := halfPlane_den_pos hp
  have hh : fibreHeight (((exp (-p.2) : ℝ) : ℂ) * Complex.exp ((2 * π * a : ℝ) * Complex.I)) =
      fibreHeight ((exp (-p.2) : ℝ) : ℂ) := by
    simp [fibreHeight, Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_exp, -Complex.ofReal_mul]
  rw [chartPoint_apply, StrandSystem.sweep]
  simp only [hh, halfPlanePoint]
  have e : exp (-(log (1 - fibreHeight ((exp (-p.2) : ℝ) : ℂ) * cos (π * p.1)) + p.2)) =
      (1 - fibreHeight ((exp (-p.2) : ℝ) : ℂ) * cos (π * p.1))⁻¹ * exp (-p.2) := by
    rw [neg_add, exp_add, exp_neg, exp_log hd]
  rw [e]
  ext i
  fin_cases i <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_exp,
      -Complex.ofReal_mul] <;> ring

theorem sweep_origin (t : ℝ) : StrandSystem.sweep t (0, 0) = roundCircle t := by
  simp [StrandSystem.sweep, roundCircle]

/-- The places in the half plane: the round circle first, then the loops of the row. -/
def rowPoint (m : ℕ) : Fin (2 * m + 1) → ℝ → ℝ × ℝ :=
  Fin.cons (α := fun _ => ℝ → ℝ × ℝ) (fun _ => (0, 0))
    fun k t => halfPlanePoint (rowAngle m k t, rowDepth m k t)

theorem isChartSystem_row : IsChartSystem (ringCurve (rowAngle m) (rowDepth m)) :=
  isChartSystem_ringCurve contDiff_rowAngle periodic_rowAngle contDiff_rowDepth periodic_rowDepth
    rowDepth_pos fun k l x i hkl e => by
      simpa using row_separated (u := 1) (i := i) ⟨zero_le_one, le_rfl⟩ hkl (by simpa using e)

omit [NeZero m] in
theorem sweep_rowPoint_succ (k : Fin (2 * m)) (t : ℝ) :
    StrandSystem.sweep t (rowPoint m k.succ t) =
      chartCurve (ringCurve (rowAngle m) (rowDepth m) k) t := by
  simp only [rowPoint, Fin.cons_succ]
  exact sweep_halfPlanePoint (rowDepth_pos k t) t

/-- The motion of the round circle and of the loops of the row in the half plane. -/
def rowSystem (m : ℕ) [NeZero m] : StrandSystem (2 * m + 1) where
  perm := 1
  point := rowPoint m
  contDiff p := by
    cases p using Fin.cases with
    | zero => simpa [rowPoint] using contDiff_const
    | succ k =>
      simp only [rowPoint, Fin.cons_succ]
      have hq : ContDiff ℝ ∞ fun t => (rowAngle m k t, rowDepth m k t) :=
        (contDiff_rowAngle k).prodMk (contDiff_rowDepth k)
      have hh : ContDiff ℝ ∞ fun t => fibreHeight ((exp (-(rowDepth m k t)) : ℝ) : ℂ) := by
        simp only [fibreHeight, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
        refine ((contDiff_const.sub ((contDiff_rowDepth k).neg.exp.pow 2)).sqrt fun t => ?_)
        have h1 : exp (-(rowDepth m k t)) < 1 := exp_lt_one_iff.2 (neg_lt_zero.2 (rowDepth_pos k t))
        nlinarith [exp_pos (-(rowDepth m k t))]
      have hd : ContDiff ℝ ∞ fun t =>
          1 - fibreHeight ((exp (-(rowDepth m k t)) : ℝ) : ℂ) * cos (π * rowAngle m k t) :=
        contDiff_const.sub (hh.mul (contDiff_const.mul (contDiff_rowAngle k)).cos)
      exact ((hd.log fun t => (halfPlane_den_pos (p := (_, _)) (rowDepth_pos k t)).ne').add
          (contDiff_rowDepth k)).prodMk
        ((hh.mul (contDiff_const.mul (contDiff_rowAngle k)).sin).neg.div hd
          fun t => (halfPlane_den_pos (p := (_, _)) (rowDepth_pos k t)).ne')
  point_add_one p t := by
    cases p using Fin.cases <;> simp [rowPoint, periodic_rowAngle _ t, periodic_rowDepth _ t]
  injective t := by
    intro p q h
    have hs := congrArg (StrandSystem.sweep t) h
    obtain ⟨L, e, he⟩ := (isChartSystem_row (m := m)).exists_link
    have hc : ∀ p, L.curve (e p) t = StrandSystem.sweep t (rowPoint m p t) := fun p => by
      rw [he]
      cases p using Fin.cases with
      | zero => simpa [rowPoint] using (sweep_origin t).symm
      | succ k => simp [sweep_rowPoint_succ]
    exact e.injective (L.eq_imp _ _ t t (by rw [hc, hc]; exact hs)).1

/-- The circles of the motion are the round circle and the loops of the row. -/
theorem range_sweep_rowSystem (p : Fin (2 * m + 1)) :
    (range fun t => StrandSystem.sweep t ((rowSystem m).point p t)) =
      Fin.cons (α := fun _ => Set (EuclideanSpace ℝ (Fin 3))) (range roundCircle)
        (fun k => range (chartCurve (ringCurve (rowAngle m) (rowDepth m) k))) p := by
  cases p using Fin.cases with
  | zero => simp [rowSystem, rowPoint, sweep_origin]
  | succ k =>
    simp only [Fin.cons_succ]
    exact congrArg range (funext fun t => sweep_rowPoint_succ k t)

end Canon.TorusNecklace

end
