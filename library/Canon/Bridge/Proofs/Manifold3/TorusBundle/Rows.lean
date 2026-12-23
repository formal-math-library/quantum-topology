import Canon.Bridge.Proofs.Manifold3.TorusBundle.Motion
import Mathlib.Analysis.Complex.ExponentialBounds
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands

/-!
# The order of the loops of the row

Loops of the row far enough apart in the row have the same order in their distances from the
axis, two loops at one distance are in height as in angle, and the ring that travels passes the
round circle once below and once above it and the other loops above them.

## Main definitions

* `Canon.TorusNecklace.rowStrand`: the point of a loop that does not travel;
* `Canon.TorusNecklace.neighbourSine`: the sine which decides the order of two neighbours.

## Main results

* `Canon.TorusNecklace.snd_lt_of_fst_eq`: at one distance the heights are ordered as the angles;
* `Canon.TorusNecklace.exists_eq_add_one_of_rowStrand_fst_eq`: only neighbours meet in distance;
* `Canon.TorusNecklace.trip_snd_pos`, `Canon.TorusNecklace.trip_snd_lt`: the ring that travels.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.TorusNecklace

/-! ### The half plane -/

theorem fibreHeight_exp_pos {L : ℝ} (hL : 0 < L) : 0 < fibreHeight ((exp (-L) : ℝ) : ℂ) :=
  fibreHeight_pos (by
    rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.2 (by linarith))

theorem sq_fibreHeight_exp {L : ℝ} (hL : 0 < L) :
    fibreHeight ((exp (-L) : ℝ) : ℂ) ^ 2 = 1 - exp (-L) ^ 2 := by
  have h : exp (-L) < 1 := exp_lt_one_iff.2 (by linarith)
  rw [fibreHeight, Complex.norm_real, norm_of_nonneg (exp_pos _).le,
    sq_sqrt (by nlinarith [exp_pos (-L)])]

theorem halfPlanePoint_fst_le {p : ℝ × ℝ} (hp : 0 < p.2) : (halfPlanePoint p).1 < p.2 + 1 := by
  have hd := halfPlane_den_pos hp
  have h0 := fibreHeight_nonneg ((exp (-p.2) : ℝ) : ℂ)
  have h1 := fibreHeight_exp_lt_one hp
  have h2 := neg_one_le_cos (π * p.1)
  have : log (1 - fibreHeight ((exp (-p.2) : ℝ) : ℂ) * cos (π * p.1)) ≤ log 2 :=
    log_le_log hd (by nlinarith)
  show log _ + p.2 < _
  linarith [log_two_lt_d9]

theorem halfPlanePoint_add_two (φ L : ℝ) (i : ℤ) :
    halfPlanePoint (φ + 2 * i, L) = halfPlanePoint (φ, L) := by
  have e : π * (φ + 2 * i) = π * φ + i * (2 * π) := by ring
  simp only [halfPlanePoint, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Near the angle zero a loop that is not too deep is inside the axis's half of the plane. -/
theorem halfPlanePoint_fst_neg {φ L : ℝ} (hL : 1 ≤ L) (hφ : 8 * |φ| ≤ exp (-L)) :
    (halfPlanePoint (φ, L)).1 < 0 := by
  have hd := halfPlane_den_pos (p := (φ, L)) (by show (0 : ℝ) < L; linarith)
  have hM := exp_pos (-L)
  have hM1 : exp (-L) ≤ 1 / 2 := by
    calc exp (-L) ≤ exp (-1) := exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := exp_neg_one_lt_half.le
  have hh := sq_fibreHeight_exp (show 0 < L by linarith)
  have hh0 := fibreHeight_nonneg ((exp (-L) : ℝ) : ℂ)
  set M := exp (-L)
  set h := fibreHeight ((M : ℝ) : ℂ)
  have hcos := one_sub_sq_div_two_le_cos (x := π * φ)
  have hv : (π * φ) ^ 2 ≤ M ^ 2 / 4 := by
    have : |π * φ| ≤ M / 2 := by
      rw [abs_mul, abs_of_pos pi_pos]
      nlinarith [abs_nonneg φ, pi_lt_d2]
    nlinarith [sq_abs (π * φ), abs_nonneg (π * φ)]
  have hlo : 1 - M ^ 2 ≤ h := by nlinarith
  have hlt : 1 - h * cos (π * φ) < M := by
    have h1 : (1 - M ^ 2) * (1 - M ^ 2 / 8) ≤ h * cos (π * φ) :=
      (mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) - M ^ 2 / 8 ≤ cos (π * φ))
        (by nlinarith : (0 : ℝ) ≤ 1 - M ^ 2)).trans
        (mul_le_mul_of_nonneg_right hlo (by nlinarith))
    nlinarith
  show log (1 - h * cos (π * φ)) + L < 0
  have := log_lt_log hd hlt
  rw [log_exp] at this
  linarith

private theorem height_identity {h h' D D' a b : ℝ} (hD : D ≠ 0) (hD' : D' ≠ 0)
    (eD : D = 1 - h * cos a) (eD' : D' = 1 - h' * cos b)
    (hR : (1 - h ^ 2) / D ^ 2 = (1 - h' ^ 2) / D' ^ 2) :
    2 * (h * h' / (D * D') * sin (b - a)) =
      (-(h' * sin b) / D' - -(h * sin a) / D) *
        (1 - (1 - h ^ 2) / D ^ 2 + -(h * sin a) / D * (-(h' * sin b) / D')) := by
  have eY : ∀ h D a : ℝ, D ≠ 0 → D = 1 - h * cos a → 2 * (h * cos a / D) =
      (1 - h ^ 2) / D ^ 2 - 1 + (h * sin a / D) ^ 2 := fun h D a hD e => by
    field_simp
    rw [e]
    linear_combination (-(h ^ 2)) * sin_sq_add_cos_sq a
  have ea := eY h D a hD eD
  have eb := eY h' D' b hD' eD'
  rw [sin_sub]
  linear_combination (h' * sin b / D') * ea - (h * sin a / D) * eb + (h * sin a / D) * hR

/-- Of two points at one distance from the axis, beside the circle, the one of larger angle is the
higher one. -/
theorem snd_lt_of_fst_eq {p q : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2)
    (he : (halfPlanePoint p).1 = (halfPlanePoint q).1) (hpos : 0 < (halfPlanePoint p).1)
    (hp' : p.1 ∈ Ioo (1 / 2 : ℝ) 2) (hlt : p.1 < q.1) (hq' : q.1 < 2) :
    (halfPlanePoint p).2 < (halfPlanePoint q).2 := by
  have hpp := fibreHeight_exp_pos hp
  have hqq := fibreHeight_exp_pos hq
  have sp := sq_fibreHeight_exp hp
  have sq' := sq_fibreHeight_exp hq
  have dp := halfPlane_den_pos hp
  have dq := halfPlane_den_pos hq
  simp only [halfPlanePoint] at he hpos ⊢
  set h := fibreHeight ((exp (-p.2) : ℝ) : ℂ)
  set h' := fibreHeight ((exp (-q.2) : ℝ) : ℂ)
  set D := 1 - h * cos (π * p.1) with hD
  set D' := 1 - h' * cos (π * q.1) with hD'
  have hsgn : ∀ v : ℝ, v ∈ Ioo (0 : ℝ) 2 →
      (v ≤ 1 → 0 ≤ sin (π * v)) ∧ (1 < v → sin (π * v) < 0) := fun v hv => by
    refine ⟨fun h1 => sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hv.1, pi_pos])
      (by nlinarith [pi_pos]), fun h1 => ?_⟩
    have : 0 < sin (π * v - π) := sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos])
      (by nlinarith [hv.2, pi_pos])
    rw [sin_sub_pi] at this
    linarith
  obtain ⟨sp1, sp2⟩ := hsgn p.1 ⟨by linarith [hp'.1], hp'.2⟩
  obtain ⟨sq1, sq2⟩ := hsgn q.1 ⟨by linarith [hp'.1], hq'⟩
  have zero_le : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 ≤ c → -(a * c) / b ≤ 0 := fun ha hb hc =>
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) hb.le
  have pos : ∀ {a b c : ℝ}, 0 < a → 0 < b → c < 0 → 0 < -(a * c) / b := fun ha hb hc =>
    div_pos (by nlinarith) hb
  by_cases hmid : p.1 ≤ 1 ∧ 1 < q.1
  · exact (zero_le hpp dp (sp1 hmid.1)).trans_lt (pos hqq dq (sq2 hmid.2))
  have hexp : ∀ L E : ℝ, 0 < E → exp (-(log E + L)) = exp (-L) / E := fun L E hE => by
    rw [neg_add, exp_add, exp_neg, exp_log hE]; ring
  have hR : exp (-p.2) / D = exp (-q.2) / D' := by rw [← hexp _ _ dp, ← hexp _ _ dq, he]
  have hR1 : exp (-p.2) / D < 1 := by rw [← hexp _ _ dp, exp_lt_one_iff]; linarith
  have hR0 : 0 < exp (-p.2) / D := div_pos (exp_pos _) dp
  have e2 : (1 - h ^ 2) / D ^ 2 = (exp (-p.2) / D) ^ 2 := by rw [sp, div_pow]; ring
  have e2' : (1 - h' ^ 2) / D' ^ 2 = (exp (-q.2) / D') ^ 2 := by rw [sq', div_pow]; ring
  have key := height_identity dp.ne' dq.ne' hD hD' (by rw [e2, e2', hR])
  have hzz : 0 ≤ -(h * sin (π * p.1)) / D * (-(h' * sin (π * q.1)) / D') := by
    rcases le_or_gt p.1 1 with a | a
    · have b : q.1 ≤ 1 := not_lt.1 fun b => hmid ⟨a, b⟩
      exact mul_nonneg_of_nonpos_of_nonpos (zero_le hpp dp (sp1 a)) (zero_le hqq dq (sq1 b))
    · exact (mul_pos (pos hpp dp (sp2 a)) (pos hqq dq (sq2 (a.trans hlt)))).le
  have hs : 0 < sin (π * q.1 - π * p.1) := by
    refine sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) ?_
    have : q.1 - p.1 < 1 := by
      rcases le_or_gt p.1 1 with a | a
      · have b : q.1 ≤ 1 := not_lt.1 fun b => hmid ⟨a, b⟩
        linarith [hp'.1]
      · linarith
    nlinarith [pi_pos]
  have hpos' : 0 < 2 * (h * h' / (D * D') * sin (π * q.1 - π * p.1)) := by positivity
  rw [key] at hpos'
  exact sub_pos.1 (pos_of_mul_pos_left hpos' (by rw [e2]; nlinarith))

/-! ### Neighbours -/

/-- The sine which decides the order of the loop of number `a` and the next. -/
def neighbourSine (a : ℤ) (x : ℝ) : ℝ := if Even a then sin (phase x) else -sin (phase x)

theorem sq_neighbourSine_add (a : ℤ) (x : ℝ) :
    neighbourSine a x ^ 2 + cos (phase x) ^ 2 = 1 := by
  unfold neighbourSine; split_ifs <;> linarith [sin_sq_add_cos_sq (phase x)]

theorem rowPosition_add_one_sub (a : ℤ) (x : ℝ) :
    rowPosition (a + 1) x - rowPosition a x =
      1 - neighbourSine a x * (1 - cos (phase x) / 3) := by
  rcases Int.even_or_odd a with h | h
  · simp [rowPosition, neighbourSine, exchangeShift, h, show ¬ Even (a + 1) by simp [parity_simps, h],
      -Int.not_even_iff_odd]
    ring
  · simp [rowPosition, neighbourSine, exchangeShift, Int.not_even_iff_odd.2 h, h, parity_simps]
    ring

theorem ringPosition_add_one_sub (a : ℤ) (x : ℝ) :
    ringPosition (a + 1) x - ringPosition a x = 1 - 3 * √2 / 4 * neighbourSine a x := by
  obtain ⟨e1, e2⟩ := sin_two_pi_eq x
  rcases Int.even_or_odd a with h | h
  · simp [ringPosition, parity, neighbourSine, HandleTarget.lift, h, e1, e2,
      show ¬ Even (a + 1) by simp [parity_simps, h], -Int.not_even_iff_odd]
    ring
  · simp [ringPosition, parity, neighbourSine, HandleTarget.lift, Int.not_even_iff_odd.2 h, h, e1,
      e2, parity_simps]
    ring

theorem sqrt_two_bounds : (1414 / 1000 : ℝ) < √2 ∧ √2 < 1415 / 1000 :=
  ⟨(lt_sqrt (by norm_num)).2 (by norm_num), (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Away from an exchange neighbours keep their order in the row and in angle. -/
theorem neighbour_apart {a : ℤ} {x : ℝ} (h : neighbourSine a x ≤ √2 / 2) :
    1 / 50 < rowPosition (a + 1) x - rowPosition a x ∧
      0 < ringPosition (a + 1) x - ringPosition a x := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  have hc := abs_le.1 (abs_cos_le_one (phase x))
  rw [rowPosition_add_one_sub, ringPosition_add_one_sub]
  constructor
  · rcases le_or_gt (neighbourSine a x) 0 with h0 | h0 <;> nlinarith
  · rcases le_or_gt (neighbourSine a x) 0 with h0 | h0 <;>
      nlinarith [mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Early in an exchange neighbours meet in the row only after they have met in angle. -/
theorem neighbour_early {a : ℤ} {x : ℝ} (hs : 0 ≤ neighbourSine a x)
    (hc : -(383 / 1000) ≤ cos (phase x))
    (h : |rowPosition (a + 1) x - rowPosition a x| ≤ 1 / 50) :
    ringPosition (a + 1) x - ringPosition a x < 0 := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  rw [rowPosition_add_one_sub] at h
  rw [ringPosition_add_one_sub]
  obtain ⟨h3, h4⟩ := abs_le.1 h
  have hq := sq_neighbourSine_add a x
  set T := neighbourSine a x
  set c := cos (phase x)
  have hT : 943 / 1000 < T := by
    by_contra hT
    rw [not_lt] at hT
    rcases le_or_gt c (-(1 / 3)) with e | e
    · have : 9237 / 10000 ≤ T := by nlinarith
      nlinarith
    rcases le_or_gt (1 / 3) c with e' | e'
    · nlinarith
    · have : 8 / 9 < T ^ 2 := by nlinarith
      have : T ^ 2 ≤ (943 / 1000) ^ 2 := pow_le_pow_left₀ hs hT 2
      nlinarith
  nlinarith

/-- Late in an exchange neighbours have met in angle again. -/
theorem neighbour_late {a : ℤ} {x : ℝ} (h : neighbourSine a x ≤ 37 / 40) :
    0 < ringPosition (a + 1) x - ringPosition a x := by
  obtain ⟨h1, h2⟩ := sqrt_two_bounds
  rw [ringPosition_add_one_sub]
  rcases le_or_gt (neighbourSine a x) 0 with h0 | h0 <;> nlinarith

/-- In the middle of an exchange neighbours have changed their order in the row. -/
theorem neighbour_swapped {a : ℤ} {x : ℝ} (hs : 923 / 1000 ≤ neighbourSine a x)
    (hc : cos (phase x) ≤ -(38 / 100)) :
    rowPosition (a + 1) x - rowPosition a x < -(1 / 50) := by
  rw [rowPosition_add_one_sub]
  nlinarith

theorem two_thirds_le_rowPosition_sub {a b : ℤ} (h : a + 2 ≤ b) (x : ℝ) :
    2 / 3 ≤ rowPosition b x - rowPosition a x := by
  have ha := abs_le.1 (abs_rowPosition_sub_le a x)
  have hb := abs_le.1 (abs_rowPosition_sub_le b x)
  have h' : (a : ℝ) + 2 ≤ b := by exact_mod_cast h
  linarith

/-! ### Loops that do not travel -/

variable (m : ℕ)

/-- The point of the loop with the given number when it stays in the window. -/
def rowStrand (a : ℤ) (x : ℝ) : ℝ × ℝ :=
  halfPlanePoint (1 + rowWidth m * (ringPosition a x - m), 100 + 50 * rowPosition a x)

variable {m}

theorem window_mem {a : ℤ} (ha : a ∈ Icc (0 : ℤ) (2 * m)) (x : ℝ) :
    1 + rowWidth m * (ringPosition a x - m) ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  have h := abs_le.1 (abs_lift_sub_le a x)
  have hδ := rowWidth_pos (m := m)
  have hδm := rowWidth_mul_le (m := m)
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast ha.1
  have a1 : (a : ℝ) ≤ 2 * m := by exact_mod_cast ha.2
  constructor
  · have : rowWidth m * (-((m : ℝ) + 1)) ≤ rowWidth m * (ringPosition a x - m) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith
  · have : rowWidth m * (ringPosition a x - m) ≤ rowWidth m * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    linarith

theorem depth_pos {a : ℤ} (ha : 0 ≤ a) (x : ℝ) : 50 < 100 + 50 * rowPosition a x := by
  have h := abs_le.1 (abs_rowPosition_sub_le a x)
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  linarith

theorem rowStrand_fst_mem {a : ℤ} (ha : a ∈ Icc (0 : ℤ) (2 * m)) (x : ℝ) :
    100 + 50 * rowPosition a x ≤ (rowStrand m a x).1 ∧
      (rowStrand m a x).1 < 100 + 50 * rowPosition a x + 1 := by
  have hL : 0 < 100 + 50 * rowPosition a x := by linarith [depth_pos ha.1 x]
  refine ⟨?_, halfPlanePoint_fst_le (p := (_, _)) hL⟩
  obtain ⟨h1, h2⟩ := window_mem ha x
  have hcos : cos (π * (1 + rowWidth m * (ringPosition a x - m))) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  show _ ≤ log _ + _
  linarith [log_nonneg (show 1 ≤ 1 - fibreHeight ((exp (-(100 + 50 * rowPosition a x)) : ℝ) : ℂ) *
    cos (π * (1 + rowWidth m * (ringPosition a x - m))) by
      nlinarith [fibreHeight_nonneg ((exp (-(100 + 50 * rowPosition a x)) : ℝ) : ℂ)])]

theorem rowStrand_fst_pos {a : ℤ} (ha : a ∈ Icc (0 : ℤ) (2 * m)) (x : ℝ) :
    0 < (rowStrand m a x).1 := by
  linarith [(rowStrand_fst_mem ha x).1, depth_pos ha.1 x]

/-- Loops apart in the row are ordered so in their distances. -/
theorem rowStrand_fst_lt {a b : ℤ} (ha : a ∈ Icc (0 : ℤ) (2 * m)) (hb : b ∈ Icc (0 : ℤ) (2 * m))
    {x : ℝ} (h : 1 / 50 < rowPosition b x - rowPosition a x) :
    (rowStrand m a x).1 < (rowStrand m b x).1 := by
  linarith [(rowStrand_fst_mem ha x).2, (rowStrand_fst_mem hb x).1]

/-- Loops at one distance are neighbours that are about to change their places. -/
theorem exists_eq_add_one_of_rowStrand_fst_eq {a b : ℤ} (ha : a ∈ Icc (0 : ℤ) (2 * m))
    (hb : b ∈ Icc (0 : ℤ) (2 * m)) (hab : a < b) {x : ℝ}
    (h : (rowStrand m a x).1 = (rowStrand m b x).1) :
    b = a + 1 ∧ √2 / 2 < neighbourSine a x ∧
      |rowPosition b x - rowPosition a x| ≤ 1 / 50 := by
  have h1 : ¬ 1 / 50 < rowPosition b x - rowPosition a x :=
    fun hlt => (rowStrand_fst_lt ha hb hlt).ne h
  have h2 : ¬ 1 / 50 < rowPosition a x - rowPosition b x :=
    fun hlt => (rowStrand_fst_lt hb ha hlt).ne h.symm
  obtain rfl : b = a + 1 := by
    by_contra hne
    exact h1 (by linarith [two_thirds_le_rowPosition_sub (show a + 2 ≤ b by omega) x])
  exact ⟨rfl, not_le.1 fun hle => h1 (neighbour_apart hle).1,
    abs_le.2 ⟨by linarith [not_lt.1 h2], not_lt.1 h1⟩⟩

/-- Loops at one distance are in height as in angle. -/
theorem rowStrand_snd_lt {a b : ℤ} (ha : a ∈ Icc (0 : ℤ) (2 * m)) (hb : b ∈ Icc (0 : ℤ) (2 * m))
    {x : ℝ} (h : (rowStrand m a x).1 = (rowStrand m b x).1)
    (hlt : ringPosition a x < ringPosition b x) :
    (rowStrand m a x).2 < (rowStrand m b x).2 := by
  obtain ⟨h1, h2⟩ := window_mem ha x
  obtain ⟨-, h4⟩ := window_mem hb x
  exact snd_lt_of_fst_eq (by linarith [depth_pos ha.1 x]) (by linarith [depth_pos hb.1 x]) h
    (rowStrand_fst_pos ha x) ⟨by show (1 / 2 : ℝ) < _; linarith, by show _ < (2 : ℝ); linarith⟩
    (add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) rowWidth_pos) 1)
    (by show _ < (2 : ℝ); linarith)

/-! ### The ring that travels -/

theorem rowPoint_succ (k : Fin (2 * m)) (x : ℝ) :
    rowPoint m k.succ x = halfPlanePoint (rowAngle m k x, rowDepth m k x) := by
  simp [rowPoint]

theorem rowPoint_of_ne_zero (k : Fin (2 * m)) (hk : (k : ℕ) ≠ 0) (x : ℝ) :
    rowPoint m k.succ x = rowStrand m (k : ℕ) x := by
  simp [rowPoint_succ, rowAngle, rowDepth, hk, rowStrand]

variable [NeZero m]

/-- The place of the ring that travels. -/
def tripPoint (m : ℕ) [NeZero m] (x : ℝ) : ℝ × ℝ :=
  rowPoint m (Fin.succ ⟨0, by have := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩) x

theorem tripPoint_eq (x : ℝ) :
    tripPoint m x = halfPlanePoint
      (1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2),
        100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m))) := by
  rw [tripPoint, rowPoint_succ]
  simp [rowAngle, rowDepth]

theorem tripPoint_of_share_zero {x : ℝ} (h : tripShare x = 0) :
    tripPoint m x = rowStrand m 0 x := by
  simp [tripPoint_eq, h, rowStrand, smoothTransition.zero_of_nonpos]

theorem tripPoint_of_share_one {x : ℝ} (h : tripShare x = 1) :
    tripPoint m x = rowStrand m (2 * (m : ℤ)) x := by
  have e1 := ringPosition_add_two_mul 0 (m : ℤ) x
  have e2 := rowPosition_add_two_mul 0 (m : ℤ) x
  rw [zero_add] at e1 e2
  rw [tripPoint_eq, h, rowStrand, e1, e2,
    smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1), one_mul, one_mul]
  rw [show 1 + rowWidth m * (ringPosition 0 x + 2 * ((m : ℤ) : ℝ) - (m : ℝ)) =
    1 + rowWidth m * (ringPosition 0 x - m) + (rowWidth m * (2 * m) - 2) + 2 * ((1 : ℤ) : ℝ) by
      push_cast; ring, halfPlanePoint_add_two]
  push_cast
  rfl

theorem tripShare_le_half {x : ℝ} (h : 0 ≤ sin (phase x)) : tripShare x ≤ 1 / 2 :=
  (smoothTransition.monotone (by nlinarith [sqrt_nonneg 2])).trans_eq smoothTransition_half

theorem half_le_tripShare {x : ℝ} (h : sin (phase x) ≤ 0) : 1 / 2 ≤ tripShare x :=
  smoothTransition_half.symm.trans_le (smoothTransition.monotone (by nlinarith [sqrt_nonneg 2]))

theorem tripShare_of_sin_zero {x : ℝ} (h : sin (phase x) = 0) : tripShare x = 1 / 2 :=
  le_antisymm (tripShare_le_half h.ge) (half_le_tripShare h.le)

private theorem trip_bounds (x : ℝ) :
    |ringPosition 0 x| ≤ 3 / 4 ∧
      (1 : ℝ) ≤ 100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m)) ∧
      8 * rowWidth m ≤
        exp (-(100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m)))) := by
  have h := abs_lift_sub_le 0 x
  have h' := abs_le.1 (abs_rowPosition_sub_le 0 x)
  simp only [Int.cast_zero, sub_zero] at h h'
  have h0 := smoothTransition.nonneg (2 * tripShare x - 1)
  have h1 := smoothTransition.le_one (2 * tripShare x - 1)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨h, by nlinarith, ?_⟩
  rw [rowWidth, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc 8 * exp (-(100 + 50 * (2 * (m : ℝ) + 2)))
      ≤ 8 * exp (-(100 + 50 * (rowPosition 0 x +
        smoothTransition (2 * tripShare x - 1) * (2 * m)))) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (by norm_num)
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-- Half way the ring that travels is beyond the circle. -/
theorem tripPoint_fst_neg {x : ℝ} (h : tripShare x = 1 / 2) : (tripPoint m x).1 < 0 := by
  obtain ⟨h0, hL, hW⟩ := trip_bounds (m := m) x
  rw [tripPoint_eq]
  refine halfPlanePoint_fst_neg hL ?_
  rw [h] at hW ⊢
  rw [show 1 + rowWidth m * (ringPosition 0 x - m) + 1 / 2 * (rowWidth m * (2 * m) - 2) =
    rowWidth m * ringPosition 0 x by ring, abs_mul, abs_of_pos rowWidth_pos]
  nlinarith [rowWidth_pos (m := m)]

/-- On its way out the ring passes the circle below it. -/
theorem trip_snd_neg {x : ℝ} (hβ : tripShare x ≤ 1 / 2) (he : (tripPoint m x).1 = 0) :
    (tripPoint m x).2 < 0 := by
  obtain ⟨h0, hL, hW⟩ := trip_bounds (m := m) x
  have hδ := rowWidth_pos (m := m)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hδm := rowWidth_mul_le (m := m)
  obtain ⟨hb0, -⟩ := tripShare_mem x
  obtain ⟨h01, h02⟩ := abs_le.1 h0
  rw [tripPoint_eq] at he ⊢
  set L := 100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m))
  set φ := 1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2)
    with hφ
  have e : φ = (1 - 2 * tripShare x) * (1 - rowWidth m * m) + rowWidth m * ringPosition 0 x := by
    rw [hφ]; ring
  have hA : 0 ≤ (1 - 2 * tripShare x) * (1 - rowWidth m * m) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hA1 : (1 - 2 * tripShare x) * (1 - rowWidth m * m) ≤ 1 - rowWidth m * m :=
    mul_le_of_le_one_left (by nlinarith) (by linarith)
  have hlow : rowWidth m * -(3 / 4) ≤ rowWidth m * ringPosition 0 x :=
    mul_le_mul_of_nonneg_left h01 hδ.le
  have hup : rowWidth m * ringPosition 0 x ≤ rowWidth m * (3 / 4) :=
    mul_le_mul_of_nonneg_left h02 hδ.le
  have hφ0 : 0 < φ := by
    by_contra hn
    rw [not_lt] at hn
    refine (halfPlanePoint_fst_neg hL (show 8 * |φ| ≤ exp (-L) from ?_)).ne he
    rw [abs_of_nonpos hn]
    linarith
  have hφ1 : φ < 1 := by nlinarith
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hφ0) (by nlinarith [pi_pos])
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 (mul_pos (fibreHeight_exp_pos (by linarith)) hs))
    (halfPlane_den_pos (p := (φ, L)) (by show (0 : ℝ) < L; linarith))

/-- On its way home the angle of the ring is between one and two. -/
private theorem trip_angle {x : ℝ} (hβ : 1 / 2 ≤ tripShare x) :
    1 < 1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2) + 2 ∧
      (0 ≤ (tripPoint m x).1 →
        1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2) + 2 <
          2) := by
  obtain ⟨h0, hL, hW⟩ := trip_bounds (m := m) x
  have hδ := rowWidth_pos (m := m)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hδm := rowWidth_mul_le (m := m)
  obtain ⟨-, hb1⟩ := tripShare_mem x
  obtain ⟨h01, h02⟩ := abs_le.1 h0
  rw [tripPoint_eq]
  set L := 100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m))
  set φ := 1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2)
    with hφ
  have e : φ + 2 = 1 + rowWidth m * (ringPosition 0 x + m) +
      2 * (1 - tripShare x) * (1 - rowWidth m * m) := by rw [hφ]; ring
  have h1 : 0 ≤ 2 * (1 - tripShare x) * (1 - rowWidth m * m) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 2 * (1 - tripShare x) * (1 - rowWidth m * m) ≤ 1 - rowWidth m * m :=
    mul_le_of_le_one_left (by nlinarith) (by linarith)
  refine ⟨by nlinarith, fun hx => not_le.1 fun hn => ?_⟩
  refine absurd hx (not_le.2 (halfPlanePoint_fst_neg hL ?_))
  rw [abs_of_nonneg (by linarith)]
  nlinarith

/-- On its way home the ring passes the circle above it. -/
theorem trip_snd_pos {x : ℝ} (hβ : 1 / 2 ≤ tripShare x) (he : (tripPoint m x).1 = 0) :
    0 < (tripPoint m x).2 := by
  obtain ⟨-, hL, -⟩ := trip_bounds (m := m) x
  obtain ⟨h1, h2⟩ := trip_angle (m := m) hβ
  have h2 := h2 he.ge
  rw [tripPoint_eq]
  set φ := 1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2)
  set L := 100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m))
  rw [← halfPlanePoint_add_two φ L 1, Int.cast_one, mul_one]
  have hs : sin (π * (φ + 2)) < 0 := by
    have : 0 < sin (π * (φ + 2) - π) :=
      sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [sin_sub_pi] at this
    linarith
  exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg (fibreHeight_exp_pos (by linarith)) hs))
    (halfPlane_den_pos (p := (φ + 2, L)) (by show (0 : ℝ) < L; linarith))

/-- On its way out the ring stays inside the loops it will pass. -/
theorem trip_fst_lt {x : ℝ} (hs : sin (phase x) ≤ √2 / 2) (hs' : 0 ≤ sin (phase x)) {l : ℤ}
    (hl : 1 ≤ l) (hl' : l ≤ 2 * m) : (tripPoint m x).1 < (rowStrand m l x).1 := by
  have h1 := (rowStrand_fst_mem (m := m) ⟨by omega, hl'⟩ x).1
  obtain ⟨-, hL, -⟩ := trip_bounds (m := m) x
  rw [tripPoint_eq] at *
  have h2 : rowPosition 0 x + 1 / 50 < rowPosition l x := by
    rcases eq_or_lt_of_le hl with rfl | hlt
    · have := (neighbour_apart (a := 0) (x := x) (by simpa [neighbourSine] using hs)).1
      rw [zero_add] at this
      linarith
    · linarith [two_thirds_le_rowPosition_sub (show (0 : ℤ) + 2 ≤ l by omega) x]
  rw [smoothTransition.zero_of_nonpos (by linarith [tripShare_le_half hs']), zero_mul,
    add_zero] at hL ⊢
  refine (halfPlanePoint_fst_le (p := (_, _)) (by show (0 : ℝ) < _; linarith)).trans_le ?_
  show _ + 1 ≤ _
  linarith

/-- On its way home the ring passes the loops above them. -/
theorem trip_snd_lt {x : ℝ} (hs : -(√2 / 2) ≤ sin (phase x)) (hs' : sin (phase x) ≤ 0) {l : ℤ}
    (hl : 1 ≤ l) (hl' : l ≤ 2 * m - 1) (he : (rowStrand m l x).1 = (tripPoint m x).1) :
    (rowStrand m l x).2 < (tripPoint m x).2 := by
  have hβ := half_le_tripShare hs'
  obtain ⟨-, hb1⟩ := tripShare_mem x
  obtain ⟨h0, hL, -⟩ := trip_bounds (m := m) x
  obtain ⟨h1, h2⟩ := trip_angle (m := m) hβ
  have hpos := rowStrand_fst_pos (m := m) (a := l) ⟨by omega, by omega⟩ x
  have h2 := h2 (he ▸ hpos.le)
  obtain ⟨w1, w2⟩ := window_mem (m := m) (a := l) ⟨by omega, by omega⟩ x
  have hlt : ringPosition l x < ringPosition 0 x + 2 * m := by
    have e1 := ringPosition_add_two_mul 0 (m : ℤ) x
    rw [zero_add, Int.cast_natCast] at e1
    rcases eq_or_lt_of_le hl' with rfl | hlt
    · have := (neighbour_apart (a := 2 * (m : ℤ) - 1) (x := x) (by
        simp [neighbourSine, show ¬ Even (2 * (m : ℤ) - 1) by simp, -Int.not_even_iff_odd]
        linarith)).2
      rw [sub_add_cancel, e1] at this
      linarith
    · have b := abs_le.1 (abs_lift_sub_le l x)
      obtain ⟨h01, -⟩ := abs_le.1 h0
      have : (l : ℝ) + 2 ≤ 2 * m := by exact_mod_cast (show l + 2 ≤ 2 * (m : ℤ) by omega)
      linarith
  rw [tripPoint_eq] at he ⊢
  set φ := 1 + rowWidth m * (ringPosition 0 x - m) + tripShare x * (rowWidth m * (2 * m) - 2)
    with hφ
  set L := 100 + 50 * (rowPosition 0 x + smoothTransition (2 * tripShare x - 1) * (2 * m))
  have hlt' : 1 + rowWidth m * (ringPosition l x - m) < φ + 2 := by
    have hδm := rowWidth_mul_le (m := m)
    have hδ := rowWidth_pos (m := m)
    have e : φ + 2 = 1 + rowWidth m * (ringPosition 0 x + 2 * m - m) +
        2 * (1 - tripShare x) * (1 - rowWidth m * m) := by rw [hφ]; ring
    have : 0 ≤ 2 * (1 - tripShare x) * (1 - rowWidth m * m) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  rw [← halfPlanePoint_add_two φ L 1, Int.cast_one, mul_one] at he ⊢
  exact snd_lt_of_fst_eq (by linarith [depth_pos (show (0 : ℤ) ≤ l by omega) x])
    (show 0 < ((φ + 2, L) : ℝ × ℝ).2 by show (0 : ℝ) < L; linarith) he hpos
    ⟨by show (1 / 2 : ℝ) < _; linarith, by show _ < (2 : ℝ); linarith⟩ hlt' h2

end Canon.TorusNecklace

end
