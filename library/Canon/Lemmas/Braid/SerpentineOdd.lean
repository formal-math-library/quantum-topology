import Canon.Braid.Box
import Canon.Braid.Geometric
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCurves

/-!
# A planar closed curve through an odd number of vertical segments

For `n ≥ 1` an explicit knot in the plane of the picture that contains the `2 * n + 1` vertical
segments over the points `0, …, 2 * n`, between the heights `0` and `1`: it runs down the
segment over `0`, below the box to the segment over `1`, up this segment, above the box to the
segment over `2`, and so on; after the last segment it dips under all the others, comes up
along the vertical line over `-1`, and turns back to the top of the first segment. It is a knot
in short-circuit position for the empty word on `2 * n + 1` strands.

The curve is `u ↦ (X u, 0, Z u)` with period `2 * n + 2` in `u`. The first coordinate `X` is a
staircase function: it stays at the integer `j` for `u` between `j + 1 / 4` and `j + 3 / 4`, and
moves to the next position while `u` is within `1 / 4` of the integer `j + 1`. The height is
`1 / 2 + cos (π u)`, lowered during the move from the last segment to the line over `-1`.

## Main definitions

* `Braid.OddSerpentine.X`, `Braid.OddSerpentine.Z`: the two coordinates.
* `Braid.OddSerpentine.planar n hn`: the knot.

## Main statements

* `Braid.OddSerpentine.planar_carrier_inter_braidBox`: the knot meets the box of the braids on
  `2 * n + 1` strands exactly in the geometric braid of the empty word.
* `Braid.OddSerpentine.planar_arc_top`, `Braid.OddSerpentine.planar_arc_bottom`,
  `Braid.OddSerpentine.planar_arc_back`: how it runs outside the box.
* `Braid.OddSerpentine.planar_not_runs_of_top_even`: it does not run outside the box from the top
  of a segment with an even number, down which it goes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Braid

namespace OddSerpentine

open Real

variable (n : ℕ)

/-! ### The three staircases -/

/-- The positions of the first coordinate, with period `2 * n + 2`: the `q`-th position is `q` for
`q = 0, …, 2 * n`, and the last one is `-1`. -/
def pos (q : ℤ) : ℝ :=
  if q % (2 * n + 2) = 2 * n + 1 then -1 else ((q % (2 * n + 2) : ℤ) : ℝ)

/-- The sequence of period `2 * n + 2` that is `1` at `2 * n + 1` and `0` elsewhere. -/
def up (q : ℤ) : ℝ := if q % (2 * n + 2) = 2 * n + 1 then 1 else 0

/-- The sequence of period `2 * n + 2` that is `1` at `2 * n` and `0` elsewhere. -/
def down (q : ℤ) : ℝ := if q % (2 * n + 2) = 2 * n then 1 else 0

theorem pos_add (q : ℤ) : pos n (q + (2 * n + 2 : ℤ)) = pos n q := by
  simp only [pos, Int.add_emod_right]

theorem up_add (q : ℤ) : up n (q + (2 * n + 2 : ℤ)) = up n q := by
  simp only [up, Int.add_emod_right]

theorem down_add (q : ℤ) : down n (q + (2 * n + 2 : ℤ)) = down n q := by
  simp only [down, Int.add_emod_right]

theorem emod_natCast {r : ℕ} (hr : r < 2 * n + 2) : ((r : ℤ)) % (2 * n + 2) = r :=
  Int.emod_eq_of_lt (by positivity) (by omega)

theorem pos_natCast {r : ℕ} (hr : r ≤ 2 * n) : pos n (r : ℤ) = r := by
  rw [pos, emod_natCast n (by omega), if_neg (by omega)]
  simp

theorem pos_back : pos n ((2 * n + 1 : ℕ) : ℤ) = -1 := by
  rw [pos, emod_natCast n (by omega), if_pos (by omega)]

theorem up_natCast {r : ℕ} (hr : r ≤ 2 * n) : up n (r : ℤ) = 0 := by
  rw [up, emod_natCast n (by omega), if_neg (by omega)]

theorem up_back : up n ((2 * n + 1 : ℕ) : ℤ) = 1 := by
  rw [up, emod_natCast n (by omega), if_pos (by omega)]

theorem down_natCast {r : ℕ} (hr : r < 2 * n + 2) (hne : r ≠ 2 * n) : down n (r : ℤ) = 0 := by
  rw [down, emod_natCast n hr, if_neg (by omega)]

theorem down_last : down n ((2 * n : ℕ) : ℤ) = 1 := by
  rw [down, emod_natCast n (by omega), if_pos (by omega)]

/-- On the stretch from `q + 1 / 4` to `q + 7 / 4` a staircase function of `2 * u - 1 / 2` is
given by one formula. -/
theorem stair_stage (s : ℤ → ℝ) (q : ℤ) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    stair s (2 * ((q : ℝ) + v) - 1 / 2) =
      s q + (s (q + 1) - s q) * smoothTransition (2 * v - 3 / 2) := by
  rw [stair_eq s (q := q) (by linarith) (by linarith),
    show 2 * ((q : ℝ) + v) - 1 / 2 - 2 * q - 1 = 2 * v - 3 / 2 by ring]

/-! ### The two coordinates -/

/-- The first coordinate of the curve. -/
def X (u : ℝ) : ℝ := stair (pos n) (2 * u - 1 / 2)

/-- The height of the curve. -/
def Z (u : ℝ) : ℝ :=
  1 / 2 + cos (π * u) -
    (2 * n + 1) ^ 2 * (stair (up n) (2 * u - 1 / 2) * stair (down n) (2 * u - 1 / 2))

theorem contDiff_X : ContDiff ℝ ∞ (X n) :=
  (contDiff_stair _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_Z : ContDiff ℝ ∞ (Z n) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => 2 * u - 1 / 2 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact (contDiff_const.add (contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
    (contDiff_const.mul (((contDiff_stair _).comp h).mul ((contDiff_stair _).comp h)))

theorem X_add (u : ℝ) : X n (u + (2 * n + 2)) = X n u := by
  have h := stair_add (pos n) (p := 2 * n + 2) (pos_add n) (2 * u - 1 / 2)
  rw [X, X, ← h]
  congr 1
  push_cast
  ring

theorem Z_add (u : ℝ) : Z n (u + (2 * n + 2)) = Z n u := by
  have h1 := stair_add (up n) (p := 2 * n + 2) (up_add n) (2 * u - 1 / 2)
  have h2 := stair_add (down n) (p := 2 * n + 2) (down_add n) (2 * u - 1 / 2)
  have e : 2 * (u + (2 * (n : ℝ) + 2)) - 1 / 2 = 2 * u - 1 / 2 + 2 * ((2 * n + 2 : ℤ) : ℝ) := by
    push_cast
    ring
  have hc : cos (π * (u + (2 * n + 2))) = cos (π * u) := by
    have := cos_add_nat_mul_two_pi (π * u) (n + 1)
    rw [← this]
    congr 1
    push_cast
    ring
  rw [Z, Z, e, h1, h2, hc]

theorem X_add_int_mul (u : ℝ) (m : ℤ) : X n (u + m * (2 * n + 2)) = X n u :=
  (show Function.Periodic (X n) (2 * n + 2) from X_add n).int_mul m u

theorem Z_add_int_mul (u : ℝ) (m : ℤ) : Z n (u + m * (2 * n + 2)) = Z n u :=
  (show Function.Periodic (Z n) (2 * n + 2) from Z_add n).int_mul m u

/-! ### The transition between two positions -/

/-- The share of the move to the next position that is done at the time `v` after an integer:
`0` until `3 / 4`, and `1` from `5 / 4` on. -/
def T (v : ℝ) : ℝ := smoothTransition (2 * v - 3 / 2)

theorem T_nonneg (v : ℝ) : 0 ≤ T v := smoothTransition.nonneg _

theorem T_le_one (v : ℝ) : T v ≤ 1 := smoothTransition.le_one _

theorem T_of_le {v : ℝ} (h : v ≤ 3 / 4) : T v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem T_pos {v : ℝ} (h : 3 / 4 < v) : 0 < T v := smoothTransition.pos_of_pos (by linarith)

theorem T_lt_one {v : ℝ} (h : v < 5 / 4) : T v < 1 := by
  rcases le_or_gt v (3 / 4) with h' | h'
  · rw [T_of_le h']
    norm_num
  · have := smoothTransition_lt_of_lt (x := 2 * v - 3 / 2) (y := 1) (by linarith) le_rfl
      (by linarith)
    rwa [smoothTransition.one] at this

/-- Two times before `5 / 4` with the same share are the same, unless both are at most `3 / 4`. -/
theorem T_eq_imp {v v' : ℝ} (hv : v < 5 / 4) (hv' : v' < 5 / 4) (h : T v = T v') :
    (v ≤ 3 / 4 ∧ v' ≤ 3 / 4) ∨ v = v' := by
  rcases le_or_gt v (3 / 4) with h1 | h1
  · rcases le_or_gt v' (3 / 4) with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · have := T_pos h2
      rw [← h, T_of_le h1] at this
      exact absurd this (lt_irrefl _)
  · rcases le_or_gt v' (3 / 4) with h2 | h2
    · have := T_pos h1
      rw [h, T_of_le h2] at this
      exact absurd this (lt_irrefl _)
    · right
      rcases lt_trichotomy v v' with hlt | heq | hgt
      · have := smoothTransition_lt_of_lt (x := 2 * v - 3 / 2) (y := 2 * v' - 3 / 2)
          (by linarith) (by linarith) (by linarith)
        exact absurd h (ne_of_lt this)
      · exact heq
      · have := smoothTransition_lt_of_lt (x := 2 * v' - 3 / 2) (y := 2 * v - 3 / 2)
          (by linarith) (by linarith) (by linarith)
        exact absurd h.symm (ne_of_lt this)

/-! ### The curve, stage by stage

The stage `r` is the stretch of the parameter from `r + 1 / 4` to `r + 5 / 4`: the curve stays over
the `r`-th position until `r + 3 / 4` and then moves to the next one. -/

variable {n}

theorem X_stage {r : ℕ} (hr : r + 1 ≤ 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    X n (r + v) = r + T v := by
  have h := stair_stage (pos n) (r : ℤ) h1 h2
  rw [Int.cast_natCast] at h
  rw [X, h, pos_natCast n (by omega), show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
    pos_natCast n (by omega), T]
  push_cast
  ring

theorem X_stage_last {r : ℕ} (hr : r = 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    X n (r + v) = r - (2 * n + 1) * T v := by
  subst hr
  have h := stair_stage (pos n) ((2 * n : ℕ) : ℤ) h1 h2
  rw [Int.cast_natCast] at h
  rw [X, h, pos_natCast n le_rfl,
    show (((2 * n : ℕ) : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; rfl, pos_back, T]
  push_cast
  ring

theorem X_stage_back {r : ℕ} (hr : r = 2 * n + 1) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    X n (r + v) = -1 + T v := by
  subst hr
  have h := stair_stage (pos n) ((2 * n + 1 : ℕ) : ℤ) h1 h2
  rw [Int.cast_natCast] at h
  have e : (((2 * n + 1 : ℕ) : ℤ) + 1) = ((0 : ℕ) : ℤ) + (2 * n + 2 : ℤ) := by
    push_cast
    ring
  rw [X, h, e, pos_add, pos_natCast n (r := 0) (Nat.zero_le _), pos_back, T]
  push_cast
  ring

theorem cos_stage (r : ℕ) (v : ℝ) : cos (π * (r + v)) = (-1) ^ r * cos (π * v) := by
  rw [← cos_add_nat_mul_pi]
  congr 1
  ring

theorem Z_stage {r : ℕ} (hr : r + 1 ≤ 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    Z n (r + v) = 1 / 2 + (-1) ^ r * cos (π * v) := by
  have h := stair_stage (up n) (r : ℤ) h1 h2
  rw [Int.cast_natCast] at h
  rw [Z, h, up_natCast n (by omega), show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
    up_natCast n (by omega), cos_stage]
  ring

theorem Z_stage_last {r : ℕ} (hr : r = 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    Z n (r + v) = 1 / 2 + cos (π * v) - (2 * n + 1) ^ 2 * (T v * (1 - T v)) := by
  subst hr
  have h := stair_stage (up n) ((2 * n : ℕ) : ℤ) h1 h2
  have h' := stair_stage (down n) ((2 * n : ℕ) : ℤ) h1 h2
  rw [Int.cast_natCast] at h h'
  have e : (((2 * n : ℕ) : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by
    push_cast
    rfl
  have hpow : ((-1 : ℝ)) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  rw [Z, h, h', e, up_natCast n le_rfl, up_back, down_last,
    down_natCast n (r := 2 * n + 1) (by omega) (by omega), cos_stage, hpow, T]
  ring

theorem Z_stage_back (hn : 1 ≤ n) {r : ℕ} (hr : r = 2 * n + 1) {v : ℝ} (h1 : 1 / 4 ≤ v)
    (h2 : v ≤ 7 / 4) : Z n (r + v) = 1 / 2 - cos (π * v) := by
  subst hr
  have h := stair_stage (up n) ((2 * n + 1 : ℕ) : ℤ) h1 h2
  have h' := stair_stage (down n) ((2 * n + 1 : ℕ) : ℤ) h1 h2
  rw [Int.cast_natCast] at h h'
  have e : (((2 * n + 1 : ℕ) : ℤ) + 1) = ((0 : ℕ) : ℤ) + (2 * n + 2 : ℤ) := by
    push_cast
    ring
  have hpow : ((-1 : ℝ)) ^ (2 * n + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [Z, h, h', e, up_add, down_add, up_back, up_natCast n (r := 0) (Nat.zero_le _),
    down_natCast n (r := 2 * n + 1) (by omega) (by omega),
    down_natCast n (r := 0) (by omega) (by omega), cos_stage, hpow]
  ring

/-- Every integer is a natural number below `2 * n + 2` plus a multiple of `2 * n + 2`. -/
theorem exists_nat_add_int_mul (n : ℕ) (q : ℤ) :
    ∃ (r : ℕ) (m : ℤ), r < 2 * n + 2 ∧ (q : ℝ) = r + m * (2 * n + 2) := by
  have hN : (0 : ℤ) < 2 * n + 2 := by positivity
  have h3 := Int.emod_nonneg q hN.ne'
  have h4 := Int.emod_lt_of_pos q hN
  have h5 := Int.emod_add_mul_ediv q (2 * n + 2)
  refine ⟨(q % (2 * n + 2)).toNat, q / (2 * n + 2), by omega, ?_⟩
  have e : (((q % (2 * n + 2)).toNat : ℕ) : ℝ) = ((q % (2 * n + 2) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h3]
  have h6 : ((q % (2 * n + 2) : ℤ) : ℝ) + (2 * n + 2) * ((q / (2 * n + 2) : ℤ) : ℝ) = q := by
    exact_mod_cast h5
  rw [e]
  linarith

/-- Every parameter lies in a stage, up to a multiple of the period. -/
theorem exists_stage (n : ℕ) (u : ℝ) : ∃ (r : ℕ) (m : ℤ) (v : ℝ),
    r < 2 * n + 2 ∧ 1 / 4 ≤ v ∧ v < 5 / 4 ∧ u = r + v + m * (2 * n + 2) := by
  obtain ⟨r, m, hr, hq⟩ := exists_nat_add_int_mul n ⌊u - 1 / 4⌋
  have h1 := Int.floor_le (u - 1 / 4)
  have h2 := Int.lt_floor_add_one (u - 1 / 4)
  exact ⟨r, m, u - ⌊u - 1 / 4⌋, hr, by linarith, by linarith, by linarith⟩

/-- Every parameter lies in the interior of a stretch on which the curve is given by one
formula, up to a multiple of the period. -/
theorem exists_stage_open (n : ℕ) (u : ℝ) : ∃ (r : ℕ) (m : ℤ) (v : ℝ),
    r < 2 * n + 2 ∧ 1 / 4 < v ∧ v ≤ 5 / 4 ∧ u = r + v + m * (2 * n + 2) := by
  obtain ⟨r, m, hr, hq⟩ := exists_nat_add_int_mul n (⌈u - 1 / 4⌉ - 1)
  have h1 := Int.ceil_lt_add_one (u - 1 / 4)
  have h2 := Int.le_ceil (u - 1 / 4)
  push_cast at hq
  exact ⟨r, m, u - (⌈u - 1 / 4⌉ - 1), hr, by linarith, by linarith, by linarith⟩

/-! ### The cosine near the integers and the half-integers -/

theorem half_lt_cos {w : ℝ} (h1 : -1 / 3 < w) (h2 : w < 1 / 3) : 1 / 2 < cos (π * w) := by
  have hπ := pi_pos
  rw [← cos_abs, ← cos_pi_div_three]
  have habs : |π * w| < π / 3 := by
    rw [abs_lt]
    constructor <;> nlinarith
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs

theorem cos_lt_neg_half {v : ℝ} (h1 : 2 / 3 < v) (h2 : v < 4 / 3) : cos (π * v) < -1 / 2 := by
  have h := half_lt_cos (w := v - 1) (by linarith) (by linarith)
  have e : π * v = π * (v - 1) + π := by ring
  rw [e, cos_add_pi]
  linarith

theorem cos_third : cos (π * (1 / 3)) = 1 / 2 := by
  rw [← cos_pi_div_three]
  congr 1
  ring

theorem cos_two_thirds : cos (π * (2 / 3)) = -1 / 2 := by
  have e : π * (2 / 3) = π - π / 3 := by ring
  rw [e, cos_pi_sub, cos_pi_div_three]
  norm_num

/-- The cosine of `π v` is injective for `v` between `0` and `1`. -/
theorem eq_of_cos_eq {v v' : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (h0' : 0 ≤ v') (h1' : v' ≤ 1)
    (h : cos (π * v) = cos (π * v')) : v = v' := by
  have hπ := pi_pos
  have := injOn_cos ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ h
  exact mul_left_cancel₀ hπ.ne' this

/-- Every number between `-1 / 2` and `1 / 2` is the cosine of `π v` for some `v` between `1 / 3`
and `2 / 3`. -/
theorem exists_cos_eq {y : ℝ} (h1 : -1 / 2 ≤ y) (h2 : y ≤ 1 / 2) :
    ∃ v : ℝ, 1 / 3 ≤ v ∧ v ≤ 2 / 3 ∧ cos (π * v) = y := by
  have hcont : ContinuousOn (fun v : ℝ => cos (π * v)) (Set.Icc (1 / 3) (2 / 3)) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hy : y ∈ Set.Icc (cos (π * (2 / 3))) (cos (π * (1 / 3))) := by
    rw [cos_third, cos_two_thirds]
    exact ⟨h1, h2⟩
  obtain ⟨v, hv, hvy⟩ := intermediate_value_Icc' (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) hcont hy
  exact ⟨v, hv.1, hv.2, hvy⟩

/-! ### The curve is simple -/

/-- The stages other than the last one before the way back: the curve stays over an integer and
then moves one step to the right, at the height `1 / 2 ± cos (π v)`. -/
theorem exists_stage_eq (hn : 1 ≤ n) {r : ℕ} (hr : r < 2 * n + 2) (hne : r ≠ 2 * n) :
    ∃ A : ℤ, -1 ≤ A ∧ A + 1 ≤ 2 * n ∧ (A = -1 → r = 2 * n + 1) ∧ (0 ≤ A → (r : ℤ) = A) ∧
      ∀ v : ℝ, 1 / 4 ≤ v → v ≤ 7 / 4 →
        X n (r + v) = A + T v ∧ Z n (r + v) = 1 / 2 + (-1) ^ r * cos (π * v) := by
  rcases Nat.lt_or_ge r (2 * n) with h | h
  · refine ⟨r, by omega, by omega, fun h' => by omega, fun _ => rfl, fun v h1 h2 =>
      ⟨?_, Z_stage (by omega) h1 h2⟩⟩
    rw [X_stage (by omega) h1 h2]
    push_cast
    rfl
  · have e : r = 2 * n + 1 := by omega
    refine ⟨-1, le_rfl, by omega, fun _ => e, fun h' => by omega, fun v h1 h2 => ⟨?_, ?_⟩⟩
    · rw [X_stage_back e h1 h2]
      push_cast
      rfl
    · rw [Z_stage_back hn e h1 h2, e, pow_succ, pow_mul]
      norm_num
      ring

/-- The way back under the other strands does not meet the rest of the curve. -/
theorem last_stage_ne (hn : 1 ≤ n) {r r' : ℕ} (hr : r = 2 * n) (hr' : r' < 2 * n + 2)
    (hne : r' ≠ 2 * n) {v v' : ℝ} (hv : 1 / 4 ≤ v) (hv2 : v < 5 / 4) (hv' : 1 / 4 ≤ v')
    (hv2' : v' < 5 / 4) (hX : X n (r + v) = X n (r' + v')) (hZ : Z n (r + v) = Z n (r' + v')) :
    False := by
  obtain ⟨A, hA1, hA2, hAm, hAr, hxz⟩ := exists_stage_eq hn hr' hne
  obtain ⟨hx', hz'⟩ := hxz v' hv' (by linarith)
  rw [X_stage_last hr hv (by linarith), hx'] at hX
  rw [Z_stage_last hr hv (by linarith), hz'] at hZ
  have hT0 := T_nonneg v
  have hT1 := T_lt_one hv2
  have hT0' := T_nonneg v'
  have hT1' := T_lt_one hv2'
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA1' : (-1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hA2' : (A : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hA2
  have hrn : (r : ℝ) = 2 * n := by rw [hr]; push_cast; rfl
  rw [hrn] at hX
  rcases le_or_gt v (3 / 4) with hflat | hmove
  · rw [T_of_le hflat] at hX
    linarith
  · have hc := cos_lt_neg_half (v := v) (by linarith) (by linarith)
    have hcos' := neg_one_le_cos (π * v')
    have hcos'' := cos_le_one (π * v')
    -- the height of the other point is at least `-1 / 2`
    have hz'ge : -1 / 2 ≤ 1 / 2 + (-1 : ℝ) ^ r' * cos (π * v') := by
      rcases Nat.even_or_odd r' with he | ho
      · rw [he.neg_one_pow]
        linarith
      · rw [ho.neg_one_pow]
        linarith
    -- so the first coordinate is not between `0` and `2 n - 1`
    have hD : (2 * (n : ℝ) + 1) ^ 2 * (T v * (1 - T v)) =
        (2 * n - (A + T v')) * (A + T v' + 1) := by
      rw [← hX]
      ring
    have hout : (A : ℝ) + T v' < 0 ∨ 2 * (n : ℝ) - 1 < A + T v' := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      have : 1 ≤ (2 * (n : ℝ) - (A + T v')) * (A + T v' + 1) := by nlinarith
      linarith
    have hodd : Odd r' := by
      rcases Nat.even_or_odd r' with he | ho
      · exfalso
        have hA0 : 0 ≤ A := by
          by_contra hneg
          have : A = -1 := by omega
          have := hAm this
          rw [this] at he
          exact absurd he (by simp)
        have hrA := hAr hA0
        have hA3 : A + 2 ≤ 2 * n := by
          rcases he with ⟨c, hc⟩
          omega
        have hA3' : (A : ℝ) + 2 ≤ 2 * n := by exact_mod_cast hA3
        have hA0' : (0 : ℝ) ≤ A := by exact_mod_cast hA0
        rcases hout with h | h <;> linarith
      · exact ho
    rw [hodd.neg_one_pow] at hZ
    have hD0 : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 * (T v * (1 - T v)) :=
      mul_nonneg (by positivity) (mul_nonneg hT0 (by linarith))
    have hc' : 1 / 2 < cos (π * v') := by linarith
    have hflat' : v' ≤ 3 / 4 := by
      by_contra hcon
      have := cos_lt_neg_half (v := v') (by linarith) (by linarith)
      linarith
    rw [T_of_le hflat'] at hX hout
    rcases hout with h | h
    · have hAneg : A = -1 := by
        have : (A : ℝ) < 0 := by linarith
        have : A < 0 := by exact_mod_cast this
        omega
      rw [hAneg] at hX
      push_cast at hX
      nlinarith
    · have : (A : ℝ) ≤ 2 * n - 1 := by linarith
      linarith

/-- The curve meets no point twice within one period. -/
theorem stage_injective (hn : 1 ≤ n) {r r' : ℕ} (hr : r < 2 * n + 2) (hr' : r' < 2 * n + 2)
    {v v' : ℝ} (hv : 1 / 4 ≤ v) (hv2 : v < 5 / 4) (hv' : 1 / 4 ≤ v') (hv2' : v' < 5 / 4)
    (hX : X n (r + v) = X n (r' + v')) (hZ : Z n (r + v) = Z n (r' + v')) : r = r' ∧ v = v' := by
  have hT1 := T_lt_one hv2
  have hT1' := T_lt_one hv2'
  have hT0 := T_nonneg v
  have hT0' := T_nonneg v'
  by_cases h : r = 2 * n
  · by_cases h' : r' = 2 * n
    · refine ⟨h.trans h'.symm, ?_⟩
      rw [X_stage_last h hv (by linarith), X_stage_last h' hv' (by linarith), h, h'] at hX
      rw [Z_stage_last h hv (by linarith), Z_stage_last h' hv' (by linarith)] at hZ
      have hTT : T v = T v' := by
        have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
        have : (2 * (n : ℝ) + 1) * T v = (2 * n + 1) * T v' := by linarith
        exact mul_left_cancel₀ hpos.ne' this
      rcases T_eq_imp hv2 hv2' hTT with ⟨h1, h2⟩ | h1
      · rw [T_of_le h1, T_of_le h2] at hZ
        exact eq_of_cos_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      · exact h1
    · exact (last_stage_ne hn h hr' h' hv hv2 hv' hv2' hX hZ).elim
  · by_cases h' : r' = 2 * n
    · exact (last_stage_ne hn h' hr h hv' hv2' hv hv2 hX.symm hZ.symm).elim
    · obtain ⟨A, hA1, hA2, hAm, hAr, hxz⟩ := exists_stage_eq hn hr h
      obtain ⟨A', hA1', hA2', hAm', hAr', hxz'⟩ := exists_stage_eq hn hr' h'
      obtain ⟨hx, hz⟩ := hxz v hv (by linarith)
      obtain ⟨hx', hz'⟩ := hxz' v' hv' (by linarith)
      rw [hx, hx'] at hX
      rw [hz, hz'] at hZ
      have hAA : A = A' := by
        have h1 : ((A - A' : ℤ) : ℝ) < 1 := by push_cast; linarith
        have h2 : (-1 : ℝ) < ((A - A' : ℤ) : ℝ) := by push_cast; linarith
        have h3 : A - A' < 1 := by exact_mod_cast h1
        have h4 : -1 < A - A' := by exact_mod_cast h2
        omega
      have hrr : r = r' := by
        rcases lt_or_ge A 0 with hneg | hpos
        · have e1 : A = -1 := by omega
          rw [hAm e1, hAm' (hAA ▸ e1)]
        · have e1 := hAr hpos
          have e2 := hAr' (hAA ▸ hpos)
          omega
      refine ⟨hrr, ?_⟩
      rw [hAA] at hX
      have hTT : T v = T v' := by linarith
      rcases T_eq_imp hv2 hv2' hTT with ⟨h1, h2⟩ | h1
      · rw [hrr] at hZ
        have hpow : ((-1 : ℝ)) ^ r' ≠ 0 := pow_ne_zero _ (by norm_num)
        have : cos (π * v) = cos (π * v') := mul_left_cancel₀ hpow (by linarith)
        exact eq_of_cos_eq (by linarith) (by linarith) (by linarith) (by linarith) this
      · exact h1

/-! ### The flat parts -/

theorem X_flat {r : ℕ} (hr : r ≤ 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 3 / 4) :
    X n (r + v) = r := by
  rcases Nat.lt_or_ge r (2 * n) with h | h
  · rw [X_stage (by omega) h1 (by linarith), T_of_le h2, add_zero]
  · rw [X_stage_last (by omega) h1 (by linarith), T_of_le h2, mul_zero, sub_zero]

theorem Z_le {r : ℕ} (hr : r ≤ 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 7 / 4) :
    Z n (r + v) ≤ 1 / 2 + (-1) ^ r * cos (π * v) := by
  rcases Nat.lt_or_ge r (2 * n) with h | h
  · rw [Z_stage (by omega) h1 h2]
  · have e : r = 2 * n := by omega
    have h3 := T_nonneg v
    have h4 := T_le_one v
    have h5 : 0 ≤ (2 * (n : ℝ) + 1) ^ 2 * (T v * (1 - T v)) :=
      mul_nonneg (by positivity) (mul_nonneg h3 (by linarith))
    have hpow : ((-1 : ℝ)) ^ r = 1 := by
      rw [e, pow_mul]
      norm_num
    rw [Z_stage_last e h1 h2, hpow]
    linarith

theorem Z_flat {r : ℕ} (hr : r ≤ 2 * n) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 3 / 4) :
    Z n (r + v) = 1 / 2 + (-1) ^ r * cos (π * v) := by
  rcases Nat.lt_or_ge r (2 * n) with h | h
  · rw [Z_stage (by omega) h1 (by linarith)]
  · have e : r = 2 * n := by omega
    have hpow : ((-1 : ℝ)) ^ r = 1 := by
      rw [e, pow_mul]
      norm_num
    rw [Z_stage_last e h1 (by linarith), T_of_le h2, hpow]
    ring

/-! ### The curve -/

variable (n)

/-- The point of the curve at the parameter `u`. -/
def pt (u : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[X n u, 0, Z n u]

/-- The curve, with the period `2π`. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := pt n ((n + 1) * t / π)

theorem contDiff_curve : ContDiff ℝ ∞ (curve n) := by
  have hlin : ContDiff ℝ ∞ fun t : ℝ => ((n : ℝ) + 1) * t / π :=
    (contDiff_const.mul contDiff_id).div_const _
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_X n).comp hlin
  · exact contDiff_const
  · exact (contDiff_Z n).comp hlin

theorem periodic_curve : Function.Periodic (curve n) (2 * π) := by
  intro t
  have hπ := pi_pos
  have e : ((n : ℝ) + 1) * (t + 2 * π) / π = (n + 1) * t / π + (2 * n + 2) := by
    field_simp
  simp only [curve, pt, e, X_add, Z_add]

variable {n}

theorem pt_injective (hn : 1 ≤ n) {u u' : ℝ} (h : pt n u = pt n u') :
    ∃ m : ℤ, u - u' = m * (2 * n + 2) := by
  have hX : X n u = X n u' := congrFun (congrArg WithLp.ofLp h) 0
  have hZ : Z n u = Z n u' := congrFun (congrArg WithLp.ofLp h) 2
  obtain ⟨r, m, v, hr, hv, hv2, rfl⟩ := exists_stage n u
  obtain ⟨r', m', v', hr', hv', hv2', rfl⟩ := exists_stage n u'
  rw [X_add_int_mul, X_add_int_mul] at hX
  rw [Z_add_int_mul, Z_add_int_mul] at hZ
  obtain ⟨rfl, rfl⟩ := stage_injective hn hr hr' hv hv2 hv' hv2' hX hZ
  exact ⟨m - m', by push_cast; ring⟩

theorem curve_injective (hn : 1 ≤ n) {t t' : ℝ} (h : curve n t = curve n t') :
    ∃ m : ℤ, t - t' = m * (2 * π) := by
  obtain ⟨m, hm⟩ := pt_injective hn h
  refine ⟨m, ?_⟩
  have hπ := pi_pos
  have hn' : (0 : ℝ) < n + 1 := by positivity
  field_simp at hm
  rw [hm]
  ring

/-! ### The velocity -/

theorem hasDerivAt_T (v : ℝ) : HasDerivAt T (2 * deriv smoothTransition (2 * v - 3 / 2)) v := by
  have hS : HasDerivAt smoothTransition (deriv smoothTransition (2 * v - 3 / 2))
      (2 * v - 3 / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h4 : HasDerivAt (fun v : ℝ => 2 * v - 3 / 2) 2 v := by
    simpa using ((hasDerivAt_id v).const_mul 2).sub_const (3 / 2)
  have h := hS.comp v h4
  rw [mul_comm] at h
  exact h

/-- The velocity of the curve vanishes nowhere: while the first coordinate rests the height
moves, and the height turns only in the middle of a move of the first coordinate. -/
theorem deriv_curve_ne_zero (hn : 1 ≤ n) (t : ℝ) : deriv (curve n) t ≠ 0 := by
  have hπ := pi_pos
  have hc : (0 : ℝ) < (n + 1) / π := by positivity
  have hdiff : DifferentiableAt ℝ (curve n) t := (contDiff_curve n).differentiable (by simp) t
  have hco := Knot.hasDerivAt_euclidean_iff.1 hdiff.hasDerivAt
  intro h0
  have hx0 : HasDerivAt (fun s => X n ((n + 1) * s / π)) 0 t := by
    have h := hco 0
    rw [h0] at h
    exact h
  have hz0 : HasDerivAt (fun s => Z n ((n + 1) * s / π)) 0 t := by
    have h := hco 2
    rw [h0] at h
    exact h
  obtain ⟨r, m, v, hr, hv, hv2, hu⟩ := exists_stage_open n ((n + 1) * t / π)
  -- the time within the stage
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun s : ℝ => (n + 1) * s / π - r - m * (2 * n + 2) :=
    ⟨_, rfl⟩
  have hLt : L t = v := by
    rw [hL]
    linarith
  have hloc : HasDerivAt L ((n + 1) / π) t := by
    rw [hL]
    have h := (((hasDerivAt_id t).const_mul ((n : ℝ) + 1)).div_const π).sub_const (r : ℝ)
    have h' := h.sub_const ((m : ℝ) * (2 * n + 2))
    simpa using h'
  have hev : ∀ᶠ s in nhds t, 1 / 4 ≤ L s ∧ L s ≤ 7 / 4 := by
    have h1 := hloc.continuousAt.eventually
      (lt_mem_nhds (show (1 / 4 : ℝ) < L t by rw [hLt]; exact hv))
    have h2 := hloc.continuousAt.eventually
      (gt_mem_nhds (show L t < (7 / 4 : ℝ) by rw [hLt]; linarith))
    filter_upwards [h1, h2] with s hs1 hs2
    exact ⟨hs1.le, hs2.le⟩
  have hLs : ∀ s, (n + 1) * s / π = r + L s + m * (2 * n + 2) := by
    intro s
    rw [hL]
    ring
  have hXs : ∀ s, X n ((n + 1) * s / π) = X n (r + L s) := fun s => by
    rw [hLs s, X_add_int_mul]
  have hZs : ∀ s, Z n ((n + 1) * s / π) = Z n (r + L s) := fun s => by
    rw [hLs s, Z_add_int_mul]
  have hT : HasDerivAt (fun s => T (L s)) (2 * deriv smoothTransition (2 * v - 3 / 2) *
      ((n + 1) / π)) t := by
    have h := (hasDerivAt_T (L t)).comp t hloc
    rw [hLt] at h
    exact h
  have hC : HasDerivAt (fun s => cos (π * L s)) (-sin (π * v) * (π * ((n + 1) / π))) t := by
    have h := (hasDerivAt_cos (π * L t)).comp t (hloc.const_mul π)
    rw [hLt] at h
    exact h
  obtain ⟨hT0, hsin⟩ : deriv smoothTransition (2 * v - 3 / 2) = 0 ∧ sin (π * v) = 0 := by
    by_cases hlast : r = 2 * n
    · have hX' : HasDerivAt (fun s => X n ((n + 1) * s / π))
          (-((2 * n + 1) * (2 * deriv smoothTransition (2 * v - 3 / 2) * ((n + 1) / π)))) t := by
        refine ((hT.const_mul ((2 : ℝ) * n + 1)).const_sub (r : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hev] with s hs
        rw [hXs s, X_stage_last hlast hs.1 hs.2]
      have e1 := hx0.unique hX'
      have hT0 : deriv smoothTransition (2 * v - 3 / 2) = 0 := by
        have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
        have h3 : (2 * (n : ℝ) + 1) * (2 * deriv smoothTransition (2 * v - 3 / 2) *
            ((n + 1) / π)) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 hpos.ne'
        · rcases mul_eq_zero.1 h4 with h5 | h5
          · linarith
          · exact absurd h5 hc.ne'
      have hZ' : HasDerivAt (fun s => Z n ((n + 1) * s / π))
          (-sin (π * v) * (π * ((n + 1) / π)) - (2 * n + 1) ^ 2 *
            (2 * deriv smoothTransition (2 * v - 3 / 2) * ((n + 1) / π) * (1 - T (L t)) +
              T (L t) * -(2 * deriv smoothTransition (2 * v - 3 / 2) * ((n + 1) / π)))) t := by
        refine ((hC.const_add (1 / 2 : ℝ)).sub ((hT.mul (hT.const_sub (1 : ℝ))).const_mul
          (((2 : ℝ) * n + 1) ^ 2))).congr_of_eventuallyEq ?_
        filter_upwards [hev] with s hs
        rw [hZs s, Z_stage_last hlast hs.1 hs.2]
        rfl
      have e2 := hz0.unique hZ'
      rw [hT0] at e2
      have h3 : sin (π * v) * (π * ((n + 1) / π)) = 0 := by
        have : (0 : ℝ) = -sin (π * v) * (π * ((n + 1) / π)) := by
          rw [e2]
          ring
        linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨hT0, h4⟩
      · exact absurd h4 (mul_pos hπ hc).ne'
    · obtain ⟨A, -, -, -, -, hxz⟩ := exists_stage_eq hn hr hlast
      have hX' : HasDerivAt (fun s => X n ((n + 1) * s / π))
          (2 * deriv smoothTransition (2 * v - 3 / 2) * ((n + 1) / π)) t := by
        refine (hT.const_add (A : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hev] with s hs
        rw [hXs s, (hxz (L s) hs.1 hs.2).1]
      have e1 := hx0.unique hX'
      have hT0 : deriv smoothTransition (2 * v - 3 / 2) = 0 := by
        rcases mul_eq_zero.1 e1.symm with h4 | h4
        · linarith
        · exact absurd h4 hc.ne'
      have hZ' : HasDerivAt (fun s => Z n ((n + 1) * s / π))
          ((-1) ^ r * (-sin (π * v) * (π * ((n + 1) / π)))) t := by
        refine ((hC.const_mul (((-1 : ℝ)) ^ r)).const_add (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hev] with s hs
        rw [hZs s, (hxz (L s) hs.1 hs.2).2]
      have e2 := hz0.unique hZ'
      have hpow : ((-1 : ℝ)) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      rcases mul_eq_zero.1 e2.symm with h4 | h4
      · exact absurd h4 hpow
      · rcases mul_eq_zero.1 h4 with h5 | h5
        · exact ⟨hT0, by linarith⟩
        · exact absurd h5 (mul_pos hπ hc).ne'
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
  have hkv : (k : ℝ) = v := by
    have : (k : ℝ) * π = v * π := by linarith
    exact mul_right_cancel₀ hπ.ne' this
  have hk1 : k = 1 := by
    have h1 : (0 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 2 := by linarith
    have h3 : (0 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < 2 := by exact_mod_cast h2
    omega
  have hv1 : v = 1 := by
    rw [← hkv, hk1]
    norm_num
  have hpos := deriv_smoothTransition_pos (t := 2 * v - 3 / 2) (by rw [hv1]; norm_num)
    (by rw [hv1]; norm_num)
  rw [hT0] at hpos
  exact lt_irrefl _ hpos

/-! ### The knot -/

/-- The planar serpentine through `2 * n + 1` vertical segments, for `n ≥ 1`: a knot in the plane
of the picture that runs down the segment over `0`, up the segment over `1`, and so on, and comes
back from the bottom of the last segment to the top of the first one under the other segments
and around the left of the picture. -/
def planar (n : ℕ) (hn : 1 ≤ n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve n) (fun _ => contDiff_curve n)
    (fun _ => periodic_curve n) (fun _ => deriv_curve_ne_zero hn)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective hn h⟩)

theorem planar_apply (hn : 1 ≤ n) (i : Fin 1) (t : ℝ) : planar n hn i t = curve n t := rfl

/-! ### The knot and the box -/

theorem curve_mul_div (n : ℕ) (u : ℝ) : curve n (π * u / (n + 1)) = pt n u := by
  have hπ := pi_pos
  have hn' : (0 : ℝ) < n + 1 := by positivity
  rw [curve]
  congr 1
  field_simp

theorem pt_add_int_mul (n : ℕ) (u : ℝ) (m : ℤ) : pt n (u + m * (2 * n + 2)) = pt n u := by
  simp only [pt, X_add_int_mul, Z_add_int_mul]

theorem mem_braidBox_iff {N : ℕ} {x y z : ℝ} :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ braidBox N ↔
      -1 / 2 ≤ x ∧ x ≤ N - 1 / 2 ∧ -1 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 :=
  Iff.rfl

/-- Within a stage the curve is outside the box before the time `1 / 3` and after the time
`2 / 3`, and during the whole stage of the way up along the line over `-1`. -/
theorem pt_stage_notMem (hn : 1 ≤ n) {r : ℕ} (hr : r < 2 * n + 2) {v : ℝ} (h1 : 1 / 4 ≤ v)
    (h2 : v < 5 / 4) (hv : v < 1 / 3 ∨ 2 / 3 < v ∨ r = 2 * n + 1) :
    pt n (r + v) ∉ braidBox (2 * n + 1) := by
  rw [pt, mem_braidBox_iff]
  rintro ⟨hx1, -, -, -, hz0, hz1⟩
  by_cases hback : r = 2 * n + 1
  · rw [X_stage_back hback h1 (by linarith)] at hx1
    rw [Z_stage_back hn hback h1 (by linarith)] at hz1
    rcases le_or_gt v (3 / 4) with h | h
    · rw [T_of_le h] at hx1
      linarith
    · have := cos_lt_neg_half (v := v) (by linarith) (by linarith)
      linarith
  · have hr' : r ≤ 2 * n := by omega
    have hle := Z_le hr' h1 (by linarith : v ≤ 7 / 4)
    rcases hv with hv | hv | hv
    · have hc := half_lt_cos (w := v) (by linarith) hv
      rw [Z_flat hr' h1 (by linarith)] at hz0 hz1
      rcases Nat.even_or_odd r with he | ho
      · rw [he.neg_one_pow] at hz1
        linarith
      · rw [ho.neg_one_pow] at hz0
        linarith
    · have hc := cos_lt_neg_half (v := v) hv (by linarith)
      rcases Nat.even_or_odd r with he | ho
      · rw [he.neg_one_pow] at hle
        linarith
      · have hr2 : r + 1 ≤ 2 * n := by
          rcases ho with ⟨c, hc'⟩
          omega
        rw [Z_stage hr2 h1 (by linarith), ho.neg_one_pow] at hz1
        linarith
    · exact hback hv

/-- Between the time `2 / 3` of a stage and the time `1 / 3` of the next one the curve is outside
the box. -/
theorem pt_notMem_between (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ 2 * n) {u : ℝ} (h1 : r + 2 / 3 < u)
    (h2 : u < r + 1 + 1 / 3) : pt n u ∉ braidBox (2 * n + 1) := by
  rcases lt_or_ge u (r + 5 / 4) with h | h
  · have e : u = r + (u - r) := by ring
    rw [e]
    exact pt_stage_notMem hn (by omega) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith)))
  · have e : u = ((r + 1 : ℕ) : ℝ) + (u - r - 1) := by
      push_cast
      ring
    rw [e]
    exact pt_stage_notMem hn (by omega) (by linarith) (by linarith) (Or.inl (by linarith))

/-- The way back from the bottom of the last segment to the top of the first one is outside the
box. -/
theorem pt_notMem_back (hn : 1 ≤ n) {u : ℝ} (h1 : 2 * (n : ℝ) + 2 / 3 < u)
    (h2 : u < 2 * n + 2 + 1 / 3) : pt n u ∉ braidBox (2 * n + 1) := by
  rcases lt_or_ge u (2 * n + 1 + 1 / 3) with h | h
  · exact pt_notMem_between hn (r := 2 * n) le_rfl (by push_cast; linarith) (by push_cast; linarith)
  · rcases lt_or_ge u (2 * n + 1 + 5 / 4) with h' | h'
    · have e : u = ((2 * n + 1 : ℕ) : ℝ) + (u - (2 * n + 1)) := by
        push_cast
        ring
      rw [e]
      exact pt_stage_notMem hn (by omega) (by linarith) (by linarith) (Or.inr (Or.inr rfl))
    · have e : u = ((0 : ℕ) : ℝ) + (u - (2 * n + 2)) + ((1 : ℤ) : ℝ) * (2 * n + 2) := by
        push_cast
        ring
      rw [e, pt_add_int_mul]
      exact pt_stage_notMem hn (by omega) (by linarith) (by linarith) (Or.inl (by linarith))

theorem pt_top_even {r : ℕ} (hr : r ≤ 2 * n) (he : Even r) :
    pt n (r + 1 / 3) = !₂[(r : ℝ), 0, 1] := by
  rw [pt, X_flat hr (by norm_num) (by norm_num), Z_flat hr (by norm_num) (by norm_num),
    he.neg_one_pow, cos_third]
  norm_num

theorem pt_bottom_even {r : ℕ} (hr : r ≤ 2 * n) (he : Even r) :
    pt n (r + 2 / 3) = !₂[(r : ℝ), 0, 0] := by
  rw [pt, X_flat hr (by norm_num) (by norm_num), Z_flat hr (by norm_num) (by norm_num),
    he.neg_one_pow, cos_two_thirds]
  norm_num

theorem pt_bottom_odd {r : ℕ} (hr : r ≤ 2 * n) (ho : Odd r) :
    pt n (r + 1 / 3) = !₂[(r : ℝ), 0, 0] := by
  rw [pt, X_flat hr (by norm_num) (by norm_num), Z_flat hr (by norm_num) (by norm_num),
    ho.neg_one_pow, cos_third]
  norm_num

theorem pt_top_odd {r : ℕ} (hr : r ≤ 2 * n) (ho : Odd r) :
    pt n (r + 2 / 3) = !₂[(r : ℝ), 0, 1] := by
  rw [pt, X_flat hr (by norm_num) (by norm_num), Z_flat hr (by norm_num) (by norm_num),
    ho.neg_one_pow, cos_two_thirds]
  norm_num

/-- The knot meets the box of the braids on `2 * n + 1` strands exactly in the `2 * n + 1`
vertical segments, the geometric braid of the empty word. -/
theorem planar_carrier_inter_braidBox (hn : 1 ≤ n) :
    (planar n hn).carrier ∩ braidBox (2 * n + 1) =
      geometricBraid ([] : List (Fin (2 * n + 1 - 1) × Bool)) := by
  rw [geometricBraid_nil]
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨hp, hpb⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rw [planar_apply, curve] at hpb ⊢
    obtain ⟨r, m, v, hr, hv, hv2, hu⟩ := exists_stage n ((n + 1) * t / π)
    rw [hu, pt_add_int_mul] at hpb ⊢
    have hv3 : 1 / 3 ≤ v := by
      by_contra hcon
      exact pt_stage_notMem hn hr hv hv2 (Or.inl (not_le.1 hcon)) hpb
    have hv4 : v ≤ 2 / 3 := by
      by_contra hcon
      exact pt_stage_notMem hn hr hv hv2 (Or.inr (Or.inl (not_le.1 hcon))) hpb
    have hr' : r ≤ 2 * n := by
      by_contra hcon
      exact pt_stage_notMem hn hr hv hv2 (Or.inr (Or.inr (by omega))) hpb
    rw [pt, mem_braidBox_iff] at hpb
    refine ⟨⟨r, by omega⟩, 1 - Z n (r + v), by linarith [hpb.2.2.2.2.2],
      by linarith [hpb.2.2.2.2.1], ?_⟩
    rw [pt, X_flat hr' hv (by linarith), sub_sub_cancel]
  · rintro ⟨k, s, hs0, hs1, rfl⟩
    have hk : k.val ≤ 2 * n := by
      have := k.isLt
      omega
    have hsq : ((-1 : ℝ)) ^ k.val * (-1) ^ k.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hy : |(-1 : ℝ) ^ k.val * (1 / 2 - s)| ≤ 1 / 2 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
      constructor <;> linarith
    obtain ⟨v, hv1, hv2, hcos⟩ := exists_cos_eq (by linarith [(abs_le.1 hy).1]) (abs_le.1 hy).2
    have hpt : pt n (k.val + v) = !₂[(k.val : ℝ), 0, 1 - s] := by
      rw [pt, X_flat hk (by linarith) (by linarith), Z_flat hk (by linarith) (by linarith), hcos,
        ← mul_assoc, hsq, one_mul, show (1 / 2 : ℝ) + (1 / 2 - s) = 1 - s by ring]
    constructor
    · rw [← hpt, ← curve_mul_div]
      exact Knot.Link.mem_carrier.2 ⟨0, _, rfl⟩
    · rw [mem_braidBox_iff]
      have h0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      have h1 : (k.val : ℝ) ≤ 2 * n := by exact_mod_cast hk
      refine ⟨by linarith, ?_, by norm_num, by norm_num, by linarith, by linarith⟩
      push_cast
      linarith

theorem planar_apply_one (hn : 1 ≤ n) (i : Fin 1) (t : ℝ) : planar n hn i t 1 = 0 := rfl

/-- The knot runs outside the box between two parameters between which the curve is outside the
box. -/
theorem planar_runs (hn : 1 ≤ n) {u₁ u₂ : ℝ} (h : u₁ < u₂)
    (hout : ∀ u ∈ Set.Ioo u₁ u₂, pt n u ∉ braidBox (2 * n + 1)) :
    ∃ s t : ℝ, s < t ∧ planar n hn 0 s = pt n u₁ ∧ planar n hn 0 t = pt n u₂ ∧
      ∀ u ∈ Set.Ioo s t, planar n hn 0 u ∉ braidBox (2 * n + 1) := by
  have hπ := pi_pos
  have hn' : (0 : ℝ) < n + 1 := by positivity
  refine ⟨π * u₁ / (n + 1), π * u₂ / (n + 1), ?_, curve_mul_div n u₁, curve_mul_div n u₂,
    fun τ hτ => ?_⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hπ) hn'
  · rw [planar_apply, curve]
    refine hout _ ⟨?_, ?_⟩
    · have := hτ.1
      rw [div_lt_iff₀ hn'] at this
      rw [lt_div_iff₀ hπ]
      linarith
    · have := hτ.2
      rw [lt_div_iff₀ hn'] at this
      rw [div_lt_iff₀ hπ]
      linarith

/-- The knot runs outside the box from the top end `2 * j + 1` to the top end `2 * j + 2`. -/
theorem planar_arc_top (hn : 1 ≤ n) {j : ℕ} (hj : j < n) :
    ∃ s t : ℝ, s < t ∧ planar n hn 0 s = !₂[(2 * j + 1 : ℝ), 0, 1] ∧
      planar n hn 0 t = !₂[(2 * j + 2 : ℝ), 0, 1] ∧
      ∀ u ∈ Set.Ioo s t, planar n hn 0 u ∉ braidBox (2 * n + 1) := by
  have h := planar_runs hn (u₁ := ((2 * j + 1 : ℕ) : ℝ) + 2 / 3)
    (u₂ := ((2 * j + 2 : ℕ) : ℝ) + 1 / 3) (by push_cast; linarith)
    (fun u hu => pt_notMem_between hn (r := 2 * j + 1) (by omega) hu.1 (by
      have := hu.2
      push_cast at this ⊢
      linarith))
  rw [pt_top_odd (by omega) ⟨j, rfl⟩, pt_top_even (by omega) ⟨j + 1, by ring⟩] at h
  push_cast at h
  exact h

/-- The knot runs outside the box from the bottom end `2 * j` to the bottom end `2 * j + 1`. -/
theorem planar_arc_bottom (hn : 1 ≤ n) {j : ℕ} (hj : j < n) :
    ∃ s t : ℝ, s < t ∧ planar n hn 0 s = !₂[(2 * j : ℝ), 0, 0] ∧
      planar n hn 0 t = !₂[(2 * j + 1 : ℝ), 0, 0] ∧
      ∀ u ∈ Set.Ioo s t, planar n hn 0 u ∉ braidBox (2 * n + 1) := by
  have h := planar_runs hn (u₁ := ((2 * j : ℕ) : ℝ) + 2 / 3)
    (u₂ := ((2 * j + 1 : ℕ) : ℝ) + 1 / 3) (by push_cast; linarith)
    (fun u hu => pt_notMem_between hn (r := 2 * j) (by omega) hu.1 (by
      have := hu.2
      push_cast at this ⊢
      linarith))
  rw [pt_bottom_even (by omega) ⟨j, by ring⟩, pt_bottom_odd (by omega) ⟨j, rfl⟩] at h
  push_cast at h
  exact h

/-- The knot runs outside the box from the bottom end `2 * n` to the top end `0`. -/
theorem planar_arc_back (hn : 1 ≤ n) :
    ∃ s t : ℝ, s < t ∧ planar n hn 0 s = !₂[(2 * n : ℝ), 0, 0] ∧
      planar n hn 0 t = !₂[(0 : ℝ), 0, 1] ∧
      ∀ u ∈ Set.Ioo s t, planar n hn 0 u ∉ braidBox (2 * n + 1) := by
  have h := planar_runs hn (u₁ := ((2 * n : ℕ) : ℝ) + 2 / 3)
    (u₂ := ((0 : ℕ) : ℝ) + 1 / 3 + ((1 : ℤ) : ℝ) * (2 * n + 2)) (by push_cast; linarith)
    (fun u hu => pt_notMem_back hn (by
      have := hu.1
      push_cast at this ⊢
      linarith) (by
      have := hu.2
      push_cast at this ⊢
      linarith))
  rw [pt_add_int_mul, pt_bottom_even le_rfl ⟨n, by ring⟩,
    pt_top_even (Nat.zero_le _) ⟨0, rfl⟩] at h
  push_cast at h
  exact h

/-! ### Down a segment with an even number -/

theorem cos_le_half {v : ℝ} (h1 : 1 / 3 ≤ v) (h2 : v ≤ 1) : cos (π * v) ≤ 1 / 2 := by
  have hπ := pi_pos
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

theorem neg_half_le_cos {v : ℝ} (h1 : 0 ≤ v) (h2 : v ≤ 2 / 3) : -1 / 2 ≤ cos (π * v) := by
  have hπ := pi_pos
  rw [← cos_two_thirds]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- Between the times `1 / 3` and `2 / 3` of the stage of a segment the curve is in the box. -/
theorem pt_mem_braidBox {r : ℕ} (hr : r ≤ 2 * n) {v : ℝ} (h1 : 1 / 3 ≤ v) (h2 : v ≤ 2 / 3) :
    pt n (r + v) ∈ braidBox (2 * n + 1) := by
  rw [pt, mem_braidBox_iff, X_flat hr (by linarith) (by linarith),
    Z_flat hr (by linarith) (by linarith)]
  have hc1 := cos_le_half h1 (by linarith)
  have hc2 := neg_half_le_cos (v := v) (by linarith) h2
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h3 : (r : ℝ) ≤ 2 * n := by exact_mod_cast hr
  refine ⟨by linarith, by push_cast; linarith, by norm_num, by norm_num, ?_, ?_⟩
  · rcases Nat.even_or_odd r with he | ho
    · rw [he.neg_one_pow]
      linarith
    · rw [ho.neg_one_pow]
      linarith
  · rcases Nat.even_or_odd r with he | ho
    · rw [he.neg_one_pow]
      linarith
    · rw [ho.neg_one_pow]
      linarith

/-- From the top of a segment with an even number the knot goes down this segment: it does not
run outside the box from there to any point. -/
theorem planar_not_runs_of_top_even (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ 2 * n) (he : Even r)
    (q : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ s t : ℝ, s < t ∧ planar n hn 0 s = !₂[(r : ℝ), 0, 1] ∧ planar n hn 0 t = q ∧
      ∀ u ∈ Set.Ioo s t, planar n hn 0 u ∉ braidBox (2 * n + 1) := by
  rintro ⟨s, t, hst, hs, -, hout⟩
  have hπ := pi_pos
  have hn' : (0 : ℝ) < n + 1 := by positivity
  rw [← pt_top_even hr he, ← curve_mul_div, planar_apply] at hs
  obtain ⟨m, hm⟩ := curve_injective hn hs
  -- a parameter shortly after `s`
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ((t - s) / 2) (π * (1 / 3) / (n + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (by linarith) (by positivity)
  have hε1 : ε ≤ (t - s) / 2 := hε ▸ min_le_left _ _
  have hε2 : ε ≤ π * (1 / 3) / (n + 1) := hε ▸ min_le_right _ _
  apply hout (s + ε) ⟨by linarith, by linarith⟩
  have e : s + ε = π * (r + (1 / 3 + (n + 1) * ε / π)) / (n + 1) + m * (2 * π) := by
    field_simp
    field_simp at hm
    linarith
  rw [planar_apply, e, (periodic_curve n).int_mul m, curve_mul_div]
  refine pt_mem_braidBox hr (by
    have : 0 ≤ (n + 1) * ε / π := by positivity
    linarith) ?_
  have h4 : (n + 1) * ε / π ≤ 1 / 3 := by
    rw [div_le_iff₀ hπ]
    rw [le_div_iff₀ hn'] at hε2
    linarith
  linarith

end OddSerpentine

end Braid
