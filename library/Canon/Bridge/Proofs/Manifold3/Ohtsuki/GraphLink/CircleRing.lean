/-
Circles with narrow fingers as graphs over the turn about the axis.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingPoint
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.FingerCircles
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.ChartData

/-!
# Circles with narrow fingers in the planes of their strands

A finger narrower than the bound across an axis, of a length that reaches the far end, makes the
circle of a position a curve in the plane of its strand that is a graph over the turn about the
axis: in the two windows of its lines the radial coordinate is that of the finger, and in the slots
in which the strand has no line the circle steps aside inwards.

## Main definitions

* `GraphLink.slotPhase`: the offset of a turn from the middle of a slot, in slots.
* `GraphLink.narrowFinger`, `GraphLink.circleRadial`: the finger and the radial coordinate.

## Main results

* `GraphLink.isFinger_narrowFinger`: the narrow finger is a finger.
* `GraphLink.isRingPath_circleRadial`: the radial coordinate gives a curve of the plane of the
  strand.
* `GraphLink.circleCurve_eq_ringPoint`: this curve is the circle.
-/

noncomputable section

open Set Function Filter
open scoped Real ContDiff Topology

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Canon.StrandSystem (sweep plateau plateau_eq_zero plateau_mem contDiff_plateau spread_base)
open Canon.YGraphModel (fingers standardFinger bump bump_eq_one bump_eq_zero bump_mem IsFinger)
open Canon.ClaspModel (clamp clamp_props)
open Clasper.GraphLink (axialBound)

variable {N d : ℕ}

/-- The offset of the turn `θ` from the nearest of the middles of the slot `v`, in slots. -/
def slotPhase (v : Fin d) (θ : ℝ) : ℝ :=
  d * (θ - ((v : ℕ) + 1 / 2) / d - round (θ - ((v : ℕ) + 1 / 2) / d))

/-- The finger of the length of the standard one and of the breadth `3 k / 2`. -/
def narrowFinger (k b : ℝ) : ℝ := standardFinger (2 * b / k)

open Classical in
/-- The radial coordinate of the circle of the strand `p` with narrow fingers at the turn `θ`. -/
def circleRadial (Λ : SlotLayout d N) (fw : Fin d → Bool) (k c : ℝ) (p : Fin N) (θ : ℝ) : ℝ :=
  ∑ b : Bool, ![1, 2, 2] (Λ.place (p, b)).2 *
      (narrowFinger k (windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
        (Λ.place (p, b)).2 θ) - 7 / 3) +
    ∑ v : Fin d, if ∀ q, Λ.pos v q ≠ p then 3 * plateau 0 (slotPhase v θ + 1 / 2) else 0

/-! ### Functions of the distance to the nearest integer -/

/-- A function of the offset from the nearest integer that vanishes before the offset jumps is
smooth. -/
theorem contDiff_comp_sub_round {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ x, 1 / 2 ≤ |x| → g x = 0) (a : ℝ) :
    ContDiff ℝ ∞ fun θ => g (θ - a - round (θ - a)) := by
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  set n := round (θ - a)
  have hsum : ContDiff ℝ ∞ fun t =>
      g (t - a - (n - 1 : ℤ)) + g (t - a - n) + g (t - a - (n + 1 : ℤ)) :=
    ((hg.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).add
      (hg.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))).add
      (hg.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))
  refine hsum.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show θ - 1 / 4 < θ by linarith)
    (show θ < θ + 1 / 4 by linarith)] with t ht
  have e0 := abs_le.1 (abs_sub_round (θ - a))
  have e1 := abs_le.1 (abs_sub_round (t - a))
  set m := round (t - a)
  have hz : ∀ j : ℤ, j ≠ m → g (t - a - j) = 0 := fun j hj => by
    refine h0 _ ?_
    have hd : (1 : ℝ) ≤ |((m : ℝ) - j)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj.symm)
    have := abs_sub_abs_le_abs_sub ((m : ℝ) - j) (-(t - a - m))
    rw [abs_neg, sub_neg_eq_add, show (m : ℝ) - j + (t - a - m) = t - a - j by ring] at this
    linarith [abs_sub_round (t - a)]
  have hm : m = n - 1 ∨ m = n ∨ m = n + 1 := by
    obtain ⟨t1, t2⟩ := ht
    have a1 : (n : ℝ) - 2 < m := by linarith
    have a2 : (m : ℝ) < n + 2 := by linarith
    have b1 : n - 2 < m := by exact_mod_cast a1
    have b2 : m < n + 2 := by exact_mod_cast a2
    omega
  rcases hm with e | e | e
  · rw [hz n (by omega), hz (n + 1) (by omega), add_zero, add_zero, e]
  · rw [hz (n - 1) (by omega), hz (n + 1) (by omega), zero_add, add_zero, e]
  · rw [hz (n - 1) (by omega), hz n (by omega), zero_add, zero_add, e]

/-- A number of absolute value below one half rounds to `0`. -/
theorem round_eq_zero_of_abs_lt {z : ℝ} (h : |z| < 1 / 2) : round z = 0 :=
  round_eq_zero_iff.2 ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2⟩

/-! ### The slots and the windows -/

/-- A turn is the middle of a slot moved by its offset, up to a whole number of turns. -/
theorem exists_eq_slotPhase (v : Fin d) (θ : ℝ) :
    ∃ n : ℤ, θ = ((v : ℕ) + 1 / 2 + slotPhase v θ) / d + n := by
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  refine ⟨round (θ - ((v : ℕ) + 1 / 2) / d), ?_⟩
  rw [slotPhase]
  field_simp
  ring

/-- An offset of less than half a turn from the middle of a slot is the slot phase. -/
theorem slotPhase_eq (v : Fin d) {y : ℝ} {n : ℤ} {θ : ℝ} (hy : |y| < d / 2)
    (hθ : θ = ((v : ℕ) + 1 / 2 + y) / d + n) : slotPhase v θ = y := by
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  have hz : θ - ((v : ℕ) + 1 / 2) / d = y / d + n := by rw [hθ]; ring
  have hr : |y / d| < 1 / 2 := by
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith
  rw [slotPhase, hz, round_add_intCast, round_eq_zero_of_abs_lt hr]
  push_cast
  field_simp
  ring

/-- Offsets less than a slot apart are in one slot. -/
theorem slot_unique {v v' : Fin d} {y y' : ℝ} {n n' : ℤ} (h : |y - y'| < 1)
    (he : ((v : ℕ) + 1 / 2 + y) / d + n = ((v' : ℕ) + 1 / 2 + y') / d + n') : v = v' := by
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  field_simp at he
  have hz : |((((v : ℕ) : ℤ) - ((v' : ℕ) : ℤ) + (d : ℤ) * (n - n') : ℤ) : ℝ)| < 1 := by
    rw [abs_lt] at h ⊢
    push_cast
    constructor <;> linarith
  have hk : ((v : ℕ) : ℤ) - ((v' : ℕ) : ℤ) + (d : ℤ) * (n - n') = 0 :=
    Int.abs_lt_one_iff.1 (by exact_mod_cast hz)
  have := v.isLt
  have := v'.isLt
  have hn : n - n' = 0 := by
    rcases lt_trichotomy (n - n') 0 with e | e | e
    · nlinarith
    · exact e
    · nlinarith
  rw [hn, mul_zero, add_zero] at hk
  exact Fin.ext (by omega)

/-- Near the time of a line the coordinate across it is the scaled signed distance in time from
it. -/
theorem windowAcross_eq (v : Fin d) (fw : Bool) (c : ℝ) (j : Fin 3) {z : ℝ} {n : ℤ} {θ : ℝ}
    (hz : |z| < 1 / 2) (hθ : θ = slotClock d v fw c (slotTime j) + z + n) :
    windowAcross v fw c j θ = z * (dirSign fw * lineSign j) * (5 * d) / c := by
  rw [windowAcross, show θ - slotClock d v fw c (slotTime j) = z + n by rw [hθ]; ring,
    round_add_intCast, round_eq_zero_of_abs_lt hz]
  push_cast
  ring

/-- The clock moves the time of a line from the middle of its slot by at most `29/120` of a slot.
-/
theorem abs_clock_shift_le (fw : Bool) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (j : Fin 3) :
    |dirSign fw * (c * (slotTime j - 1 / 2))| ≤ 29 / 120 := by
  rw [abs_mul, abs_dirSign, one_mul, abs_mul, abs_of_pos hc]
  have : |slotTime j - 1 / 2| ≤ 29 / 30 := by
    fin_cases j <;> norm_num [slotTime, abs_le]
  nlinarith [abs_nonneg (slotTime j - 1 / 2)]

/-- A slot layout with at least one strand has at least two slots. -/
theorem two_le_of_slotLayout (Λ : SlotLayout d N) (p : Fin N) : (2 : ℝ) ≤ d := by
  have h := Fin.val_ne_of_ne (Λ.fst_place_not_ne p false)
  have h1 := (Λ.place (p, false)).1.isLt
  have h2 := (Λ.place (p, !false)).1.isLt
  exact_mod_cast (show 2 ≤ d by omega)

/-- A slot with a line of the strand `p` is that of one of its two places. -/
theorem eq_place_of_pos_eq (Λ : SlotLayout d N) {v : Fin d} {q : Fin 3} {p : Fin N}
    (h : Λ.pos v q = p) : ∃ b, Λ.place (p, b) = (v, lineOfRank q) := by
  refine ⟨(Λ.place.symm (v, lineOfRank q)).2, ?_⟩
  have e : (Λ.place.symm (v, lineOfRank q)).1 = p := by
    rw [Λ.fst_place_symm, lineOfRank_involutive q, h]
  conv_lhs => rw [← e]
  exact Λ.place.apply_symm_apply _

/-- For a breadth in `(0, 1]` the narrow finger is a finger. -/
theorem isFinger_narrowFinger {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1) : IsFinger (narrowFinger k) where
  contDiff := Canon.YGraphModel.contDiff_standardFinger.comp
    ((contDiff_const.mul contDiff_id).div_const k)
  eq_line := ⟨1, fun b hb => Canon.YGraphModel.standardFinger_far (by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hk, le_div_iff₀ hk]; nlinarith)⟩
  zero_lt := by
    rw [narrowFinger, Canon.YGraphModel.standardFinger_middle (by simp)]; norm_num
  pos b hb := by
    rw [narrowFinger, Canon.YGraphModel.standardFinger_far (by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hk, le_div_iff₀ hk]; nlinarith)]
    norm_num

/-- From three quarters of the breadth on, the narrow finger is at the far end `7/3`. -/
theorem narrowFinger_far {k b : ℝ} (hk : 0 < k) (h : 3 / 4 * k ≤ |b|) :
    narrowFinger k b = 7 / 3 :=
  Canon.YGraphModel.standardFinger_far (by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hk, le_div_iff₀ hk]; linarith)

/-- The narrow finger never goes below `-3`. -/
theorem neg_three_le_narrowFinger (k b : ℝ) : -3 ≤ narrowFinger k b := by
  rw [narrowFinger, standardFinger]; linarith [(bump_mem (2 * b / k)).2]

/-- The narrow finger never goes beyond `7/3`. -/
theorem narrowFinger_le (k b : ℝ) : narrowFinger k b ≤ 7 / 3 := by
  rw [narrowFinger, standardFinger]; linarith [(bump_mem (2 * b / k)).1]

variable {Λ : SlotLayout d N} {fw : Fin d → Bool} {k c ε : ℝ} {β : Fin d × Fin 3 → ℝ}

/-- A turn in the window of a line is inside the slot of the line. -/
theorem abs_slotPhase_lt_of_window (h : IsChartData Λ fw k c ε β) (p : Fin N) (b : Bool) {θ : ℝ}
    (hw : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε) :
    |slotPhase (Λ.place (p, b)).1 θ| < 1 / 2 := by
  generalize Λ.place (p, b) = a at hw ⊢
  obtain ⟨v, j⟩ := a
  have hd := two_le_of_slotLayout Λ p
  set x := θ - slotClock d v (fw v) c (slotTime j)
  have hzb : |x - round x| * (5 * d) < ε * c := by
    have he : |windowAcross v (fw v) c j θ| = |x - round x| * (5 * d) / c := by
      rw [windowAcross, abs_div, abs_mul, abs_mul, abs_mul (dirSign _), abs_dirSign,
        abs_of_pos h.speed_pos, abs_of_nonneg (show (0 : ℝ) ≤ 5 * d by positivity)]
      fin_cases j <;> simp [lineSign, x]
    rwa [he, div_lt_iff₀ h.speed_pos] at hw
  have hy : |d * (x - round x) + dirSign (fw v) * (c * (slotTime j - 1 / 2))| < 1 / 2 := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    have := abs_clock_shift_le (fw v) h.speed_pos h.speed_le j
    nlinarith [h.window_le, h.speed_le, h.speed_pos]
  rw [slotPhase_eq v (n := round x) (hy.trans_le (by linarith)) (by
    simp only [x, slotClock]
    field_simp
    ring)]
  exact hy

/-- In one turn of a slot only the lines of this slot are near. -/
theorem eq_of_window (h : IsChartData Λ fw k c ε β) (p : Fin N) (b : Bool) {v : Fin d} {y θ : ℝ}
    {n : ℤ} (hy : |y| ≤ 1 / 2) (hθ : θ = ((v : ℕ) + 1 / 2 + y) / d + n)
    (hw : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε) :
    (Λ.place (p, b)).1 = v := by
  have hx := abs_slotPhase_lt_of_window h p b hw
  obtain ⟨m, hm⟩ := exists_eq_slotPhase (Λ.place (p, b)).1 θ
  exact slot_unique (lt_of_le_of_lt (abs_sub _ _) (by linarith)) (hm.symm.trans hθ)

/-- For chart data three quarters of the breadth is within the axial bound, which is below `3`,
and within the windows. -/
theorem three_quarters_lt_axialBound (h : IsChartData Λ fw k c ε β) :
    3 / 4 * k < k * axialBound ∧ k * axialBound < 3 ∧ 3 / 4 * k ≤ ε := by
  have := h.scale_pos
  have := h.scale_le
  have := h.scale_le_window
  norm_num [axialBound]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- In a window the radial coordinate is that of the finger. -/
theorem circleRadial_window (h : IsChartData Λ fw k c ε β) (p : Fin N) (b : Bool) {θ : ℝ}
    (hw : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε) :
    7 / 3 + circleRadial Λ fw k c p θ / ![1, 2, 2] (Λ.place (p, b)).2 =
      narrowFinger k
        (windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ) := by
  have hx := abs_slotPhase_lt_of_window h p b hw
  obtain ⟨m, hm⟩ := exists_eq_slotPhase (Λ.place (p, b)).1 θ
  have hfar : ε ≤ |windowAcross (Λ.place (p, !b)).1 (fw (Λ.place (p, !b)).1) c
      (Λ.place (p, !b)).2 θ| :=
    le_of_not_gt fun hw' => Λ.fst_place_not_ne p b (eq_of_window h p (!b) hx.le hm hw')
  have hside : ∀ v : Fin d, (∀ q, Λ.pos v q ≠ p) → plateau 0 (slotPhase v θ + 1 / 2) = 0 := by
    intro v hv
    by_contra hne
    have hne' := mt plateau_eq_zero hne
    simp only [not_or, not_le, Nat.cast_zero, sub_zero] at hne'
    obtain ⟨m', hm'⟩ := exists_eq_slotPhase v θ
    have hx' := abs_lt.1 hx
    have hvv : v = (Λ.place (p, b)).1 :=
      slot_unique (abs_lt.2 ⟨by linarith, by linarith⟩) (hm'.symm.trans hm)
    exact hv (lineOfRank (Λ.place (p, b)).2) (hvv ▸ Λ.pos_place (p, b))
  have hσ : ![1, 2, 2] (Λ.place (p, b)).2 ≠ (0 : ℝ) := by
    generalize (Λ.place (p, b)).2 = j
    fin_cases j <;> norm_num
  have hR : circleRadial Λ fw k c p θ = ![1, 2, 2] (Λ.place (p, b)).2 * (narrowFinger k
      (windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ) - 7 / 3)
      := by
    have hk := narrowFinger_far h.scale_pos ((three_quarters_lt_axialBound h).2.2.trans hfar)
    rw [circleRadial, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin d))) fun v _ => by
      split_ifs with hv
      · rw [hside v hv, mul_zero]
      · rfl, add_zero, Finset.sum_eq_single b (fun x _ hne => ?_) (by simp)]
    obtain rfl : x = !b := by cases x <;> cases b <;> simp at hne ⊢
    rw [hk, sub_self, mul_zero]
  rw [hR]
  field_simp
  ring

/-- Outside the windows the radial coordinate is not negative. -/
theorem exists_window_of_circleRadial_neg (h : IsChartData Λ fw k c ε β) {p : Fin N} {θ : ℝ}
    (hn : circleRadial Λ fw k c p θ < 0) :
    ∃ b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε := by
  by_contra hc
  push Not at hc
  refine absurd hn (not_lt.2 ?_)
  rw [circleRadial]
  refine add_nonneg (Finset.sum_nonneg fun b _ => ?_) (Finset.sum_nonneg fun v _ => ?_)
  · rw [narrowFinger_far h.scale_pos ((three_quarters_lt_axialBound h).2.2.trans (hc b)),
      sub_self, mul_zero]
  · split_ifs
    · exact mul_nonneg (by norm_num) (plateau_mem 0 _).1
    · exact le_rfl

/-- The radial coordinate of a circle has period one turn. -/
theorem periodic_circleRadial (Λ : SlotLayout d N) (fw : Fin d → Bool) (k c : ℝ) (p : Fin N) :
    Periodic (circleRadial Λ fw k c p) 1 := fun θ => by
  have key : ∀ a : ℝ, θ + 1 - a - round (θ + 1 - a) = θ - a - round (θ - a) := fun a => by
    rw [add_sub_right_comm, round_add_one]; push_cast; ring
  simp only [circleRadial, windowAcross, slotPhase, key]

/-- The radial coordinate of a circle is smooth. -/
theorem contDiff_circleRadial (h : IsChartData Λ fw k c ε β) (p : Fin N) :
    ContDiff ℝ ∞ (circleRadial Λ fw k c p) := by
  have hd := two_le_of_slotLayout Λ p
  have hd0 : (0 : ℝ) < d := by linarith
  refine (ContDiff.sum fun b _ => ?_).add (ContDiff.sum fun v _ => ?_)
  · generalize hp : Λ.place (p, b) = a
    obtain ⟨v, j⟩ := a
    have hs : |dirSign (fw v) * lineSign j| = 1 := by
      rw [abs_mul, abs_dirSign, one_mul]; fin_cases j <;> simp [lineSign]
    exact contDiff_comp_sub_round
      (g := fun x => ![1, 2, 2] j *
        (narrowFinger k (x * (dirSign (fw v) * lineSign j) * (5 * d) / c) - 7 / 3))
      (contDiff_const.mul ((((isFinger_narrowFinger h.scale_pos
        (h.scale_le.trans (by norm_num))).contDiff.comp
        (((contDiff_id.mul contDiff_const).mul contDiff_const).div_const c))).sub contDiff_const))
      (fun x hx => by
        rw [narrowFinger_far h.scale_pos, sub_self, mul_zero]
        rw [abs_div, abs_mul, abs_mul, hs, mul_one, abs_of_pos h.speed_pos,
          abs_of_nonneg (show (0 : ℝ) ≤ 5 * d by positivity), le_div_iff₀ h.speed_pos]
        nlinarith [h.scale_le, h.scale_pos, h.speed_le, h.speed_pos, abs_nonneg x])
      (slotClock d v (fw v) c (slotTime j))
  · split_ifs
    · exact contDiff_comp_sub_round (g := fun x => 3 * plateau 0 (d * x + 1 / 2))
        (contDiff_const.mul ((contDiff_plateau 0).comp
          ((contDiff_const.mul contDiff_id).add contDiff_const)))
        (fun x hx => by
          rw [plateau_eq_zero, mul_zero]
          rcases le_abs.1 hx with e | e
          · exact Or.inr (by push_cast; nlinarith)
          · exact Or.inl (by push_cast; nlinarith))
        (((v : ℕ) + 1 / 2) / d)
    · exact contDiff_const

/-- **The radial coordinate gives a curve of the plane of the strand.** -/
theorem isRingPath_circleRadial (h : IsChartData Λ fw k c ε β) (p : Fin N) :
    IsRingPath Λ fw k c ε p id (circleRadial Λ fw k c p) where
  contDiff_turn := contDiff_id
  contDiff_radial := contDiff_circleRadial h p
  turn_add_one _ := rfl
  periodic_radial := periodic_circleRadial Λ fw k c p
  window _ hs := exists_window_of_circleRadial_neg h hs
  lower s b hb := by
    simp only [id_eq] at hb ⊢
    rw [circleRadial_window h p b hb]; exact neg_three_le_narrowFinger _ _
  far s b hb hfar := by
    simp only [id_eq] at hb hfar ⊢
    rw [circleRadial_window h p b hb,
      narrowFinger_far h.scale_pos ((three_quarters_lt_axialBound h).1.le.trans hfar)]
    norm_num
  tip s b hb := by
    simp only [id_eq] at hb ⊢
    have he : 0 < ε := by linarith [h.scale_pos, h.scale_le_window]
    rw [circleRadial_window h p b (by rw [hb, abs_zero]; exact he), hb, narrowFinger,
      Canon.YGraphModel.standardFinger_middle (by simp)]
    linarith [(three_quarters_lt_axialBound h).2.1]

/-- A point of a line in space. -/
theorem frameSpace_line (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (c : ℝ) (j : Fin 3) (b : ℝ) :
    frameSpace t d v fw c (slotPoint j (7 / 3) b 0) =
      sweep (slotClock d v fw c (slotTime j + ![1, -1, 1] j * b / 5))
        (0, -((t (lineOfRank j) : ℕ) + 1 : ℝ)) := by
  rw [frameSpace, slotPoint_zero_height,
    show Canon.YGraphModel.planar j (7 / 3) b = Canon.YGraphModel.line j b from rfl, slotMap_line]
  simp only [squeezePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, turnPlane, rankMap_slotPos, spread_base,
    (clamp_props zero_le_two (by norm_num : (2 : ℝ) < 5 / 2) (0 : ℝ)).1 (by norm_num)]

/-- In a window the point of the plane of the strand is that of the window. -/
theorem ringPoint_eq_windowPoint (h : IsChartData Λ fw k c ε β) (p : Fin N) (b : Bool) {θ : ℝ}
    (hw : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 θ| < ε) :
    ringPoint Λ fw c ε p θ (circleRadial Λ fw k c p θ) =
      windowPoint (Λ.pos (Λ.place (p, b)).1) (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
        (Λ.place (p, b)).2 θ (circleRadial Λ fw k c p θ) := by
  have hx := abs_slotPhase_lt_of_window h p b hw
  obtain ⟨m, hm⟩ := exists_eq_slotPhase (Λ.place (p, b)).1 θ
  have honly : ∀ b', |windowAcross (Λ.place (p, b')).1 (fw (Λ.place (p, b')).1) c
      (Λ.place (p, b')).2 θ| < ε → b' = b := fun b' hw' => by
    have := eq_of_window h p b' hx.le hm hw'
    by_contra hne
    obtain rfl : b' = !b := by cases b' <;> cases b <;> simp at hne ⊢
    exact Λ.fst_place_not_ne p b this
  rcases lt_or_ge (circleRadial Λ fw k c p θ) 0 with hn | hn
  · cases b
    · simp only [ringPoint]
      rw [if_pos ⟨hn, hw⟩]
    · simp only [ringPoint]
      rw [if_neg fun hh => by simpa using honly false hh.2, if_pos ⟨hn, hw⟩]
  · have h0 : circleRadial Λ fw k c p θ = 0 := by
      refine le_antisymm ?_ hn
      have hσ : (0 : ℝ) < ![1, 2, 2] (Λ.place (p, b)).2 := by
        generalize (Λ.place (p, b)).2 = j
        fin_cases j <;> norm_num
      have := (circleRadial_window h p b hw).trans_le (narrowFinger_le _ _)
      by_contra hpos
      linarith [div_pos (not_le.1 hpos) hσ]
    simp only [ringPoint, h0, lt_irrefl, false_and, if_false]
    rw [windowPoint_eq_sweep _ _ _ h.speed_pos.ne' _ (by norm_num) (by norm_num)
      (hw.le.trans (h.window_le.trans (by norm_num))), Λ.pos_place]

/-- **The circle with narrow fingers is the curve of the plane of the strand.** -/
theorem circleCurve_eq_ringPoint [NeZero d] (h : IsChartData Λ fw k c ε β) (p : Fin N) (θ : ℝ) :
    circleCurve Λ.pos fw c (fun _ => fingers fun _ => narrowFinger k) p θ =
      ringPoint Λ fw c ε p θ (circleRadial Λ fw k c p θ) := by
  have hd := two_le_of_slotLayout Λ p
  have hd0 : (0 : ℝ) < d := by linarith
  have hfl : (⌊(d : ℝ) * Int.fract θ⌋₊ : ℕ) < d := (Nat.floor_lt (by positivity)).2
    (mul_lt_of_lt_one_right hd0 (Int.fract_lt_one θ))
  set v : Fin d := ⟨⌊(d : ℝ) * Int.fract θ⌋₊, hfl⟩
  have hv : ((v : ℕ) : ℝ) ≤ d * Int.fract θ := Nat.floor_le (by positivity)
  have hv' : (d : ℝ) * Int.fract θ < (v : ℕ) + 1 := Nat.lt_floor_add_one _
  set s := (d : ℝ) * Int.fract θ - (v : ℕ)
  have hy : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨n, hθ⟩ : ∃ n : ℤ, θ = ((v : ℕ) + 1 / 2 + (s - 1 / 2)) / d + n := by
    refine ⟨⌊θ⌋, ?_⟩
    have := Int.fract_add_floor θ
    rw [show ((v : ℕ) : ℝ) + 1 / 2 + (s - 1 / 2) = d * Int.fract θ by ring,
      mul_div_cancel_left₀ _ hd0.ne']
    linarith
  by_cases hp : ∃ q, Λ.pos v q = p
  · obtain ⟨q, hq⟩ := hp
    obtain ⟨b, hb⟩ := eq_place_of_pos_eq Λ hq
    set S := localTime (fw v) c s with hS
    set j := lineOfRank q
    conv_lhs => rw [← hq, circleCurve_of_mem (Λ.mono v).injective fw c _ q hv hv']
    set w := lineParam j S
    set z := (s - 1 / 2 - dirSign (fw v) * (c * (slotTime j - 1 / 2))) / d
    have hz : |z| < 1 / 2 := by
      rw [abs_div, abs_of_pos hd0, div_lt_iff₀ hd0]
      refine (abs_sub _ _).trans_lt ?_
      linarith [abs_clock_shift_le (fw v) h.speed_pos h.speed_le j]
    have hw : windowAcross v (fw v) c j θ = w := by
      rw [windowAcross_eq v (fw v) c j hz (n := n) (by
        rw [hθ]; simp only [z, slotClock]; field_simp; ring)]
      have hc := h.speed_pos.ne'
      simp only [z, w, lineParam, hS, localTime, lineSign]
      have : dirSign (fw v) * dirSign (fw v) = 1 := by cases fw v <;> simp [dirSign]
      field_simp
      linear_combination (-(2 * slotTime j - 1) * c * ![1, -1, 1] j) * this
    show frameSpace (Λ.pos v) d v (fw v) c (slotPoint j (narrowFinger k w) w 0) = _
    rcases lt_or_ge |w| ε with hwin | hwin
    · have hwb : |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
          (Λ.place (p, b)).2 θ| < ε := by rw [hb, hw]; exact hwin
      rw [ringPoint_eq_windowPoint h p b hwb, windowPoint, circleRadial_window h p b hwb, hb]
      simp only [hw, j]
    · rw [narrowFinger_far h.scale_pos ((three_quarters_lt_axialBound h).2.2.trans hwin),
        frameSpace_line]
      have hclock : slotClock d v (fw v) c (slotTime j + ![1, -1, 1] j * w / 5) =
          θ - n := by
        have hsgn : (![1, -1, 1] : Fin 3 → ℝ) j * ![1, -1, 1] j = 1 := lineSign_mul_self j
        have e : slotTime j + ![1, -1, 1] j * w / 5 = S := by
          simp only [w, lineParam]
          linear_combination (S - slotTime j) * hsgn
        have hds : dirSign (fw v) * dirSign (fw v) = 1 := by cases fw v <;> simp [dirSign]
        rw [e, hS]
        conv_rhs => rw [hθ]
        simp only [slotClock, localTime]
        have hc := h.speed_pos.ne'
        field_simp
        linear_combination (2 * s - 1) * hds
      rw [hclock, show θ - (n : ℝ) = θ + ((-n : ℤ) : ℝ) by push_cast; ring,
        Canon.StrandSystem.sweep_add_int, lineOfRank_involutive q, hq]
      have hno : ∀ b', ε ≤ |windowAcross (Λ.place (p, b')).1 (fw (Λ.place (p, b')).1) c
          (Λ.place (p, b')).2 θ| := by
        intro b'
        refine le_of_not_gt fun hw' => ?_
        have e := eq_of_window h p b' hy hθ hw'
        rcases eq_or_ne b' b with rfl | hne
        · rw [hb, hw] at hw'; linarith
        · obtain rfl : b' = !b := by cases b' <;> cases b <;> simp at hne ⊢
          exact Λ.fst_place_not_ne p b (e.trans (congrArg Prod.fst hb).symm)
      have hR : circleRadial Λ fw k c p θ = 0 := by
        rw [circleRadial, Finset.sum_eq_zero fun b' _ => by
          rw [narrowFinger_far h.scale_pos ((three_quarters_lt_axialBound h).2.2.trans (hno b')),
            sub_self, mul_zero], zero_add]
        refine Finset.sum_eq_zero fun v' _ => ?_
        split_ifs with hv''
        · obtain ⟨m, hm⟩ := exists_eq_slotPhase v' θ
          rw [plateau_eq_zero, mul_zero]
          by_contra hne
          simp only [not_or, not_le, Nat.cast_zero, sub_zero] at hne
          obtain ⟨y1, y2⟩ := abs_le.1 hy
          exact hv'' q ((slot_unique (abs_lt.2 ⟨by linarith, by linarith⟩)
            (hm.symm.trans hθ)) ▸ hq)
        · rfl
      simp [ringPoint, hR]
  · push Not at hp
    rw [circleCurve_of_ne hp fw c _ hv hv']
    have hno : ∀ b', ε ≤ |windowAcross (Λ.place (p, b')).1 (fw (Λ.place (p, b')).1) c
        (Λ.place (p, b')).2 θ| := fun b' => le_of_not_gt fun hw' =>
      hp (lineOfRank (Λ.place (p, b')).2) (eq_of_window h p b' hy hθ hw' ▸ Λ.pos_place (p, b'))
    have hR : circleRadial Λ fw k c p θ = 3 * plateau 0 s := by
      rw [circleRadial, Finset.sum_eq_zero fun b' _ => by
        rw [narrowFinger_far h.scale_pos ((three_quarters_lt_axialBound h).2.2.trans (hno b')),
          sub_self, mul_zero], zero_add, Finset.sum_eq_single v (fun v' _ hne => ?_) (by simp),
        if_pos hp, slotPhase_eq v (hy.trans_lt (by linarith)) hθ, sub_add_cancel]
      split_ifs
      · obtain ⟨m, hm⟩ := exists_eq_slotPhase v' θ
        rw [plateau_eq_zero, mul_zero]
        by_contra hn
        simp only [not_or, not_le, Nat.cast_zero, sub_zero] at hn
        obtain ⟨y1, y2⟩ := abs_le.1 hy
        exact hne (slot_unique (abs_lt.2 ⟨by linarith, by linarith⟩) (hm.symm.trans hθ))
      · rfl
    have hnn : ¬circleRadial Λ fw k c p θ < 0 :=
      not_lt.2 (hR ▸ mul_nonneg (by norm_num) (plateau_mem 0 _).1)
    simp only [ringPoint, hnn, false_and, if_false]
    rw [hR]
    rfl

end Manifold3.GraphLink

end
