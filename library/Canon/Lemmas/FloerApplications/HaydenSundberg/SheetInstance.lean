/-
The numbers of the sheet model of the cork-built pair, and its two placements.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.FingerPath
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The sheet of the pair

The sheet sweeps over the sites of the two saddles and over the two doubled strands that the
fingers go round, and it is behind the diagram everywhere else.  Each placement moves one bore: it
shrinks it, runs it behind the diagram to its strand, round it and back, and turns it twice; the
other bore stays.  All the conditions on the numbers are checked by comparisons in the plane.

## Main definitions and results

* `FarFloer.HaydenSundberg.pairSheet`, `FarFloer.HaydenSundberg.pairSheet_isGood`;
* `FarFloer.HaydenSundberg.pairMoves`: the moves of the bores for each of the two sides.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- The smooth rise from `0` at `a` to `1` at `b`. -/
def rise (a b t : ℝ) : ℝ :=
  1 - hump a b t

/-- The rise is smooth. -/
theorem contDiff_rise {a b : ℝ} : ContDiff ℝ ∞ (rise a b) :=
  contDiff_const.sub contDiff_hump

/-- The sheet of the pair: it ascends over the two sites and the finger of the band and descends
over the finger of the arch. -/
def pairX (y : ℝ) : ℝ :=
  350 - 200 * rise 801 809 y + 400 * rise 820 830 y + 200 * rise 3001 3009 y -
    417 * rise 3100 3110 y + 137 * rise 3245 3255 y - 520 * rise 3400 3410 y +
    600 * rise 3545 3555 y

/-- One on a window round each of the two sites and the two fingers. -/
def pairLobes (y : ℝ) : ℝ :=
  hump 30 64 ((y - 805) ^ 2) + hump 30 64 ((y - 3005) ^ 2) + hump 20 36 ((y - 3550) ^ 2) +
    hump 20 36 ((y - 3250) ^ 2)

/-- **The sheet model of the pair.** -/
def pairSheet : SheetData where
  X := pairX
  ε := 1
  mid := 2150
  len := 3500
  L y := -10 + 6 * pairLobes y
  B y := 2 + 8 * pairLobes y
  centre := ![(805, 0), (3005, 0), (3550, 0), (3250, 0)]
  axes := ![(11/5, 3/2), (11/5, 3/2), (2, 1/2), (2, 1/2)]

/-- The lobes are not negative. -/
theorem pairLobes_nonneg (y : ℝ) : 0 ≤ pairLobes y := by
  have h := hump_nonneg
  exact add_nonneg (add_nonneg (add_nonneg (h _ _ _) (h _ _ _)) (h _ _ _)) (h _ _ _)

/-- The lobes are smooth. -/
theorem contDiff_pairLobes : ContDiff ℝ ∞ pairLobes :=
  (((contDiff_hump.comp ((contDiff_id.sub contDiff_const).pow 2)).add
    (contDiff_hump.comp ((contDiff_id.sub contDiff_const).pow 2))).add
    (contDiff_hump.comp ((contDiff_id.sub contDiff_const).pow 2))).add
    (contDiff_hump.comp ((contDiff_id.sub contDiff_const).pow 2))

/-- On the plateau of a window the lobes are one. -/
theorem pairLobes_eq_one {y : ℝ} (h : (y - 805) ^ 2 ≤ 30 ∨ (y - 3005) ^ 2 ≤ 30 ∨
    (y - 3550) ^ 2 ≤ 20 ∨ (y - 3250) ^ 2 ≤ 20) : pairLobes y = 1 := by
  rcases h with h | h | h | h
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_of_sq_le_sq (b := 6) (h.trans (by norm_num)) (by norm_num))
    rw [pairLobes, hump_eq_one (by norm_num) h, hump_eq_zero (by norm_num) (by nlinarith),
      hump_eq_zero (by norm_num) (by nlinarith), hump_eq_zero (by norm_num) (by nlinarith)]
    norm_num
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_of_sq_le_sq (b := 6) (h.trans (by norm_num)) (by norm_num))
    rw [pairLobes, hump_eq_zero (by norm_num) (by nlinarith), hump_eq_one (by norm_num) h,
      hump_eq_zero (by norm_num) (by nlinarith), hump_eq_zero (by norm_num) (by nlinarith)]
    norm_num
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_of_sq_le_sq (b := 5) (h.trans (by norm_num)) (by norm_num))
    rw [pairLobes, hump_eq_zero (by norm_num) (by nlinarith),
      hump_eq_zero (by norm_num) (by nlinarith), hump_eq_one (by norm_num) h,
      hump_eq_zero (by norm_num) (by nlinarith)]
    norm_num
  · obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_le_of_sq_le_sq (b := 5) (h.trans (by norm_num)) (by norm_num))
    rw [pairLobes, hump_eq_zero (by norm_num) (by nlinarith),
      hump_eq_zero (by norm_num) (by nlinarith), hump_eq_zero (by norm_num) (by nlinarith),
      hump_eq_one (by norm_num) h]
    norm_num

/-- Where the lobes stand the domain reaches from behind the diagram to above it. -/
theorem outerQ_le_one_of_window {v : ℝ × ℝ} (hy : 799 ≤ v.1 ∧ v.1 ≤ 3555)
    (hw : pairLobes v.1 = 1) (hz : -11 ≤ v.2 ∧ v.2 ≤ 17/4) : pairSheet.outerQ v ≤ 1 := by
  simp only [SheetData.outerQ, pairSheet, hw]
  have h₁ : ((v.1 - 2150) / 3500) ^ 2 ≤ 17/100 := by
    rw [div_pow, div_le_iff₀ (by norm_num)]
    nlinarith [hy.1, hy.2]
  have h₂ : ((v.2 - (-10 + 6 * (1 : ℝ))) / (2 + 8 * (1 : ℝ))) ^ 2 ≤ 70/100 := by
    rw [div_pow, div_le_iff₀ (by norm_num)]
    nlinarith [hz.1, hz.2]
  linarith

/-- Behind the diagram the domain is a band. -/
theorem outerQ_le_one_of_band {v : ℝ × ℝ} (hy : 799 ≤ v.1 ∧ v.1 ≤ 3555)
    (hz : -11 ≤ v.2 ∧ v.2 ≤ -39/4) : pairSheet.outerQ v ≤ 1 := by
  simp only [SheetData.outerQ, pairSheet]
  have hw := pairLobes_nonneg v.1
  set w := pairLobes v.1
  have h₁ : ((v.1 - 2150) / 3500) ^ 2 ≤ 17/100 := by
    rw [div_pow, div_le_iff₀ (by norm_num)]
    nlinarith [hy.1, hy.2]
  have ha : |(v.2 - (-10 + 6 * w)) / (2 + 8 * w)| ≤ 3/4 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 + 8 * w by linarith),
      div_le_iff₀ (by linarith), abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have h₂ := mul_self_le_mul_self (abs_nonneg _) ha
  rw [abs_mul_abs_self, ← pow_two] at h₂
  linarith

/-- A point far from a centre in one coordinate is outside that hole. -/
theorem four_le_holeQ {i : Fin 4} {v : ℝ × ℝ}
    (h : 2 * (pairSheet.axes i).1 ≤ |v.1 - (pairSheet.centre i).1| ∨
      2 * (pairSheet.axes i).2 ≤ |v.2 - (pairSheet.centre i).2|) :
    4 ≤ pairSheet.holeQ i v := by
  have key : ∀ {a x : ℝ}, 0 < a → 2 * a ≤ |x| → 4 ≤ (x / a) ^ 2 := fun {a x} ha hx => by
    have h2 : 2 ≤ |x / a| := by rwa [abs_div, abs_of_pos ha, le_div_iff₀ ha]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ |x / a| ^ 2 := pow_le_pow_left₀ zero_le_two h2 2
      _ = (x / a) ^ 2 := sq_abs _
  have hpos : 0 < (pairSheet.axes i).1 ∧ 0 < (pairSheet.axes i).2 := by
    fin_cases i <;> simp [pairSheet]
  rw [SheetData.holeQ]
  rcases h with h | h
  · exact (key hpos.1 h).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (key hpos.2 h).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The points of a hole are near its centre in both coordinates. -/
theorem near_of_holeQ_lt {i : Fin 4} {v : ℝ × ℝ} (h : pairSheet.holeQ i v < 4) :
    |v.1 - (pairSheet.centre i).1| < 2 * (pairSheet.axes i).1 ∧
      |v.2 - (pairSheet.centre i).2| < 2 * (pairSheet.axes i).2 :=
  ⟨lt_of_not_ge fun h' => not_le.2 h (four_le_holeQ (Or.inl h')),
    lt_of_not_ge fun h' => not_le.2 h (four_le_holeQ (Or.inr h'))⟩

/-- The holes in numbers. -/
theorem hole_bounds {i : Fin 4} {v : ℝ × ℝ} (h : pairSheet.holeQ i v < 4) :
    i = 0 ∧ (|v.1 - 805| < 22/5 ∧ |v.2| < 3) ∨ i = 1 ∧ (|v.1 - 3005| < 22/5 ∧ |v.2| < 3) ∨
      i = 2 ∧ (|v.1 - 3550| < 4 ∧ |v.2| < 1) ∨ i = 3 ∧ (|v.1 - 3250| < 4 ∧ |v.2| < 1) := by
  have := near_of_holeQ_lt h
  fin_cases i <;> simp [pairSheet] at this ⊢ <;> norm_num at this ⊢ <;> exact this

/-- **The numbers satisfy the conditions.** -/
theorem pairSheet_isGood : pairSheet.IsGood where
  contDiff_X := by
    have h := fun a b : ℝ => (contDiff_rise (a := a) (b := b))
    exact ((((((contDiff_const.sub (contDiff_const.mul (h _ _))).add
      (contDiff_const.mul (h _ _))).add (contDiff_const.mul (h _ _))).sub
      (contDiff_const.mul (h _ _))).add (contDiff_const.mul (h _ _))).sub
      (contDiff_const.mul (h _ _))).add (contDiff_const.mul (h _ _))
  ε_pos := one_pos
  len_pos := by norm_num [pairSheet]
  contDiff_L := contDiff_const.add (contDiff_const.mul contDiff_pairLobes)
  contDiff_B := contDiff_const.add (contDiff_const.mul contDiff_pairLobes)
  B_pos y := by
    show (0 : ℝ) < 2 + 8 * pairLobes y
    linarith [pairLobes_nonneg y]
  axes_pos i := by fin_cases i <;> simp [pairSheet]
  inside i v h := by
    obtain ⟨-, hy, hz⟩ | ⟨-, hy, hz⟩ | ⟨-, hy, hz⟩ | ⟨-, hy, hz⟩ := hole_bounds h <;>
      rw [abs_lt] at hy hz
    · exact outerQ_le_one_of_window ⟨by linarith, by linarith⟩
        (pairLobes_eq_one (Or.inl (by nlinarith))) ⟨by linarith, by linarith⟩
    · exact outerQ_le_one_of_window ⟨by linarith, by linarith⟩
        (pairLobes_eq_one (Or.inr (Or.inl (by nlinarith)))) ⟨by linarith, by linarith⟩
    · exact outerQ_le_one_of_window ⟨by linarith, by linarith⟩
        (pairLobes_eq_one (Or.inr (Or.inr (Or.inl (by nlinarith))))) ⟨by linarith, by linarith⟩
    · exact outerQ_le_one_of_window ⟨by linarith, by linarith⟩
        (pairLobes_eq_one (Or.inr (Or.inr (Or.inr (by nlinarith))))) ⟨by linarith, by linarith⟩
  apart i j v hi hj := by
    obtain ⟨rfl, hy, -⟩ | ⟨rfl, hy, -⟩ | ⟨rfl, hy, -⟩ | ⟨rfl, hy, -⟩ := hole_bounds hi <;>
      obtain ⟨rfl, hy', -⟩ | ⟨rfl, hy', -⟩ | ⟨rfl, hy', -⟩ | ⟨rfl, hy', -⟩ := hole_bounds hj <;>
      first
      | rfl
      | (rw [abs_lt] at hy hy'; linarith)

/-! ### The moves -/

/-- The height in the plane of the centre of the bore that a side moves: the band for the first
side, the arch for the second. -/
def movingCentre : Fin 2 → ℝ :=
  ![3250, 3550]

/-- The height of the finger of that bore. -/
def fingerCentre : Fin 2 → ℝ :=
  ![3005, 805]

/-- The bore that a side moves. -/
def movingBore : Fin 2 → Fin 2 :=
  ![1, 0]

/-- The corners of the path of that bore: behind the diagram to the window, round the strand and
back, a little further behind than on the way out. -/
def fingerPoint (s : Fin 2) : ℕ → ℂ
  | 1 => ⟨movingCentre s, -10⟩
  | 2 => ⟨fingerCentre s - 5, -10⟩
  | 3 => ⟨fingerCentre s - 5, 4⟩
  | 4 => ⟨fingerCentre s + 5, 4⟩
  | 5 => ⟨fingerCentre s + 5, -21/2⟩
  | 6 => ⟨movingCentre s, -21/2⟩
  | _ => ⟨movingCentre s, 0⟩

/-- The translation of the moving bore at the height `t` over the sheet. -/
def fingerShift (s : Fin 2) (t : ℝ) : ℂ :=
  polyRun (fingerPoint s) 7 (35/8 * (t + 4/5)) - ⟨movingCentre s, 0⟩

/-- The scale of the moving bore. -/
def fingerScale (t : ℝ) : ℝ :=
  1 - 19/20 * (hump (9/10) 1 t - hump (-1) (-4/5) t)

/-- The turns of the moving bore. -/
def fingerTurn (t : ℝ) : ℝ :=
  4 * Real.pi * rise (4/5) (9/10) t

/-- The scale lies in `[1/20, 1]`. -/
theorem fingerScale_mem (t : ℝ) : 1/20 ≤ fingerScale t ∧ fingerScale t ≤ 1 := by
  rw [fingerScale]
  rcases le_total t (9/10) with h | h
  · rw [hump_eq_one (by norm_num) h]
    have := hump_nonneg (-1) (-4/5) t
    have := hump_le_one (-1) (-4/5) t
    constructor <;> linarith
  · rw [hump_eq_zero (a := -1) (by norm_num) (show -4/5 ≤ t by linarith)]
    have := hump_nonneg (9/10) 1 t
    have := hump_le_one (9/10) 1 t
    constructor <;> linarith

/-- Outside the middle the bore is in place up to its scale. -/
theorem finger_still {s : Fin 2} {t : ℝ} (h : t ≤ -4/5 ∨ 9/10 ≤ t) :
    fingerShift s t = 0 ∧ exp ((fingerTurn t : ℂ) * I) = 1 := by
  rcases h with h | h
  · refine ⟨?_, ?_⟩
    · rw [fingerShift, polyRun_of_nonpos (by linarith)]
      exact sub_self _
    · rw [fingerTurn, rise, hump_eq_one (by norm_num) (by linarith)]
      simp
  · refine ⟨?_, ?_⟩
    · rw [fingerShift, polyRun_of_le (by push_cast; linarith)]
      exact sub_self _
    · rw [fingerTurn, rise, hump_eq_zero (by norm_num) h]
      refine Eq.trans ?_ (exp_int_mul_two_pi_mul_I 2)
      congr 1
      push_cast
      ring

/-- Far out it is in place. -/
theorem fingerScale_eq_one {t : ℝ} (h : 1 ≤ t ^ 2) : fingerScale t = 1 := by
  rw [fingerScale]
  rcases le_or_gt t 0 with h' | h'
  · have : t ≤ -1 := by nlinarith
    rw [hump_eq_one (by norm_num) (by linarith), hump_eq_one (by norm_num) this]
    ring
  · have : 1 ≤ t := by nlinarith
    rw [hump_eq_zero (by norm_num) this, hump_eq_zero (by norm_num) (by linarith)]
    ring

/-- In the middle the scale is small. -/
theorem fingerScale_middle {t : ℝ} (h₀ : -4/5 ≤ t) (h₁ : t ≤ 9/10) : fingerScale t = 1/20 := by
  rw [fingerScale, hump_eq_one (by norm_num) h₁, hump_eq_zero (by norm_num) h₀]
  norm_num

/-- The corners of every segment of the path, in numbers. -/
theorem exists_box_of_mem_segment {s : Fin 2} {k : ℕ} (hk : k < 7) {x : ℂ}
    (hx : x ∈ segment ℝ (fingerPoint s k) (fingerPoint s (k + 1))) :
    (x.re = movingCentre s ∧ -21/2 ≤ x.im ∧ x.im ≤ 0) ∨
      ((x.im = -10 ∨ x.im = -21/2) ∧ fingerCentre s - 5 ≤ x.re ∧ x.re ≤ movingCentre s) ∨
      ((x.re = fingerCentre s - 5 ∨ x.re = fingerCentre s + 5) ∧ -21/2 ≤ x.im ∧ x.im ≤ 4) ∨
      (x.im = 4 ∧ fingerCentre s - 5 ≤ x.re ∧ x.re ≤ fingerCentre s + 5) := by
  have hle : fingerCentre s + 5 ≤ movingCentre s := by
    fin_cases s <;> norm_num [fingerCentre, movingCentre]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have hcomb : ∀ c : ℝ, a * c + b * c = c := fun c => by rw [← add_mul, hab, one_mul]
  have hbetween : ∀ {c d : ℝ}, c ≤ d →
      (c ≤ a * c + b * d ∧ a * c + b * d ≤ d) ∧ c ≤ a * d + b * c ∧ a * d + b * c ≤ d := by
    intro c d h
    have h₁ := mul_le_mul_of_nonneg_left h ha
    have h₂ := mul_le_mul_of_nonneg_left h hb
    have h₃ := hcomb c
    have h₄ := hcomb d
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hlow : fingerCentre s - 5 ≤ fingerCentre s + 5 := by linarith
  obtain ⟨hA, hA'⟩ := hbetween (show fingerCentre s - 5 ≤ movingCentre s by linarith)
  obtain ⟨hB, -⟩ := hbetween hlow
  obtain ⟨hC, -⟩ := hbetween hle
  interval_cases k <;> simp only [fingerPoint, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  · exact Or.inl ⟨hcomb _, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨Or.inl (hcomb _), hA'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl (hcomb _), by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hcomb _, hB⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (hcomb _), by linarith, by linarith⟩))
  · exact Or.inr (Or.inl ⟨Or.inr (hcomb _), by linarith [hC.1], hC.2⟩)
  · exact Or.inl ⟨hcomb _, by linarith, by linarith⟩

/-- The index of the hole of the bore that stays. -/
theorem boreHole_of_ne {s i : Fin 2} (h : i ≠ movingBore s) :
    SheetData.boreHole i = ![2, 3] s := by
  fin_cases s <;> fin_cases i <;> simp [movingBore, SheetData.boreHole] at h ⊢

/-- A point above, below or beside the holes of the two sites and of the bore that stays is off
them. -/
theorem off_holes {s : Fin 2} {q : ℂ}
    (h₀ : 805 + 22/5 ≤ q.re ∨ q.re + 22/5 ≤ 805 ∨ 3 ≤ |q.im|)
    (h₁ : 3005 + 22/5 ≤ q.re ∨ q.re + 22/5 ≤ 3005 ∨ 3 ≤ |q.im|)
    (h₂ : (![3550, 3250] s : ℝ) + 22/5 ≤ q.re ∨ q.re + 22/5 ≤ ![3550, 3250] s ∨ 3 ≤ |q.im|) :
    4 ≤ pairSheet.holeQ 0 (planePoint q) ∧ 4 ≤ pairSheet.holeQ 1 (planePoint q) ∧
      4 ≤ pairSheet.holeQ (![2, 3] s) (planePoint q) := by
  have key : ∀ (i : Fin 4) (c : ℝ), pairSheet.centre i = (c, 0) →
      c + 22/5 ≤ q.re ∨ q.re + 22/5 ≤ c ∨ 3 ≤ |q.im| →
        4 ≤ pairSheet.holeQ i (planePoint q) := fun i c hc h => by
    have hax : 2 * (pairSheet.axes i).1 ≤ 22/5 ∧ 2 * (pairSheet.axes i).2 ≤ 3 := by
      fin_cases i <;> simp [pairSheet] <;> norm_num
    refine four_le_holeQ ?_
    rw [hc]
    rcases h with h | h | h
    · exact Or.inl (hax.1.trans (le_abs.2 (Or.inl (by simp [planePoint]; linarith))))
    · exact Or.inl (hax.1.trans (le_abs.2 (Or.inr (by simp [planePoint]; linarith))))
    · exact Or.inr (hax.2.trans (h.trans_eq (by simp [planePoint])))
  refine ⟨key 0 805 rfl h₀, key 1 3005 rfl h₁, key _ _ ?_ h₂⟩
  fin_cases s <;> rfl

/-- **The path is safe**: the points near it lie in the middle of the thin sheet, off the bore
that stays. -/
theorem finger_safe {s : Fin 2} {t : ℝ} {q : ℂ}
    (hq : ‖q - polyRun (fingerPoint s) 7 t‖ ≤ 1/4) :
    pairSheet.outerQ (planePoint q) ≤ 1 ∧ 4 ≤ pairSheet.holeQ 0 (planePoint q) ∧
      4 ≤ pairSheet.holeQ 1 (planePoint q) ∧ 4 ≤ pairSheet.holeQ (![2, 3] s) (planePoint q) := by
  obtain ⟨k, hk, hseg⟩ := polyRun_mem_segment (v := fingerPoint s) (by norm_num : 0 < 7) t
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 ((abs_re_le_norm _).trans hq)
  obtain ⟨hz₁, hz₂⟩ := abs_le.1 ((abs_im_le_norm _).trans hq)
  set x := polyRun (fingerPoint s) 7 t
  rw [sub_re] at hy₁ hy₂
  rw [sub_im] at hz₁ hz₂
  have hmc : movingCentre s = ![3250, 3550] s := rfl
  have hfc : fingerCentre s = ![3005, 805] s := rfl
  rcases exists_box_of_mem_segment hk hseg with ⟨e, f₁, f₂⟩ | ⟨e, f₁, f₂⟩ | ⟨e, f₁, f₂⟩ |
    ⟨e, f₁, f₂⟩
  · rw [hmc] at e
    have hy : 799 ≤ q.re ∧ q.re ≤ 3555 := by fin_cases s <;> simp at e <;> constructor <;> linarith
    refine ⟨outerQ_le_one_of_window hy (pairLobes_eq_one ?_) ⟨?_, ?_⟩,
      off_holes (Or.inl ?_) (Or.inl ?_) ?_⟩
    · fin_cases s <;> simp at e
      · exact Or.inr (Or.inr (Or.inr (show (q.re - 3250) ^ 2 ≤ 20 by nlinarith)))
      · exact Or.inr (Or.inr (Or.inl (show (q.re - 3550) ^ 2 ≤ 20 by nlinarith)))
    · show -11 ≤ q.im
      linarith
    · show q.im ≤ 17/4
      linarith
    · fin_cases s <;> simp at e <;> linarith
    · fin_cases s <;> simp at e <;> linarith
    · fin_cases s <;> simp at e ⊢
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
  · rw [hfc] at f₁
    rw [hmc] at f₂
    have hy : 799 ≤ q.re ∧ q.re ≤ 3555 := by
      fin_cases s <;> simp at f₁ f₂ <;> constructor <;> linarith
    have he : -21/2 ≤ x.im ∧ x.im ≤ -10 := by rcases e with e | e <;> constructor <;> linarith
    have him : 3 ≤ |q.im| := le_abs.2 (Or.inr (by linarith))
    exact ⟨outerQ_le_one_of_band hy ⟨show -11 ≤ q.im by linarith,
      show q.im ≤ -39/4 by linarith⟩, off_holes (Or.inr (Or.inr him)) (Or.inr (Or.inr him))
      (Or.inr (Or.inr him))⟩
  · rw [hfc] at e
    have hw : (q.re - ![3005, 805] s) ^ 2 ≤ 30 := by rcases e with e | e <;> nlinarith
    have hf : 22/5 ≤ |q.re - ![3005, 805] s| := by
      rcases e with e | e
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    have hn := abs_le.1 (abs_le_of_sq_le_sq (b := 6) (hw.trans (by norm_num)) (by norm_num))
    have hy : 799 ≤ q.re ∧ q.re ≤ 3555 := by
      fin_cases s <;> simp at hn <;> constructor <;> linarith [hn.1, hn.2]
    refine ⟨outerQ_le_one_of_window hy (pairLobes_eq_one ?_) ⟨?_, ?_⟩, off_holes ?_ ?_ ?_⟩
    · fin_cases s <;> simp at hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inl hw
    · show -11 ≤ q.im
      linarith
    · show q.im ≤ 17/4
      linarith
    · fin_cases s <;> simp at hn hf
      · exact Or.inl (by linarith [hn.1])
      · rcases le_abs.1 hf with h | h
        exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith))]
    · fin_cases s <;> simp at hn hf
      · rcases le_abs.1 hf with h | h
        exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith))]
      · exact Or.inr (Or.inl (by linarith [hn.2]))
    · fin_cases s <;> simp at hn ⊢ <;> exact Or.inr (Or.inl (by linarith [hn.2]))
  · rw [hfc] at f₁ f₂
    have hy : 799 ≤ q.re ∧ q.re ≤ 3555 := by
      fin_cases s <;> simp at f₁ f₂ <;> constructor <;> linarith
    have him : 3 ≤ |q.im| := le_abs.2 (Or.inl (by linarith))
    refine ⟨outerQ_le_one_of_window hy (pairLobes_eq_one ?_) ⟨?_, ?_⟩,
      off_holes (Or.inr (Or.inr him)) (Or.inr (Or.inr him)) (Or.inr (Or.inr him))⟩
    · fin_cases s <;> simp at f₁ f₂
      · exact Or.inr (Or.inl (show (q.re - 3005) ^ 2 ≤ 30 by nlinarith))
      · exact Or.inl (show (q.re - 805) ^ 2 ≤ 30 by nlinarith)
    · show -11 ≤ q.im
      linarith
    · show q.im ≤ 17/4
      linarith

/-- The centres of the bores in the plane. -/
def boreCentre : Fin 2 → ℂ :=
  ![⟨3550, 0⟩, ⟨3250, 0⟩]

/-- The image of a point of a bore is a point of the bore, or it lies near the path in the middle
and off the other bore. -/
theorem finger_image {s i : Fin 2} {t : ℝ} {q : ℂ}
    (hq : pairSheet.holeQ (SheetData.boreHole i) (planePoint q) < 4) :
    let p := (fibreMove (boreCentre i)
      (fun u => if i = movingBore s then fingerShift s u else 0)
      (fun u => if i = movingBore s then fingerScale u else 1)
      (fun u => if i = movingBore s then fingerTurn u else 0) (t, q)).2
    pairSheet.holeQ (SheetData.boreHole i) (planePoint p) < 4 ∨
      (pairSheet.corePlanar (planePoint p) = 1 ∧
        ∀ j, i ≠ j → 4 ≤ pairSheet.holeQ (SheetData.boreHole j) (planePoint p)) := by
  intro p
  by_cases hi : i = movingBore s
  swap
  · have hp : p = q := by simp [p, fibreMove, hi]
    exact Or.inl (hp ▸ hq)
  have hp : p = boreCentre i + fingerShift s t +
      (fingerScale t : ℂ) * exp ((fingerTurn t : ℂ) * I) * (q - boreCentre i) := by
    simp [p, fibreMove, hi]
  have hc : boreCentre i = ⟨movingCentre s, 0⟩ := by
    subst hi; fin_cases s <;> rfl
  obtain ⟨hr₀, hr₁⟩ := fingerScale_mem t
  by_cases hmid : -4/5 < t ∧ t < 9/10
  · refine Or.inr ?_
    have hn : ‖q - boreCentre i‖ ≤ 5 := by
      have hb := hole_bounds hq
      subst hi
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      fin_cases s <;> simp [movingBore, SheetData.boreHole, boreCentre, planePoint] at hb ⊢ <;>
        linarith [hb.1, hb.2]
    have hd : ‖p - polyRun (fingerPoint s) 7 (35/8 * (t + 4/5))‖ ≤ 1/4 := by
      have : p - polyRun (fingerPoint s) 7 (35/8 * (t + 4/5)) =
          (fingerScale t : ℂ) * exp ((fingerTurn t : ℂ) * I) * (q - boreCentre i) := by
        rw [hp, fingerShift, ← hc]
        ring
      rw [this, norm_mul, norm_mul, norm_real, norm_exp_ofReal_mul_I, Real.norm_eq_abs,
        fingerScale_middle hmid.1.le hmid.2.le, abs_of_pos (by norm_num), mul_one]
      linarith
    obtain ⟨h₁, h₂, h₃, h₄⟩ := finger_safe hd
    refine ⟨holed_eq_one (by norm_num) (fun _ => by norm_num) h₁ fun j => ?_, fun j hj => ?_⟩
    · fin_cases j
      exacts [h₂, h₃]
    · rw [boreHole_of_ne (s := s) (hi ▸ hj.symm)]
      exact h₄
  · obtain ⟨hl, he⟩ := finger_still (s := s) (t := t) (by
      rcases not_and_or.1 hmid with h | h
      exacts [Or.inl (not_lt.1 h), Or.inr (not_lt.1 h)])
    refine Or.inl (lt_of_le_of_lt ?_ hq)
    rw [hp, hl, he]
    have hcc : pairSheet.centre (SheetData.boreHole i) = planePoint (boreCentre i) := by
      fin_cases i <;> rfl
    simp only [SheetData.holeQ, hcc, planePoint, add_zero, mul_one, add_re, add_im, mul_re,
      mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, sub_zero,
      add_sub_cancel_left, mul_div_assoc]
    rw [mul_pow, mul_pow, ← mul_add]
    exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (pow_le_one₀ (by linarith) hr₁)

/-- **The moves of the bores of side `s`**: the band moves on the first, the arch on the second,
the other bore stays. -/
def pairMoves (s : Fin 2) : BoreMoves pairSheet where
  centre := boreCentre
  l i t := if i = movingBore s then fingerShift s t else 0
  r i t := if i = movingBore s then fingerScale t else 1
  θ i t := if i = movingBore s then fingerTurn t else 0
  contDiff_l i := by
    by_cases h : i = movingBore s <;> simp only [h, if_true, if_false]
    · exact (contDiff_polyRun.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).sub
        contDiff_const
    · exact contDiff_const
  contDiff_r i := by
    by_cases h : i = movingBore s <;> simp only [h, if_true, if_false]
    · exact contDiff_const.sub (contDiff_const.mul (contDiff_hump.sub contDiff_hump))
    · exact contDiff_const
  contDiff_θ i := by
    by_cases h : i = movingBore s <;> simp only [h, if_true, if_false]
    · exact contDiff_const.mul contDiff_rise
    · exact contDiff_const
  r_pos i t := by
    by_cases h : i = movingBore s <;> simp only [h, if_true, if_false]
    · linarith [(fingerScale_mem t).1]
    · norm_num
  still i t ht := by
    have ht' : 1 ≤ t ^ 2 := by simpa [pairSheet] using ht
    by_cases h : i = movingBore s <;> simp only [h, if_true, if_false]
    · obtain ⟨hl, he⟩ := finger_still (s := s) (t := t) (by
        rcases le_or_gt t 0 with h' | h'
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith))
      exact ⟨hl, fingerScale_eq_one ht', he⟩
    · simp
  inside i t q _ hq :=
    (finger_image hq).elim (fun h => holed_eq_one (by norm_num) (fun _ => by norm_num)
      (pairSheet_isGood.inside _ _ h) fun j => not_lt.1 fun hj => by
        have := congrArg Fin.val (pairSheet_isGood.apart _ _ _ hj h)
        simp [SheetData.boreHole] at this
        omega) And.left
  apart i j t q q' _ hij hq hq' heq := by
    rcases finger_image (s := s) (t := t) hq with h | ⟨-, h⟩
    · rcases finger_image (s := s) (t := t) hq' with h' | ⟨-, h'⟩
      · rw [← heq] at h'
        exact hij (Fin.natAdd_injective 2 2 (pairSheet_isGood.apart _ _ _ h h'))
      · have := h' i hij.symm
        rw [← heq] at this
        exact not_lt.2 this h
    · rcases finger_image (s := s) (t := t) hq' with h' | ⟨-, h'⟩
      · have := h j hij
        rw [heq] at this
        exact not_lt.2 this h'
      · have key : ∀ k : Fin 2, k ≠ movingBore s → ∀ q₀ : ℂ, (fibreMove (boreCentre k)
            (fun u => if k = movingBore s then fingerShift s u else 0)
            (fun u => if k = movingBore s then fingerScale u else 1)
            (fun u => if k = movingBore s then fingerTurn u else 0) (t, q₀)).2 = q₀ := by
          intro k hk q₀
          simp [fibreMove, hk]
        rcases eq_or_ne j (movingBore s) with hj | hj
        · have hk := hij.trans_eq hj
          have := h' i hij.symm
          rw [← heq, key i hk] at this
          exact not_lt.2 this hq
        · have := h j hij
          rw [heq, key j hj] at this
          exact not_lt.2 this hq'

end FarFloer.HaydenSundberg

end
