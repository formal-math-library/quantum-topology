/-
Routes of risers from a row of nodes to their goals.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.ArmMap

/-!
# Routes

The nodes stand in a row on the front face.  As the height grows, the risers of a node are first
shrunk, then brought onto the row and turned.  At a height of its own a riser steps off the row,
to one side, and goes straight to its goal, growing to the size of the goal.

## Main results

* `FiniteTypeFoundations.Unfolding.isRegular_route`.
* `FiniteTypeFoundations.Unfolding.route_low`, `route_column`, `route_moved`: where a riser is.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.Unfolding

/-- The goal of an arm: the height of its leaf, how far below it the riser sets off, the turn, the
tilt and the flattening, the centre, scales and direction of the leaf, and the side of the row. -/
structure Goal where
  /-- The height of the leaf. -/
  height : ℝ
  /-- How far below the leaf the riser leaves the row. -/
  lead : ℝ
  /-- The turn of the leaf. -/
  turn : ℝ
  /-- The tilt of the leaf. -/
  tilt : ℝ
  /-- The flattening across the band. -/
  thick : ℝ
  /-- The centre of the leaf. -/
  middle : ℂ
  /-- The horizontal scale. -/
  width : ℝ
  /-- The vertical scale. -/
  depth : ℝ
  /-- The angle of the direction of the band. -/
  heading : ℝ
  /-- The side of the row, `1` above and `-1` below. -/
  side : ℝ

/-- The place of the offset `u` from the centre of the leaf, tilted as over its abscissa. -/
def Goal.spot (G : Goal) (u : ℂ) : ℂ :=
  G.middle + scalePlane G.width G.depth
    (Complex.exp (G.heading * Complex.I) * tiltedOffset (tiltAngle G.tilt (u.re + 26 / 5)) u)

/-- What a goal must satisfy. -/
structure Goal.Fits (G : Goal) (g f : ℕ) : Prop where
  lead_mem : G.lead ∈ Icc (22 : ℝ) 90
  height_ge : 100 ≤ G.height
  width_pos : 0 < G.width
  depth_pos : 0 < G.depth
  thick_mem : G.thick ∈ Ioc (0 : ℝ) (1 / 10)
  side_sq : G.side = 1 ∨ G.side = -1
  clear : ∀ u, IsLeafOffset u ∨ IsBandOffset u →
    G.spot u ∈ unfoldDomain g f ∧ 1 / 10 ≤ G.side * ((G.spot u).im + 1)
  low_box : ∀ u, IsBandOffset u → u.re ≤ -(313 / 100) → G.spot u ∈ freeBox

/-- The middle of the start of the riser at slot `k` of the node at `N` of size `s`. -/
def startPoint (N : ℂ) (s : ℝ) (k : Fin 3) : ℂ :=
  N + (s : ℂ) * ((203 / 100 : ℝ) * (Complex.I * Clasper.slotDir k))

/-- Its place on the row. -/
def rowPoint (N : ℂ) (s : ℝ) (k : Fin 3) : ℂ :=
  ⟨(startPoint N s k).re, -1⟩

/-- The direction of the band at slot `k` of a node turned upright. -/
def slotHeading (k : Fin 3) : ℝ :=
  Real.pi / 2 + 2 * Real.pi * ((k : ℕ) : ℝ) / 3

/-- The place where the middle of the riser ends. -/
def Goal.last (G : Goal) : ℂ :=
  G.middle + scalePlane G.width G.depth
    (Complex.exp (G.heading * Complex.I) * ((203 / 100 - 26 / 5 : ℝ) : ℂ))

/-- The arm from slot `k` of the node at `N` of size `s` to the goal `G`. -/
def route (N : ℂ) (s : ℝ) (k : Fin 3) (G : Goal) : Arm where
  height := G.height
  turn := G.turn
  tilt := G.tilt
  thick := G.thick
  centre z := startPoint N s k +
    Real.smoothTransition (z - 2) • (rowPoint N s k - startPoint N s k) +
    Real.smoothTransition ((z - (G.height - G.lead)) / 10) • ((G.side / 10 : ℝ) * Complex.I) +
    Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) •
      (G.last - rowPoint N s k - (G.side / 10 : ℝ) * Complex.I)
  width z := s - Real.smoothTransition (z - 1) * (19 / 20 * s) +
    Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) * (G.width - s / 20)
  depth z := s - Real.smoothTransition (z - 1) * (19 / 20 * s) +
    Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) * (G.depth - s / 20)
  heading z := slotHeading k + Real.smoothTransition (z - 2) * (G.heading - slotHeading k)

theorem exp_slotHeading (k : Fin 3) :
    Complex.exp (slotHeading k * Complex.I) = Complex.I * Clasper.slotDir k := by
  rw [slotHeading, Complex.ofReal_add, add_mul, Complex.exp_add, Clasper.slotDir]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

variable {g f : ℕ} {N : ℂ} {s : ℝ} {k : Fin 3} {G : Goal}

theorem transition_high {z : ℝ} (hz : 3 ≤ z) :
    Real.smoothTransition (z - 1) = 1 ∧ Real.smoothTransition (z - 2) = 1 :=
  ⟨Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)⟩

theorem transition_low (hG : G.Fits g f) {z : ℝ} (hz : z ≤ G.height - G.lead) :
    Real.smoothTransition ((z - (G.height - G.lead)) / 10) = 0 ∧
      Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) = 0 := by
  have := hG.lead_mem
  exact ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩

theorem four_le_start (hG : G.Fits g f) : 4 ≤ G.height - G.lead := by
  linarith [hG.lead_mem.2, hG.height_ge]

theorem isRegular_route (hG : G.Fits g f) (hs : 0 < s) : (route N s k G).IsRegular := by
  have hB := four_le_start hG
  have hst : ∀ a b : ℝ, ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition ((z - a) / b) :=
    fun a b => Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const b)
  have hst' : ∀ a : ℝ, ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition (z - a) :=
    fun a => Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hlate : ∀ b : ℝ, ContDiff ℝ ∞ fun z : ℝ =>
      Real.smoothTransition ((z - b - 10) / 10) := fun b => by
    simpa only [sub_sub] using hst (b + 10) 10
  have hpos : ∀ (w z : ℝ), 0 < w → 0 < s - Real.smoothTransition (z - 1) * (19 / 20 * s) +
      Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) * (w - s / 20) := by
    intro w z hw
    have t1 := Real.smoothTransition.le_one (z - 1)
    rcases le_total z 3 with hz | hz
    · rw [Real.smoothTransition.zero_of_nonpos (x := (z - (G.height - G.lead) - 10) / 10)
        (by linarith)]
      nlinarith
    · rw [(transition_high hz).1]
      have t4 := Real.smoothTransition.le_one ((z - (G.height - G.lead) - 10) / 10)
      rcases (Real.smoothTransition.nonneg ((z - (G.height - G.lead) - 10) / 10)).eq_or_lt with
        h | h
      · rw [← h]
        nlinarith
      · nlinarith
  refine ⟨?_, ?_, ?_, contDiff_const.add ((hst' 2).mul contDiff_const),
      fun z => hpos _ z hG.width_pos,
    fun z => hpos _ z hG.depth_pos, hG.thick_mem.1.ne', fun z hz => ?_⟩
  · exact (((contDiff_const.add ((hst' 2).smul contDiff_const)).add
      ((hst _ 10).smul contDiff_const)).add ((hlate _).smul contDiff_const))
  · exact (contDiff_const.sub ((hst' 1).mul contDiff_const)).add ((hlate _).mul contDiff_const)
  · exact (contDiff_const.sub ((hst' 1).mul contDiff_const)).add ((hlate _).mul contDiff_const)
  · have h0 : ∀ x, x < 1 → Real.smoothTransition (x - 1) = 0 ∧ Real.smoothTransition (x - 2) = 0 :=
      fun x hx => ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)⟩
    obtain ⟨a, b⟩ := h0 z hz
    obtain ⟨a', b'⟩ := h0 0 one_pos
    obtain ⟨c, d⟩ := transition_low hG (z := z) (by linarith)
    obtain ⟨c', d'⟩ := transition_low hG (z := 0) (by linarith)
    simp only [route, a, b, c, d, a', b', c', d', and_self]

theorem scalePlane_same (a : ℝ) (u : ℂ) : scalePlane a a u = (a : ℂ) * u := by
  apply Complex.ext <;> simp [scalePlane]

/-- At height at most `0` the arm starts as the node. -/
theorem route_zero (hG : G.Fits g f) : (route N s k G).centre 0 = startPoint N s k ∧
    (route N s k G).width 0 = s ∧ (route N s k G).depth 0 = s ∧
    (route N s k G).heading 0 = slotHeading k := by
  obtain ⟨c, d⟩ := transition_low hG (z := 0) (by linarith [four_le_start hG])
  have a : Real.smoothTransition ((0 : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have b : Real.smoothTransition ((0 : ℝ) - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp only [route, a, b, c, d, zero_smul, zero_mul, sub_zero, add_zero, and_self]

/-- The level of the riser at height `z`: the place of the offset `ρ` from its middle. -/
def riserSpot (A : Arm) (z : ℝ) (ρ : ℂ) : ℂ :=
  A.centre z + scalePlane (A.width z) (A.depth z) (Complex.exp (A.heading z * Complex.I) * ρ)

/-- An offset from the middle of the riser. -/
def IsRiserOffset (ρ : ℂ) : Prop :=
  |ρ.re| ≤ 3 / 100 ∧ |ρ.im| ≤ 21 / 10

theorem IsRiserOffset.norm_le {ρ : ℂ} (h : IsRiserOffset ρ) : ‖ρ‖ ≤ 211 / 100 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply,
    ← abs_mul_abs_self ρ.re, ← abs_mul_abs_self ρ.im]
  nlinarith [h.1, h.2, abs_nonneg ρ.re, abs_nonneg ρ.im]

theorem IsRiserOffset.isBandOffset {ρ : ℂ} (h : IsRiserOffset ρ) :
    IsBandOffset (ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ)) ∧
      (ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ)).re ≤ -(313 / 100) := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1
  have hr : (ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ)).re = ρ.re + (203 / 100 - 26 / 5) := by simp
  have hi : (ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ)).im = ρ.im := by simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals try simp only [hr, hi]
  · linarith
  · linarith
  · exact h2
  · linarith
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [hr]
    refine le_trans ?_ (neg_le_abs _)
    linarith
  · linarith

/-- Below height `2` a riser stands over the band of its node. -/
theorem route_low (hG : G.Fits g f) {z : ℝ} (hz : z < 2) {ρ : ℂ} :
    ∃ τ ∈ Icc (1 / 20 : ℝ) 1, riserSpot (route N s k G) z ρ =
      N + (s : ℂ) * (Complex.I * Clasper.slotDir k * ((203 / 100 : ℝ) + (τ : ℂ) * ρ)) := by
  have hB := four_le_start hG
  obtain ⟨c, d⟩ := transition_low hG (z := z) (by linarith)
  have b : Real.smoothTransition (z - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨1 - Real.smoothTransition (z - 1) * (19 / 20), ⟨?_, ?_⟩, ?_⟩
  · linarith [Real.smoothTransition.le_one (z - 1)]
  · linarith [Real.smoothTransition.nonneg (z - 1)]
  simp only [riserSpot, route, b, c, d, zero_smul, add_zero, zero_mul, scalePlane_same,
    exp_slotHeading, startPoint]
  push_cast
  ring

theorem abs_scalePlane_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℂ) :
    |(scalePlane a b u).re| ≤ a * ‖u‖ ∧ |(scalePlane a b u).im| ≤ b * ‖u‖ := by
  simp only [scalePlane, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact ⟨mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) ha,
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm u) hb⟩

/-- Until it goes to its goal a riser stays over its point of the row, and on the row until it
sets off. -/
theorem route_column (hG : G.Fits g f) (hs : 0 < s) (hN : N.im = -1) {z : ℝ} (hz : 2 ≤ z)
    (hz' : z ≤ G.height - G.lead + 10) {ρ : ℂ} (hρ : IsRiserOffset ρ) :
    |(riserSpot (route N s k G) z ρ).re - (rowPoint N s k).re| ≤ s * (211 / 2000) ∧
      |(riserSpot (route N s k G) z ρ).im + 1| ≤ 1 / 10 + s * 3 ∧
      (3 ≤ z → z ≤ G.height - G.lead →
        |(riserSpot (route N s k G) z ρ).im + 1| ≤ s * (211 / 2000)) := by
  have a : Real.smoothTransition (z - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have d : Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hn : ‖Complex.exp ((route N s k G).heading z * Complex.I) * ρ‖ ≤ 211 / 100 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hρ.norm_le
  have hw : (route N s k G).width z = s / 20 := by
    simp only [route, a, d]
    ring
  have hd : (route N s k G).depth z = s / 20 := by
    simp only [route, a, d]
    ring
  obtain ⟨b1, b2⟩ := abs_scalePlane_le (a := s / 20) (b := s / 20) (by positivity) (by positivity)
    (Complex.exp ((route N s k G).heading z * Complex.I) * ρ)
  have b1' := b1.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have b2' := b2.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  set q := scalePlane (s / 20) (s / 20) (Complex.exp ((route N s k G).heading z * Complex.I) * ρ)
  set τ := Real.smoothTransition (z - 2) with hτ
  set υ := Real.smoothTransition ((z - (G.height - G.lead)) / 10) with hυ
  have hre : (riserSpot (route N s k G) z ρ).re = (rowPoint N s k).re + q.re := by
    rw [riserSpot, hw, hd]
    change (_ + q).re = _
    rw [Complex.add_re]
    simp [route, d, rowPoint, ← hτ, ← hυ]
  have him : (riserSpot (route N s k G) z ρ).im + 1 =
      (1 - τ) * ((startPoint N s k).im + 1) + υ * (G.side / 10) + q.im := by
    rw [riserSpot, hw, hd]
    change (_ + q).im + 1 = _
    rw [Complex.add_im]
    simp [route, d, rowPoint, ← hτ, ← hυ]
    ring
  have hstart : |(startPoint N s k).im + 1| ≤ s * (203 / 100) := by
    rw [startPoint, Complex.add_im, hN]
    simp only [Complex.im_ofReal_mul, neg_add_cancel_comm]
    rw [abs_mul, abs_mul,
      abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 203 / 100)]
    gcongr
    refine mul_le_of_le_one_right (by norm_num) ((Complex.abs_im_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul, Complex.norm_I, Clasper.norm_slotDir, one_mul]
  rw [abs_le] at b1' b2' hstart
  have t0 := Real.smoothTransition.nonneg (z - 2)
  have t1 := Real.smoothTransition.le_one (z - 2)
  have u0 := Real.smoothTransition.nonneg ((z - (G.height - G.lead)) / 10)
  have u1 := Real.smoothTransition.le_one ((z - (G.height - G.lead)) / 10)
  refine ⟨?_, ?_, fun h3 hB => ?_⟩
  · rw [hre, add_sub_cancel_left, abs_le]
    constructor <;> linarith [b1'.1, b1'.2]
  · rw [him, abs_le]
    rcases hG.side_sq with e | e <;> rw [e] <;> constructor <;> nlinarith
  · rw [him, hτ, hυ, (transition_high h3).2, (transition_low hG hB).1, abs_le]
    constructor <;> linarith

/-- Once under way the riser is between a small riser beside the row and the riser of the goal. -/
theorem route_moved (hG : G.Fits g f) {z : ℝ} (hz : G.height - G.lead + 10 ≤ z) {ρ : ℂ}
    (hρ : IsRiserOffset ρ) :
    ∃ τ ∈ Icc (0 : ℝ) 1, (G.height - G.lead + 20 ≤ z → τ = 1) ∧
      riserSpot (route N s k G) z ρ =
        (1 - τ) • (rowPoint N s k + (G.side / 10 : ℝ) * Complex.I +
          ((s / 20 : ℝ) : ℂ) * (Complex.exp (G.heading * Complex.I) * ρ)) +
        τ • G.spot (ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ)) := by
  have hB := four_le_start hG
  obtain ⟨a, b⟩ := transition_high (z := z) (by linarith)
  have c : Real.smoothTransition ((z - (G.height - G.lead)) / 10) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun h => Real.smoothTransition.one_of_one_le (by linarith), ?_⟩
  set τ := Real.smoothTransition ((z - (G.height - G.lead) - 10) / 10) with hτ
  have hρr := abs_le.1 hρ.1
  have ht : tiltAngle G.tilt ((ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ)).re + 26 / 5) = 0 := by
    rw [tiltAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    simp
    linarith
  simp only [riserSpot, route, Goal.spot, Goal.last, ht, a, b, c, ← hτ, one_smul]
  apply Complex.ext <;>
    simp [scalePlane, tiltedOffset, rowPoint, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div] <;>
    ring

/-- Once under way the riser is in the box, off the row on the side of its goal. -/
theorem route_moved_clear (hG : G.Fits g f) (hs : 0 < s)
    (hN : |N.re| + 3 * s < 1) (hs' : s ≤ 1 / 20) {z : ℝ} (hz : G.height - G.lead + 10 ≤ z)
    {ρ : ℂ} (hρ : IsRiserOffset ρ) :
    riserSpot (route N s k G) z ρ ∈ freeBox ∧
      9 / 100 ≤ G.side * ((riserSpot (route N s k G) z ρ).im + 1) := by
  obtain ⟨τ, ⟨t0, t1⟩, -, e⟩ := route_moved (N := N) (s := s) (k := k) hG hz hρ
  rw [e]
  obtain ⟨hb, hlow⟩ := hρ.isBandOffset
  obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hG.low_box _ hb hlow
  have hclear := (hG.clear _ (Or.inr hb)).2
  have hsmall : ‖((s / 20 : ℝ) : ℂ) * (Complex.exp (G.heading * Complex.I) * ρ)‖ ≤
      s * (211 / 2000) := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc s / 20 * ‖ρ‖ ≤ s / 20 * (211 / 100) :=
          mul_le_mul_of_nonneg_left hρ.norm_le (by positivity)
      _ = s * (211 / 2000) := by ring
  set q := ((s / 20 : ℝ) : ℂ) * (Complex.exp (G.heading * Complex.I) * ρ)
  have qr := abs_le.1 ((Complex.abs_re_le_norm q).trans hsmall)
  have qi := abs_le.1 ((Complex.abs_im_le_norm q).trans hsmall)
  have hrow : |(rowPoint N s k).re - N.re| ≤ s * (203 / 100) := by
    simp only [rowPoint, startPoint, Complex.add_re, add_sub_cancel_left, Complex.re_ofReal_mul]
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 203 / 100)]
    gcongr
    refine mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans (le_of_eq ?_))
    rw [norm_mul, Complex.norm_I, Clasper.norm_slotDir, one_mul]
  rw [abs_le] at hrow
  have hN1 := (le_abs_self N.re)
  have hN2 := (neg_le_abs N.re)
  set P := rowPoint N s k + (G.side / 10 : ℝ) * Complex.I + q
  have hPr : -1 < P.re ∧ P.re < 1 := by
    simp [P]
    constructor <;> linarith
  have hPi : P.im + 1 = G.side / 10 + q.im := by
    simp [P, rowPoint]
    ring
  have hPclear : 9 / 100 ≤ G.side * (P.im + 1) := by
    rw [hPi]
    rcases hG.side_sq with e | e <;> rw [e] <;> linarith
  have hPbox : P ∈ freeBox := by
    refine ⟨hPr, ?_⟩
    rcases hG.side_sq with e | e <;> rw [e] at hPi <;> constructor <;> linarith
  set E := G.spot (ρ + ((203 / 100 - 26 / 5 : ℝ) : ℂ))
  have hconv : Convex ℝ freeBox :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Ioo (-(29 / 10) : ℝ) (7 / 10)).linear_preimage Complex.imLm)
  refine ⟨hconv hPbox ⟨⟨x0, x1⟩, y0, y1⟩ (sub_nonneg.2 t1) t0 (sub_add_cancel _ _), ?_⟩
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hPclear (sub_nonneg.2 t1),
    mul_le_mul_of_nonneg_left hclear t0]

end FiniteTypeFoundations.Unfolding
