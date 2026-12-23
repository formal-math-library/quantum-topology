/-
Braided hanging arcs moved to arcs with a gathered band.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Band
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Drawing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Braided arcs and the band of their plat

The bent images of the strands of a pure word are hanging arcs whose left legs are braided
behind the right legs.  Through paths of drawings they are isotopic to arcs in the plane, each
pulled up by its own amount, whose legs carry the band of gathered, braided and spread left
legs.  The depth in the band is changed first, the left legs are then pushed back, the
gathering is undone, and the offset is changed into that of the bend.

## Main definitions

* `FiniteTypeFoundations.LineCap.movingLegs`: the legs on the way.

## Main results

* `FiniteTypeFoundations.LineCap.freeEndIsotopic_movingLegs`.
-/

open Set
open Canon (BraidWord BraidGroup.toPerm BraidGroup.ofWord)
open Canon.BraidWord (Layer strandX strandY)
open Canon.SlabTangle (midDepth)
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- The height in the slab of a height in the box. -/
def slabHeight (z : ℝ) : ℝ := 1 / 2 + Real.arctan (16 * (z - 5 / 8)) / Real.pi

/-- One where the strands move, zero where all legs stand on their feet. -/
def moveWeight (z : ℝ) : ℝ :=
  smoothTransition (24 * (z - 1 / 2)) * smoothTransition (24 * (3 / 4 - z))

/-- The amount by which the arc `a` of the plat is pulled up. -/
def stagger (a : Fin m) : ℝ := (a : ℝ) / (4 * m)

variable (w : BraidWord m)

/-- The depth in the band at a height, from a linear one to one which keeps step with the
strands. -/
def bandDepth (s z : ℝ) : ℝ :=
  (1 - s) * ((bandWord w).length * (1 - (z - 1 / 2) / (1 / 4))) +
    s * ((topWord m).length * smoothTransition (24 * (3 / 4 - z)) + midDepth w (slabHeight z) +
      (topWord m).length * smoothTransition (24 * (13 / 24 - z)))

/-- The first coordinate of a braided left leg. -/
def strandPlace (a : Fin m) (z : ℝ) : ℝ := strandX w a (midDepth w (slabHeight z)) - 1 / 4

/-- The second coordinate of a braided left leg, before it is bent. -/
def strandLift (a : Fin m) (z : ℝ) : ℝ := strandY w a (midDepth w (slabHeight z)) / 16

/-- The legs on the way: `s` changes the depth, `p` pushes the left legs back, `q` undoes the
gathering and `r` bends. -/
def movingLegs (s p q r : ℝ) (e : Fin m × Bool) (z : ℝ) : ℝ × ℝ :=
  if e.2 then
    ((1 - q) * (1 / 4 + bandX w e (bandDepth w s z) / 2) + q * footPlace e,
      (1 - q) * (bandY w e (bandDepth w s z) / 2))
  else
    ((1 - q) * (1 / 4 + bandX w e (bandDepth w s z) / 2) + q * strandPlace w e.1 z,
      (1 - q) * (bandY w e (bandDepth w s z) / 2) + q * strandLift w e.1 z +
        p * ((1 - r) * (5 / 8 * moveWeight z) +
          r * (rightSide (strandPlace w e.1 z) * rightLevel z)))

theorem contDiff_slabHeight : ContDiff ℝ ∞ slabHeight :=
  contDiff_const.add ((Real.contDiff_arctan.comp
    (by fun_prop : ContDiff ℝ ∞ fun z : ℝ => 16 * (z - 5 / 8))).div_const _)

theorem quarter_le_slabHeight {z : ℝ} (h : 11 / 16 ≤ z) : 3 / 4 ≤ slabHeight z := by
  have h1 : Real.pi / 4 ≤ Real.arctan (16 * (z - 5 / 8)) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone (by linarith)
  have h2 := div_le_div_of_nonneg_right h1 Real.pi_pos.le
  have h3 : Real.pi / 4 / Real.pi = 1 / 4 := by field_simp
  simp only [slabHeight]
  linarith

theorem slabHeight_le_quarter {z : ℝ} (h : z ≤ 9 / 16) : slabHeight z ≤ 1 / 4 := by
  have h1 : Real.arctan (16 * (z - 5 / 8)) ≤ -(Real.pi / 4) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_strictMono.monotone (by linarith)
  have h2 := div_le_div_of_nonneg_right h1 Real.pi_pos.le
  have h3 : -(Real.pi / 4) / Real.pi = -(1 / 4) := by field_simp
  simp only [slabHeight]
  linarith

theorem midDepth_of_high {z : ℝ} (h : 11 / 16 ≤ z) : midDepth w (slabHeight z) = 0 :=
  Canon.SlabTangle.midDepth_of_ge w (quarter_le_slabHeight h)

theorem midDepth_of_low {z : ℝ} (h : z ≤ 9 / 16) : midDepth w (slabHeight z) = w.length :=
  Canon.SlabTangle.midDepth_of_le w (slabHeight_le_quarter h)

theorem moveWeight_mem (z : ℝ) : moveWeight z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

theorem moveWeight_of_notMem {z : ℝ} (h : z ≤ 1 / 2 ∨ 3 / 4 ≤ z) : moveWeight z = 0 := by
  rcases h with h | h
  · rw [moveWeight, Real.smoothTransition.zero_of_nonpos (x := 24 * (z - 1 / 2)) (by linarith),
      zero_mul]
  · rw [moveWeight, Real.smoothTransition.zero_of_nonpos (x := 24 * (3 / 4 - z)) (by linarith),
      mul_zero]

theorem moveWeight_pos {z : ℝ} (h : z ∈ Ioo (1 / 2 : ℝ) (3 / 4)) : 0 < moveWeight z :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith [h.1]))
    (Real.smoothTransition.pos_of_pos (by linarith [h.2]))

theorem moveWeight_of_mem {z : ℝ} (h : z ∈ Icc (13 / 24 : ℝ) (17 / 24)) : moveWeight z = 1 := by
  rw [moveWeight, Real.smoothTransition.one_of_one_le (x := 24 * (z - 1 / 2)) (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (x := 24 * (3 / 4 - z)) (by linarith [h.2]), one_mul]

theorem stagger_mem (a : Fin m) : stagger a ∈ Icc (0 : ℝ) (1 / 4) := by
  have h1 : ((a : ℕ) : ℝ) ≤ m := by exact_mod_cast a.isLt.le
  have h2 : (0 : ℝ) < m := by exact_mod_cast a.pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  rw [stagger, div_le_iff₀ (by positivity)]
  linarith

/-- Where the moved depth is in the word it keeps step with the strands. -/
theorem bandDepth_of_mem {z : ℝ} (h : z ∈ Icc (13 / 24 : ℝ) (17 / 24)) :
    bandDepth w 1 z = (topWord m).length + midDepth w (slabHeight z) := by
  rw [bandDepth, Real.smoothTransition.one_of_one_le (x := 24 * (3 / 4 - z)) (by linarith [h.2]),
    Real.smoothTransition.zero_of_nonpos (x := 24 * (13 / 24 - z)) (by linarith [h.1])]
  ring

theorem bandDepth_outside {z : ℝ} (h : z ≤ 13 / 24 ∨ 17 / 24 ≤ z) :
    bandDepth w 1 z ≤ (topWord m).length ∨
      (topWord m).length + (w.length : ℝ) ≤ bandDepth w 1 z := by
  rcases h with h | h
  · refine Or.inr ?_
    rw [bandDepth, midDepth_of_low w (by linarith),
      Real.smoothTransition.one_of_one_le (x := 24 * (3 / 4 - z)) (by linarith)]
    nlinarith [Real.smoothTransition.nonneg (24 * (13 / 24 - z)),
      Nat.cast_nonneg (α := ℝ) (topWord m).length]
  · refine Or.inl ?_
    rw [bandDepth, midDepth_of_high w (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 24 * (13 / 24 - z)) (by linarith)]
    nlinarith [Real.smoothTransition.le_one (24 * (3 / 4 - z)),
      Nat.cast_nonneg (α := ℝ) (topWord m).length]

theorem length_bandWord :
    ((bandWord w).length : ℝ) = 2 * (topWord m).length + w.length := by
  simp [bandWord, leftWord, lowWord]
  ring

theorem bandDepth_ends {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (3 / 4 ≤ z → bandDepth w s z ≤ 0) ∧
      (z ≤ 1 / 2 → ((bandWord w).length : ℝ) ≤ bandDepth w s z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [bandDepth, midDepth_of_high w (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 24 * (13 / 24 - z)) (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 24 * (3 / 4 - z)) (by linarith)]
    have : 1 - (z - 1 / 2) / (1 / 4) ≤ 0 := by linarith
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.2 hs.2) (Nat.cast_nonneg (bandWord w).length)) this
    linarith
  · rw [bandDepth, midDepth_of_low w (by linarith), length_bandWord,
      Real.smoothTransition.one_of_one_le (x := 24 * (13 / 24 - z)) (by linarith),
      Real.smoothTransition.one_of_one_le (x := 24 * (3 / 4 - z)) (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 - (z - 1 / 2) / (1 / 4) by linarith)
      (mul_nonneg (sub_nonneg.2 hs.2)
        (show (0 : ℝ) ≤ 2 * (topWord m).length + w.length by positivity))
    linarith

theorem quarter_add_legPlace (e : Fin m × Bool) :
    1 / 4 + ((legPlace e : ℝ) + 1) / 2 = footPlace e := by
  obtain ⟨a, _ | _⟩ := e <;> simp [legPlace, footPlace] <;> ring

/-- The legs on the way are smooth in the parameters and the height. -/
theorem contDiff_movingLegs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s p q r : E → ℝ} {z : E → ℝ} (hs : ContDiff ℝ ∞ s) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (hz : ContDiff ℝ ∞ z) (e : Fin m × Bool) :
    ContDiff ℝ ∞ fun x => movingLegs w (s x) (p x) (q x) (r x) e (z x) := by
  have hb := ((Canon.SlabTangle.isDepth_midDepth w).1.comp contDiff_slabHeight).comp hz
  have h0 := Real.smoothTransition.contDiff (n := ⊤)
  have hsX : ContDiff ℝ ∞ fun x => strandPlace w e.1 (z x) :=
    ((Canon.SlabTangle.contDiff_strandXY w e.1).1.comp hb).sub contDiff_const
  have hsY : ContDiff ℝ ∞ fun x => strandLift w e.1 (z x) :=
    ((Canon.SlabTangle.contDiff_strandXY w e.1).2.comp hb).div_const _
  have hd : ContDiff ℝ ∞ fun x => bandDepth w (s x) (z x) :=
    ((contDiff_const.sub hs).mul (contDiff_const.mul (contDiff_const.sub
      ((hz.sub contDiff_const).div_const _)))).add (hs.mul (((contDiff_const.mul (h0.comp
        (contDiff_const.mul (contDiff_const.sub hz)))).add hb).add (contDiff_const.mul (h0.comp
          (contDiff_const.mul (contDiff_const.sub hz))))))
  have hw' : ContDiff ℝ ∞ fun x => moveWeight (z x) :=
    (h0.comp (contDiff_const.mul (hz.sub contDiff_const))).mul
      (h0.comp (contDiff_const.mul (contDiff_const.sub hz)))
  have hx : ContDiff ℝ ∞ fun x => (1 - q x) * (1 / 4 + bandX w e (bandDepth w (s x) (z x)) / 2) :=
    (contDiff_const.sub hq).mul (contDiff_const.add (((contDiff_bandX w e).comp hd).div_const 2))
  have hy : ContDiff ℝ ∞ fun x => (1 - q x) * (bandY w e (bandDepth w (s x) (z x)) / 2) :=
    (contDiff_const.sub hq).mul (((contDiff_bandY w e).comp hd).div_const 2)
  obtain ⟨a, _ | _⟩ := e
  · exact (hx.add (hq.mul hsX)).prodMk ((hy.add (hq.mul hsY)).add (hp.mul
      (((contDiff_const.sub hr).mul (contDiff_const.mul hw')).add (hr.mul
        ((contDiff_rightSide.comp hsX).mul (contDiff_rightLevel.comp hz))))))
  · exact (hx.add (hq.mul contDiff_const)).prodMk hy

variable {w} (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)

include hw

theorem strand_outside (a : Fin m) {z : ℝ} (h : z ≤ 9 / 16 ∨ 11 / 16 ≤ z) :
    strandPlace w a z = (a : ℝ) + 3 / 4 ∧ strandLift w a z = 0 := by
  obtain ⟨e1, e2⟩ := Canon.SlabTangle.strandXY_of_outside hw a (u := midDepth w (slabHeight z))
    (h.imp (fun h => (midDepth_of_low w h).ge) (fun h => (midDepth_of_high w h).le))
  exact ⟨by rw [strandPlace, e1]; ring, by rw [strandLift, e2, zero_div]⟩

theorem bandX_right_of_middle (a : Fin m) {u : ℝ} (h1 : ((topWord m).length : ℝ) ≤ u)
    (h2 : u ≤ (topWord m).length + w.length) : bandX w (a, true) u = (m : ℝ) + a + 1 := by
  obtain ⟨e1, -⟩ := (band_parts hw (a, true) u).2.1 h1 h2
  rw [e1, ((leftWord_strand w _ _).2 (Nat.le_add_right m a)).1]
  simp [gatheredPlace]

theorem movingLegs_outside {s p q r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (e : Fin m × Bool) {z : ℝ}
    (h : z ≤ 1 / 2 ∨ 3 / 4 ≤ z) : movingLegs w s p q r e z = (footPlace e, 0) := by
  obtain ⟨hhi, hlo⟩ := bandDepth_ends w (z := z) hs
  have hb : bandX w e (bandDepth w s z) = (legPlace e : ℝ) + 1 ∧
      bandY w e (bandDepth w s z) = 0 :=
    h.elim (fun h => bandX_of_ge hw e (hlo h))
      fun h => ⟨bandX_of_nonpos w e (hhi h), bandY_of_nonpos w e (hhi h)⟩
  obtain ⟨a, b⟩ := e
  cases b
  · obtain ⟨e1, e2⟩ := strand_outside hw a (z := z) (h.imp (fun h => by linarith)
      fun h => by linarith)
    simp only [movingLegs, Bool.false_eq_true, if_false, hb.1, hb.2, e1, e2,
      moveWeight_of_notMem h, rightSide_left, quarter_add_legPlace]
    refine Prod.ext ?_ (by simp)
    simp [footPlace]
    ring
  · simp only [movingLegs, if_true, hb.1, hb.2, quarter_add_legPlace]
    exact Prod.ext (by ring) (by simp)

/-- Where the strands move, the legs on the way are apart. -/
theorem movingLegs_injective_middle {p q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hpq : p = 1 ∨ q = 0) (hqr : q = 1 ∨ r = 0) {z : ℝ} (hm : z ∈ Icc (13 / 24 : ℝ) (17 / 24))
    {e e' : Fin m × Bool} (heq : movingLegs w 1 p q r e z = movingLegs w 1 p q r e' z) :
    e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  have hq1 : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  set u := midDepth w (slabHeight z) with hu
  obtain ⟨hd0, hd1⟩ := Canon.SlabTangle.midDepth_mem w (slabHeight z)
  have hD : bandDepth w 1 z = (topWord m).length + u := bandDepth_of_mem w hm
  have h1 : ((topWord m).length : ℝ) ≤ bandDepth w 1 z := by linarith
  have h2 : bandDepth w 1 z ≤ (topWord m).length + w.length := by linarith
  have hL : ∀ c : Fin m, bandX w (c, false) (bandDepth w 1 z) = strandX w c u ∧
      bandY w (c, false) (bandDepth w 1 z) = strandY w c u := by
    intro c
    obtain ⟨e1, e2⟩ := band_middle hw c h1 h2
    rw [e1, e2, Layer.x_ofWord, Layer.y_ofWord, hD, add_sub_cancel_left]
    exact ⟨rfl, rfl⟩
  have hR : ∀ c : Fin m, bandX w (c, true) (bandDepth w 1 z) = (m : ℝ) + c + 1 ∧
      bandY w (c, true) (bandDepth w 1 z) = 0 := fun c => by
    refine ⟨bandX_right_of_middle hw c h1 h2, ?_⟩
    rw [((band_parts hw (c, true) _).2.1 h1 h2).2,
      ((leftWord_strand w _ _).2 (Nat.le_add_right m c)).2.1]
  have hLR : ∀ c c' : Fin m, movingLegs w 1 p q r (c, false) z ≠
      movingLegs w 1 p q r (c', true) z := by
    intro c c' heq
    obtain ⟨ex, ey⟩ := Prod.ext_iff.1 heq
    obtain ⟨⟨-, x2⟩, y1⟩ := Canon.BraidWord.strand_mem_box w c u
    obtain ⟨y0, -⟩ := abs_le.1 y1
    simp only [movingLegs, Bool.false_eq_true, if_false, if_true, (hL c).1, (hL c).2,
      (hR c').1, (hR c').2, moveWeight_of_mem hm, strandLift, footPlace, ← hu] at ex ey
    have hc : (0 : ℝ) ≤ ((c' : ℕ) : ℝ) := Nat.cast_nonneg _
    have k1 := mul_le_mul_of_nonneg_left y0 hq1
    have k2 := mul_le_mul_of_nonneg_left y0 hq.1
    rcases hpq with rfl | rfl
    swap
    · linarith
    rcases hqr with rfl | rfl
    · have hX : strandPlace w c z = ((c' : ℕ) : ℝ) + 5 / 4 := by linarith
      have hlev : 1 / 2 ≤ rightLevel z := by
        unfold rightLevel
        rcases le_or_gt z (9 / 16) with h' | h'
        · rw [(strand_outside hw c (Or.inl h')).1] at hX
          have : 2 * (c : ℕ) = 2 * (c' : ℕ) + 1 := by
            exact_mod_cast (by linarith : 2 * (c : ℝ) = 2 * (c' : ℝ) + 1)
          omega
        · linarith
      rw [hX, rightSide_right] at ey
      linarith [mul_le_mul_of_nonneg_left hlev hr.1, hr.1, hr.2]
    · linarith [hq.1]
  cases b <;> cases b'
  · obtain ⟨ex, ey⟩ := Prod.ext_iff.1 heq
    simp only [movingLegs, Bool.false_eq_true, if_false, (hL a).1, (hL a).2, (hL a').1,
      (hL a').2, strandLift, strandPlace, ← hu] at ex ey
    have hX : strandX w a u = strandX w a' u :=
      mul_left_cancel₀ (show ((1 - q) / 2 + q : ℝ) ≠ 0 by linarith [hq.1]) (by linarith)
    rw [hX] at ey
    have hY : strandY w a u = strandY w a' u :=
      mul_left_cancel₀ (show ((1 - q) / 2 + q / 16 : ℝ) ≠ 0 by linarith [hq.1]) (by linarith)
    rw [Canon.BraidWord.strandXY_injective w hX hY]
  · exact absurd heq (hLR a a')
  · exact absurd heq.symm (hLR a' a)
  · have ex := congrArg Prod.fst heq
    simp only [movingLegs, if_true, (hR a).1, (hR a').1, footPlace] at ex
    have hc : (a : ℝ) = (a' : ℝ) :=
      mul_left_cancel₀ (show ((1 - q) / 2 + q : ℝ) ≠ 0 by linarith [hq.1]) (by linarith)
    rw [Fin.ext (by exact_mod_cast hc : (a : ℕ) = a')]

/-- Beside the moving strands, the legs on the way are apart. -/
theorem movingLegs_injective_side {p q r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p = 1 ∨ q = 0) (hqr : q = 1 ∨ r = 0) {z : ℝ} (h : z ∈ Ioo (1 / 2 : ℝ) (3 / 4))
    (hm : z < 13 / 24 ∨ 17 / 24 < z)
    {e e' : Fin m × Bool} (heq : movingLegs w 1 p q r e z = movingLegs w 1 p q r e' z) :
    e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  have hq1 : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  have hz : z ≤ 9 / 16 ∨ 11 / 16 ≤ z := hm.imp (fun h => by linarith) fun h => by linarith
  have ho : bandDepth w 1 z ≤ (topWord m).length ∨
      (topWord m).length + (w.length : ℝ) ≤ bandDepth w 1 z :=
    bandDepth_outside w (hm.imp le_of_lt le_of_lt)
  have hord : ∀ c c' : Fin m, ∀ d : Bool, c < c' →
      (movingLegs w 1 p q r (c, d) z).1 < (movingLegs w 1 p q r (c', d) z).1 := by
    intro c c' d hcc
    have hx := band_x_lt hw d hcc (bandDepth w 1 z) fun _ => ho
    have hc : ((c : ℕ) : ℝ) + 1 ≤ (c' : ℕ) := by exact_mod_cast hcc
    have k1 := mul_le_mul_of_nonneg_left hx.le hq1
    have k2 := mul_le_mul_of_nonneg_left hc hq.1
    rcases hq.1.eq_or_lt with rfl | hq0
    · cases d <;> simp [movingLegs] <;> linarith
    · cases d <;>
        simp only [movingLegs, Bool.false_eq_true, if_false, if_true, footPlace,
          (strand_outside hw c hz).1, (strand_outside hw c' hz).1] <;>
        linarith
  have hLR : ∀ c c' : Fin m, movingLegs w 1 p q r (c, false) z ≠
      movingLegs w 1 p q r (c', true) z := by
    intro c c' heq
    obtain ⟨ex, ey⟩ := Prod.ext_iff.1 heq
    obtain ⟨hRy, -⟩ := band_side hw c' (bandDepth w 1 z)
    have hLy : 0 ≤ bandY w (c, false) (bandDepth w 1 z) := by
      rcases (band_side hw c (bandDepth w 1 z)).2 with ⟨h1, h2⟩ | h'
      · rcases ho with h' | h'
        · rw [le_antisymm h' h1, (band_middle hw c le_rfl (by simp)).2, sub_self,
            Layer.y_above _ _ le_rfl]
        · rw [le_antisymm h2 h', (band_middle hw c (by simp) le_rfl).2, add_sub_cancel_left,
            Layer.y_below _ _ (by simp [Layer.ofWord])]
      · exact h'
    simp only [movingLegs, Bool.false_eq_true, if_false, if_true, footPlace,
      (strand_outside hw c hz).1, (strand_outside hw c hz).2, rightSide_left] at ex ey
    have hne : ((c : ℕ) : ℝ) + 3 / 4 ≠ (c' : ℕ) + 5 / 4 := fun e => by
      have : 2 * (c : ℕ) = 2 * (c' : ℕ) + 1 := by
        exact_mod_cast (by linarith : 2 * (c : ℝ) = 2 * (c' : ℝ) + 1)
      omega
    rcases hqr with rfl | rfl
    · exact hne (by linarith)
    have hw0 := moveWeight_pos h
    have k1 := mul_nonneg hq1 hLy
    have k2 := mul_nonpos_of_nonneg_of_nonpos hq1 hRy
    rcases hpq with rfl | rfl
    · linarith
    rcases hp.1.eq_or_lt with rfl | hp0
    · exact Bool.false_ne_true (congrArg Prod.snd (band_injective w (e := (c, false))
        (e' := (c', true)) (u := bandDepth w 1 z) (by linarith) (by linarith)))
    · linarith [mul_pos hp0 hw0]
  cases b <;> cases b'
  · rcases lt_trichotomy a a' with hlt | rfl | hlt
    · exact absurd (congrArg Prod.fst heq) (hord a a' false hlt).ne
    · rfl
    · exact absurd (congrArg Prod.fst heq).symm (hord a' a false hlt).ne
  · exact absurd heq (hLR a a')
  · exact absurd heq.symm (hLR a' a)
  · rcases lt_trichotomy a a' with hlt | rfl | hlt
    · exact absurd (congrArg Prod.fst heq) (hord a a' true hlt).ne
    · rfl
    · exact absurd (congrArg Prod.fst heq).symm (hord a' a true hlt).ne

omit hw in
/-- In the band the legs on the way stay in the box. -/
theorem movingLegs_mem {p q r : ℝ} (s : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (e : Fin m × Bool) {z : ℝ} (h : z ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    (0 < (movingLegs w s p q r e z).1 ∧ (movingLegs w s p q r e z).1 < (m : ℝ) + 1) ∧
      |(movingLegs w s p q r e z).2| < 1 := by
  have hq1 : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  obtain ⟨a, b⟩ := e
  obtain ⟨⟨x1, x2⟩, y1⟩ := bandX_mem w (a, b) (bandDepth w s z)
  obtain ⟨y0, y1⟩ := abs_le.1 y1
  obtain ⟨⟨b1, b2⟩, b3⟩ := Canon.BraidWord.strand_mem_box w a (midDepth w (slabHeight z))
  obtain ⟨b0, b3⟩ := abs_le.1 b3
  obtain ⟨o0, o1⟩ := moveWeight_mem z
  have l0 : 0 ≤ rightLevel z := by unfold rightLevel; linarith [h.1]
  have l1 : rightLevel z ≤ 17 / 24 := by unfold rightLevel; linarith [h.2]
  have k0 := mul_nonneg (rightSide_nonneg (strandPlace w a z)) l0
  have k1 := mul_le_of_le_one_left l0 (rightSide_le_one (strandPlace w a z))
  set off := (1 - r) * (5 / 8 * moveWeight z) +
    r * (rightSide (strandPlace w a z) * rightLevel z) with hoff
  have hoff0 : 0 ≤ p * off :=
    mul_nonneg hp.1 (add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (by linarith))
      (mul_nonneg hr.1 k0))
  have hoff1 : p * off ≤ 17 / 24 := by
    refine (mul_le_of_le_one_left ?_ hp.2).trans ?_
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (by linarith)) (mul_nonneg hr.1 k0)
    · have u1 := mul_le_mul_of_nonneg_left
        (show 5 / 8 * moveWeight z ≤ 17 / 24 by linarith) (sub_nonneg.2 hr.2)
      have u2 := mul_le_mul_of_nonneg_left (k1.trans l1) hr.1
      linarith
  have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
  have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  have p1 := mul_le_mul_of_nonneg_left x1 hq1
  have p2 := mul_le_mul_of_nonneg_left x2 hq1
  have p3 := mul_le_mul_of_nonneg_left y0 hq1
  have p4 := mul_le_mul_of_nonneg_left y1 hq1
  have r1 := mul_le_mul_of_nonneg_left b1 hq.1
  have r2 := mul_le_mul_of_nonneg_left b2 hq.1
  have r3 := mul_le_mul_of_nonneg_left b0 hq.1
  have r4 := mul_le_mul_of_nonneg_left b3 hq.1
  have r5 := mul_le_mul_of_nonneg_left ha hq.1
  have r6 := mul_nonneg hq.1 ha0
  cases b
  · simp only [movingLegs, Bool.false_eq_true, if_false, strandPlace, strandLift] at hoff0 hoff1 ⊢
    rw [hoff] at hoff0 hoff1
    simp only [strandPlace] at hoff0 hoff1
    refine ⟨⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [hq.1, hq.2]
  · simp only [movingLegs, if_true, footPlace]
    refine ⟨⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [hq.1, hq.2]

/-- **The legs on the way are drawings.** -/
theorem isDrawing_movingLegs {s p q r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hsp : s = 1 ∨ p = 0 ∧ q = 0)
    (hpq : p = 1 ∨ q = 0) (hqr : q = 1 ∨ r = 0) :
    IsDrawing r (fun a => (1 - s) * stagger a) (movingLegs w s p q r) := by
  refine ⟨hr, fun a => ?_, fun e => ?_, fun e z h => movingLegs_outside hw hs e h, fun e z => ?_,
    fun e e' z heq => ?_⟩
  · obtain ⟨h1, h2⟩ := stagger_mem a
    exact ⟨mul_nonneg (sub_nonneg.2 hs.2) h1,
      (mul_le_of_le_one_left h1 (by linarith [hs.1])).trans h2⟩
  · exact contDiff_movingLegs w contDiff_const contDiff_const contDiff_const contDiff_const
      contDiff_id e
  · by_cases h : z ≤ 1 / 2 ∨ 3 / 4 ≤ z
    · rw [movingLegs_outside hw hs e h]
      obtain ⟨a, b⟩ := e
      have : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
      have h0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      cases b <;> simp [footPlace] <;> constructor <;> linarith
    simp only [not_or, not_le] at h
    exact movingLegs_mem s hp hq hr e h
  · by_cases h : z ≤ 1 / 2 ∨ 3 / 4 ≤ z
    · rw [movingLegs_outside hw hs e h, movingLegs_outside hw hs e' h] at heq
      have hf := congrArg Prod.fst heq
      have key : ∀ a a' : Fin m, (a : ℝ) + 3 / 4 ≠ (a' : ℝ) + 5 / 4 := fun a a' e => by
        have : 2 * (a : ℕ) = 2 * (a' : ℕ) + 1 := by
          exact_mod_cast (by linarith : 2 * (a : ℝ) = 2 * (a' : ℝ) + 1)
        omega
      obtain ⟨a, b⟩ := e
      obtain ⟨a', b'⟩ := e'
      cases b <;> cases b' <;> simp only [footPlace, Bool.false_eq_true, if_false, if_true] at hf
      · rw [Fin.ext (by exact_mod_cast add_right_cancel hf : (a : ℕ) = a')]
      · exact absurd hf (key a a')
      · exact absurd hf.symm (key a' a)
      · rw [Fin.ext (by exact_mod_cast add_right_cancel hf : (a : ℕ) = a')]
    simp only [not_or, not_le] at h
    rcases hsp with rfl | ⟨rfl, rfl⟩
    · by_cases hm : z ∈ Icc (13 / 24 : ℝ) (17 / 24)
      · exact movingLegs_injective_middle hw hq hr hpq hqr hm heq
      · exact movingLegs_injective_side hw hp hq hpq hqr h
          ((not_and_or.1 hm).imp not_le.1 not_le.1) heq
    · have hpl : ∀ e, movingLegs w s 0 0 r e z =
          (1 / 4 + bandX w e (bandDepth w s z) / 2, bandY w e (bandDepth w s z) / 2) := fun e => by
        obtain ⟨a, _ | _⟩ := e <;> simp [movingLegs]
      rw [hpl, hpl, Prod.mk.injEq] at heq
      exact band_injective w (by linarith [heq.1]) (by linarith [heq.2])

/-- **The bent braid is isotopic to the plat with the band.** -/
theorem freeEndIsotopic_movingLegs
    (h₀ : IsDrawing 0 (fun a => (1 - 0) * stagger a) (movingLegs w 0 0 0 0))
    (h₁ : IsDrawing 1 (fun a => (1 - 1) * stagger a) (movingLegs w 1 1 1 1)) :
    h₀.tangle.FreeEndIsotopic h₁.tangle := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA := isDrawing_movingLegs hw (s := 1) I1 I0 I0 I0 (.inl rfl) (.inr rfl) (.inr rfl)
  have hB := isDrawing_movingLegs hw (s := 1) I1 I1 I0 I0 (.inl rfl) (.inr rfl) (.inr rfl)
  have hC := isDrawing_movingLegs hw (s := 1) I1 I1 I1 I0 (.inl rfl) (.inl rfl) (.inl rfl)
  have hQ : ∀ (s p q r : ℝ → ℝ), ContDiff ℝ ∞ s → ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
      ContDiff ℝ ∞ r → ∀ e, ContDiff ℝ ∞ fun t : ℝ × ℝ =>
        movingLegs w (s t.1) (p t.1) (q t.1) (r t.1) e t.2 := fun s p q r hs hp hq hr e =>
    contDiff_movingLegs w (hs.comp contDiff_fst) (hp.comp contDiff_fst) (hq.comp contDiff_fst)
      (hr.comp contDiff_fst) contDiff_snd e
  have hup : ∀ s : ℝ → ℝ, ContDiff ℝ ∞ s → ∀ a : Fin m,
      ContDiff ℝ ∞ fun t => (1 - s t) * stagger a := fun s hs a =>
    (contDiff_const.sub hs).mul contDiff_const
  -- the depth, the push, the gathering, the bend
  have s1 : h₀.tangle.FreeEndIsotopic hA.tangle :=
    freeEndIsotopic_drawing (fun _ => 0) (fun t a => (1 - t) * stagger a)
      (fun t => movingLegs w t 0 0 0) contDiff_const (hup _ contDiff_id)
      (hQ _ _ _ _ contDiff_id contDiff_const contDiff_const contDiff_const)
      (fun t ht => isDrawing_movingLegs hw ht I0 I0 I0 (.inr ⟨rfl, rfl⟩) (.inr rfl) (.inr rfl))
      h₀ hA
  have s2 : hA.tangle.FreeEndIsotopic hB.tangle :=
    freeEndIsotopic_drawing (fun _ => 0) (fun _ a => (1 - 1) * stagger a)
      (fun t => movingLegs w 1 t 0 0) contDiff_const (hup (fun _ => 1) contDiff_const)
      (hQ _ _ _ _ contDiff_const contDiff_id contDiff_const contDiff_const)
      (fun t ht => isDrawing_movingLegs hw I1 ht I0 I0 (.inl rfl) (.inr rfl) (.inr rfl)) hA hB
  have s3 : hB.tangle.FreeEndIsotopic hC.tangle :=
    freeEndIsotopic_drawing (fun _ => 0) (fun _ a => (1 - 1) * stagger a)
      (fun t => movingLegs w 1 1 t 0) contDiff_const (hup (fun _ => 1) contDiff_const)
      (hQ _ _ _ _ contDiff_const contDiff_const contDiff_id contDiff_const)
      (fun t ht => isDrawing_movingLegs hw I1 I1 ht I0 (.inl rfl) (.inl rfl) (.inr rfl)) hB hC
  have s4 : hC.tangle.FreeEndIsotopic h₁.tangle :=
    freeEndIsotopic_drawing (fun t => t) (fun _ a => (1 - 1) * stagger a)
      (fun t => movingLegs w 1 1 1 t) contDiff_id (hup (fun _ => 1) contDiff_const)
      (hQ _ _ _ _ contDiff_const contDiff_const contDiff_const contDiff_id)
      (fun t ht => isDrawing_movingLegs hw I1 I1 I1 ht (.inl rfl) (.inl rfl) (.inl rfl)) hC h₁
  exact s1.trans (s2.trans (s3.trans s4))

omit hw in
/-- The last legs are the bent strands. -/
theorem movingLegs_one (e : Fin m × Bool) (z : ℝ) :
    movingLegs w 1 1 1 1 e z = if e.2 then (footPlace e, 0) else
      (strandPlace w e.1 z,
        strandLift w e.1 z + rightSide (strandPlace w e.1 z) * rightLevel z) := by
  obtain ⟨a, _ | _⟩ := e <;> simp [movingLegs]

end FiniteTypeFoundations.LineCap

end
