/-
The closed curves of the swept surface around the intervals between saddles.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Model
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The core loops of the swept surface

Between the saddles `i` and `i + 1` the surface is read in coordinates in which the strips are
the vertical ones and the turned strip is at `(1, 0)`.  The intersection with the plane `b = 0` is
then a closed curve through the two saddles, which runs up along the core of the turned strip and
down along that of the other one.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.loopPoint_mem_surface`: the curve lies on the surface.
* `Knot.SliceRibbon.Lisca.Chessboard.coreLoop`: the curve as a loop of the surface.
-/

open scoped ContDiff Topology
open Set Real
open Canon.PlatModel (twistTurn bandCentre)

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### Coordinates in which the strips are vertical -/

/-- The change of plane coordinates that carries the vertical strips to those of a side. -/
def bandCoord (h : Bool) (q : ℝ × ℝ) : ℝ × ℝ := if h then (q.2, -q.1) else q

theorem twistTurn_bandCoord (h : Bool) (θ : ℝ) (q : ℝ × ℝ) :
    twistTurn (bandCentre h) θ (bandCoord h q) = bandCoord h (twistTurn (1, 0) θ q) := by
  cases h
  · simp [bandCentre, bandCoord]
  · have e : q.2 ^ 2 + (-q.1 + 1) ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2 := by ring
    simp [twistTurn, bandCentre, bandCoord, e]
    constructor <;> ring

theorem bandCoord_norm_sq (h : Bool) (q : ℝ × ℝ) :
    (bandCoord h q).1 ^ 2 + (bandCoord h q).2 ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  cases h <;> simp [bandCoord, add_comm]

/-- The equation of a section of the standard surface. -/
def levelAt (D : ℝ) (q : ℝ × ℝ) : ℝ := (1 + D) / 2 * (1 - q.1 ^ 2) - (1 - D) / 2 * (1 - q.2 ^ 2)

theorem levelAt_bandCoord (h : Bool) (D : ℝ) (q : ℝ × ℝ) :
    levelAt (sideValue h * D) (bandCoord h q) = sideValue h * levelAt D q := by
  cases h <;> simp only [levelAt, bandCoord, sideValue, if_true, Bool.false_eq_true, if_false] <;>
    ring

theorem sideValue_ne_zero (h : Bool) : sideValue h ≠ 0 := by
  cases h <;> norm_num [sideValue]

/-- A point at height `u` given in the coordinates of a side. -/
def sidePoint (h : Bool) (q : ℝ × ℝ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    !₂[(bandCoord h q).1, (bandCoord h q).2, u]

@[simp] theorem sidePoint_apply_two (h : Bool) (q : ℝ × ℝ) (u : ℝ) : sidePoint h q u 2 = u := rfl

theorem sidePoint_coords (h : Bool) (q : ℝ × ℝ) (u : ℝ) :
    (sidePoint h q u 0, sidePoint h q u 1) = bandCoord h q := rfl

theorem bandMap_symm_apply (n : ℕ) (c : Fin n → ℤ) (i : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    (bandMap n c i).symm p =
      !₂[(twistTurn (bandCentre (bandSide n i)) (-bandTurn c i (p 2)) (p 0, p 1)).1,
        (twistTurn (bandCentre (bandSide n i)) (-bandTurn c i (p 2)) (p 0, p 1)).2, p 2] := rfl

/-- The profile between two saddles, as a function of the place between them. -/
def slabValue (v : ℝ) : ℝ := step v * step (1 - v)

theorem contDiff_slabValue : ContDiff ℝ ∞ slabValue :=
  contDiff_step.mul (contDiff_step.comp (contDiff_const.sub contDiff_id))

theorem step_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ step v := mul_nonneg h (stepSlope_pos v).le

theorem slabValue_mem {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) : slabValue v ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := step_nonneg hv.1
  have h1 := step_nonneg (sub_nonneg.2 hv.2)
  have h2 := (abs_le.1 (abs_step_le_one v)).2
  have h3 := (abs_le.1 (abs_step_le_one (1 - v))).2
  exact ⟨mul_nonneg h0 h1, mul_le_one₀ h2 h1 h3⟩

theorem pattern_slab {i : ℕ} (hi : i < n) {u : ℝ} (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) :
    pattern n u = sideValue (bandSide n i) * slabValue (u - i) := by
  rw [pattern_interval hi hu, neg_neg_one_pow, slabValue,
    show (i : ℝ) + 1 - u = 1 - (u - i) by ring]
  rfl

theorem slab_subset_Icc {i : ℕ} (hi : i < n) {u : ℝ} (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) :
    u ∈ Set.Icc (-(3 / 2) : ℝ) (n + 2) := by
  have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The equations of the standard surface in the coordinates of an interval between saddles. -/
theorem level_rim_sidePoint {i : ℕ} (hi : i < n) (q : ℝ × ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) :
    level n (sidePoint (bandSide n i) q u) =
        sideValue (bandSide n i) * levelAt (slabValue (u - i)) q ∧
      rim n (sidePoint (bandSide n i) q u) = q.1 ^ 2 + q.2 ^ 2 - 2 := by
  refine ⟨?_, ?_⟩
  · rw [← levelAt_bandCoord, ← pattern_slab hi hu]
    rfl
  · rw [rim_eq_of_mem_Icc (slab_subset_Icc hi hu), ← bandCoord_norm_sq (bandSide n i) q]
    rfl

/-- Points of an interval between two saddles that no turn of the interval moves. -/
theorem sidePoint_mem_surface_iff_of_fixed {i : ℕ} {q : ℝ × ℝ} {u : ℝ}
    (hu : u ∈ Set.Icc (i : ℝ) (i + 1)) (hq : ∀ θ, twistTurn (1, 0) θ q = q) :
    sidePoint (bandSide n i) q u ∈ surface n c ↔
      sidePoint (bandSide n i) q u ∈ standardSurface n := by
  rcases lt_or_ge u (i + 3 / 4) with h | h
  · rw [surface, mem_preimage, untwist_of_slab (by simpa using ⟨hu.1, h⟩)]
    have e : (bandMap n c i).symm (sidePoint (bandSide n i) q u) =
        sidePoint (bandSide n i) q u := by
      ext j
      show (_ : EuclideanSpace ℝ (Fin 3)) j = _
      fin_cases j <;>
        simp [bandMap_symm_apply, sidePoint, twistTurn_bandCoord, hq]
    rw [e]
  · refine (mem_surface_iff_of_notMem fun j _ hm => ?_).1
    simp only [sidePoint_apply_two] at hm
    rcases Nat.lt_trichotomy j i with h' | h' | h'
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
      linarith [hm.2]
    · subst h'
      linarith [hm.2]
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
      linarith [hm.1, hu.2]

/-! ### The loops -/

/-- The factor by which the plane loop differs from a circle. -/
def loopWidth (a : ℝ) : ℝ :=
  √(stepSlope ((1 - a) / 2) * stepSlope ((1 + a) / 2) / (2 * (1 + slabValue ((1 - a) / 2))))

theorem loopWidth_pos_arg {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    0 < stepSlope ((1 - a) / 2) * stepSlope ((1 + a) / 2) /
      (2 * (1 + slabValue ((1 - a) / 2))) := by
  have := (slabValue_mem (v := (1 - a) / 2) ⟨by linarith [ha.2], by linarith [ha.1]⟩).1
  have := stepSlope_pos ((1 - a) / 2)
  have := stepSlope_pos ((1 + a) / 2)
  positivity

theorem contDiffAt_loopWidth {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ loopWidth a := by
  have hs : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun a => stepSlope (g a) :=
    fun g hg => contDiff_stepSlope.comp hg
  have hD : ContDiff ℝ ∞ fun a : ℝ => slabValue ((1 - a) / 2) :=
    contDiff_slabValue.comp (by fun_prop)
  have := (slabValue_mem (v := (1 - a) / 2) ⟨by linarith [ha.2], by linarith [ha.1]⟩).1
  refine ContDiffAt.sqrt ?_ (loopWidth_pos_arg ha).ne'
  exact ((hs _ (by fun_prop)).mul (hs _ (by fun_prop))).contDiffAt.div
    ((contDiff_const.mul (contDiff_const.add hD)).contDiffAt) (by positivity)

/-- The first coordinate of the loop. -/
def loopX (t : ℝ) : ℝ := sin t * loopWidth (cos t)

theorem contDiff_loopX : ContDiff ℝ ∞ loopX :=
  contDiff_iff_contDiffAt.2 fun t => contDiff_sin.contDiffAt.mul
    ((contDiffAt_loopWidth ⟨neg_one_le_cos t, cos_le_one t⟩).comp t contDiff_cos.contDiffAt)

/-- The place between the saddles on the loop. -/
def loopPlace (t : ℝ) : ℝ := (1 - cos t) / 2

theorem loopPlace_mem (t : ℝ) : loopPlace t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold loopPlace; linarith [cos_le_one t], by unfold loopPlace; linarith [neg_one_le_cos t]⟩

theorem loopX_sq (t : ℝ) :
    (1 + slabValue (loopPlace t)) * loopX t ^ 2 = 2 * slabValue (loopPlace t) := by
  have h1 := (slabValue_mem (loopPlace_mem t)).1
  have e : (1 : ℝ) - loopPlace t = (1 + cos t) / 2 := by unfold loopPlace; ring
  rw [loopX, mul_pow, loopWidth, sq_sqrt (loopWidth_pos_arg ⟨neg_one_le_cos t, cos_le_one t⟩).le]
  rw [show (1 - cos t) / 2 = loopPlace t from rfl]
  have h2 : slabValue (loopPlace t) =
      loopPlace t * ((1 + cos t) / 2) *
        (stepSlope (loopPlace t) * stepSlope ((1 + cos t) / 2)) := by
    rw [slabValue, e, step, step]
    ring
  field_simp
  rw [h2]
  unfold loopPlace
  linear_combination stepSlope ((1 - cos t) / 2) * stepSlope ((1 + cos t) / 2) * sin_sq_add_cos_sq t

theorem periodic_loopX : Function.Periodic loopX (2 * π) := fun t => by simp [loopX]

theorem loopX_nonneg {t : ℝ} (h : 0 ≤ sin t) : 0 ≤ loopX t := mul_nonneg h (sqrt_nonneg _)

theorem loopX_nonpos {t : ℝ} (h : sin t ≤ 0) : loopX t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg h (sqrt_nonneg _)

/-- In the middle between the saddles the loop runs along the lines `a = ± 1`. -/
theorem loopX_sq_middle {t : ℝ} (h : loopPlace t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    loopX t ^ 2 = 1 := by
  have h' := loopX_sq t
  rw [slabValue, step_of_ge h.1, step_of_ge (by linarith [h.2]), one_mul] at h'
  linarith

/-- The loop between the saddles `i` and `i + 1`, as a curve of space. -/
def loopPoint (n i : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sidePoint (bandSide n i) (loopX t, 0) (i + loopPlace t)

theorem contDiff_loopPoint (n i : ℕ) : ContDiff ℝ ∞ (loopPoint n i) := by
  have h := contDiff_loopX
  refine contDiff_euclidean.2 fun j => ?_
  cases hb : bandSide n i <;> fin_cases j <;>
    simp [loopPoint, sidePoint, bandCoord, hb, loopPlace] <;> fun_prop

theorem periodic_loopPoint (n i : ℕ) : Function.Periodic (loopPoint n i) (2 * π) := fun t => by
  simp [loopPoint, periodic_loopX t, loopPlace]

theorem loopPoint_mem_standard {i : ℕ} (hi : i < n) (t : ℝ) :
    level n (loopPoint n i t) = 0 ∧ rim n (loopPoint n i t) < 0 := by
  have hu : (i : ℝ) + loopPlace t ∈ Set.Icc (i : ℝ) (i + 1) :=
    ⟨by linarith [(loopPlace_mem t).1], by linarith [(loopPlace_mem t).2]⟩
  obtain ⟨hl, hr⟩ := level_rim_sidePoint hi (loopX t, 0) hu
  have hD := slabValue_mem (loopPlace_mem t)
  have h := loopX_sq t
  refine ⟨?_, ?_⟩
  · rw [loopPoint, hl, add_sub_cancel_left, levelAt]
    simp only
    rw [show (1 + slabValue (loopPlace t)) / 2 * (1 - loopX t ^ 2) -
      (1 - slabValue (loopPlace t)) / 2 * (1 - (0 : ℝ) ^ 2) = 0 by linear_combination -h / 2,
      mul_zero]
  · rw [loopPoint, hr]
    simp only
    nlinarith [hD.1, hD.2, sq_nonneg (loopX t)]

theorem twistTurn_loopX (θ : ℝ) {x : ℝ} (hx : x = 1 ∨ x = -1) :
    twistTurn (1, 0) θ (x, 0) = (x, 0) := by
  rcases hx with rfl | rfl
  · simp [twistTurn]
  · have : Canon.PlatModel.twistCutoff ((-1 - 1) ^ 2) = 0 :=
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by norm_num))
    simp [twistTurn, this]

theorem loopPoint_mem_surface {i : ℕ} (hi : i < n) (t : ℝ) :
    loopPoint n i t ∈ surface n c ∧ loopPoint n i t ∉ edge n c := by
  have hu : (i : ℝ) + loopPlace t ∈ Set.Icc (i : ℝ) (i + 1) :=
    ⟨by linarith [(loopPlace_mem t).1], by linarith [(loopPlace_mem t).2]⟩
  obtain ⟨hl, hr⟩ := loopPoint_mem_standard hi t
  have huntwist : untwist n c (loopPoint n i t) = loopPoint n i t ∨
      ((∀ j < n, loopPoint n i t 2 ∉ Ioo ((j : ℝ) + 1 / 3) (j + 2 / 3))) := by
    by_cases h : loopPlace t ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · left
      rw [untwist_of_slab (i := i) (by
        simp only [loopPoint, sidePoint_apply_two]
        exact ⟨hu.1, by linarith [h.2]⟩)]
      have hx : loopX t = 1 ∨ loopX t = -1 :=
        sq_eq_one_iff.1 (loopX_sq_middle ⟨by linarith [h.1], by linarith [h.2]⟩)
      ext j
      show (_ : EuclideanSpace ℝ (Fin 3)) j = _
      fin_cases j <;>
        simp [bandMap_symm_apply, loopPoint, sidePoint, twistTurn_bandCoord,
          twistTurn_loopX _ hx]
    · right
      intro j _ hm
      simp only [loopPoint, sidePoint_apply_two] at hm
      rcases Nat.lt_trichotomy j i with h' | h' | h'
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
        linarith [hm.2, (loopPlace_mem t).1]
      · subst h'
        exact h ⟨by linarith [hm.1], by linarith [hm.2]⟩
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
        linarith [hm.1, (loopPlace_mem t).2]
  rcases huntwist with h | h
  · simp only [surface, edge, mem_preimage, h]
    exact ⟨⟨hl, hr.le⟩, fun e => hr.ne e.2⟩
  · obtain ⟨h1, h2⟩ := mem_surface_iff_of_notMem (c := c) h
    exact ⟨h1.2 ⟨hl, hr.le⟩, fun e => hr.ne (h2.1 e).2⟩

/-- The loop between the saddles `i` and `i + 1`. -/
def coreLoop (n : ℕ) (c : Fin n → ℤ) (i : Fin n) : C(Circle, surface n c) where
  toFun z := ⟨sidePoint (bandSide n i) ((z : ℂ).im * loopWidth (z : ℂ).re, 0)
      (i + (1 - (z : ℂ).re) / 2), by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    convert (loopPoint_mem_surface (c := c) i.2 t).1 using 1
    simp [loopPoint, loopX, loopPlace, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]⟩
  continuous_toFun := by
    have hre : Continuous fun z : Circle => (z : ℂ).re := by fun_prop
    have hw : Continuous fun z : Circle => loopWidth (z : ℂ).re :=
      (continuousOn_of_forall_continuousAt (s := Set.Icc (-1 : ℝ) 1) fun a ha =>
        (contDiffAt_loopWidth ha).continuousAt).comp_continuous hre fun z =>
          abs_le.1 ((Complex.abs_re_le_norm _).trans z.norm_coe.le)
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    cases hb : bandSide n i <;> fin_cases j <;> simp [bandCoord] <;> fun_prop

theorem coreLoop_exp (i : Fin n) (t : ℝ) :
    ((coreLoop n c i (Circle.exp t) : surface n c) : EuclideanSpace ℝ (Fin 3)) = loopPoint n i t :=
        by
  rw [show ((coreLoop n c i (Circle.exp t) : surface n c) : EuclideanSpace ℝ (Fin 3)) = sidePoint
      (bandSide n i)
      ((Circle.exp t : ℂ).im * loopWidth (Circle.exp t : ℂ).re, 0)
      (i + (1 - (Circle.exp t : ℂ).re) / 2) from rfl]
  simp [loopPoint, loopX, loopPlace, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

end Knot.SliceRibbon.Lisca.Chessboard
