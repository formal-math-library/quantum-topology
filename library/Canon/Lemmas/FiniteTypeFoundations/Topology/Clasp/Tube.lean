/-
Smooth tubes around the arcs of a row of clasps in the cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.EndDiscs
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface

/-!
# A row of clasps in the cube

Over each pair of end points a top arc and a bottom arc clasp: in the middle of the cube they are
hooks in the two vertical planes at the angle `π/4` with that of the pairs, and near the two faces
their legs are turned into the plane of the pairs and run straight and vertically at constant
speed.

A hook of size `λ` consists of the points `(λ C(T), λ (T C(T) - 1))`, up to a change of height
outside its round part, where `C` is `-1` before `-1`, `1` after `1` and increasing between.

## Main definitions

* `FiniteTypeFoundations.claspTube`: the tubes.

## Main results

* `FiniteTypeFoundations.contDiff_claspTube`, `injective_claspTube`: the tubes are smooth and
  disjointly embedded, for all parameters.
* `FiniteTypeFoundations.claspTube_of_le`, `claspTube_of_ge`: near the faces they are vertical.
* `FiniteTypeFoundations.claspTube_mem_openCube`: between their ends they lie in the open cube.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The profile `C` of a hook. -/
def hookSide (T : ℝ) : ℝ :=
  2 * smoothTransition ((T + 1) / 2) - 1

/-- The height of a hook over its centre before scaling. -/
def hookRise (T : ℝ) : ℝ :=
  T * hookSide T - 1

/-- The height of the point `T` of a hook of size `l`: on the round part proportional to `l`, on
the ends of the legs the same for all sizes. -/
def hookHeight (T l : ℝ) : ℝ :=
  3 / 5 * (hookRise T * (l + (1 / 3 - l) * smoothTransition (hookRise T)))

/-- The part of the way from the middle to the faces at a height of a leg. -/
def outward (T : ℝ) : ℝ :=
  smoothTransition (hookRise T - 2)

/-- The scale of the discs. -/
def discScale (T : ℝ) : ℝ :=
  1 / 4 + 3 / 4 * outward T

/-- The size of the hook through the disc coordinate `w`. -/
def hookSize (T : ℝ) (w : ℂ) : ℝ :=
  1 / 4 + discScale T * w.im / 12

/-- The parameter along a hook at the parameter `t` of the component. -/
def hookParam (t : ℝ) : ℝ :=
  6 * (2 * t - 1)

/-- The sign of a component: `1` for a top one, `-1` for a bottom one. -/
def faceSign {g f : ℕ} : ArcIndex g f → ℝ
  | .inl _ => 1
  | .inr _ => -1

/-- The number of the pair of a component. -/
def pair {g : ℕ} : ArcIndex g g → Fin g :=
  Sum.elim id id

/-- The angle of the plane of a component with the plane of the pairs. -/
def angle {g : ℕ} (a : ArcIndex g g) (T : ℝ) : ℝ :=
  faceSign a * (π / 4) * (1 - outward T)

end Clasp

open Clasp in
/-- The tubes around the top and bottom arcs of a row of `g` clasps. -/
def claspTube {g : ℕ} (a : ArcIndex g g) (p : ℝ × ℂ) : Space :=
  let T := hookParam p.1
  let r := faceSign a * (hookSize T p.2 * hookSide T)
  let b := discScale T * p.2.re / 12
  handlePoint (pair a) (r * cos (angle a T) + b * sin (angle a T))
    (r * sin (angle a T) - b * cos (angle a T)) (faceSign a * hookHeight T (hookSize T p.2))


namespace Clasp

variable {g f : ℕ} {T T' : ℝ}

theorem contDiff_hookSide : ContDiff ℝ ∞ hookSide :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const

theorem abs_hookSide_le (T : ℝ) : |hookSide T| ≤ 1 := by
  have h0 := smoothTransition.nonneg ((T + 1) / 2)
  have h1 := smoothTransition.le_one ((T + 1) / 2)
  rw [hookSide, abs_le]
  constructor <;> linarith

theorem hookSide_of_le (h : T ≤ -1) : hookSide T = -1 := by
  rw [hookSide, smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem hookSide_of_ge (h : 1 ≤ T) : hookSide T = 1 := by
  rw [hookSide, smoothTransition.one_of_one_le (by linarith)]; ring

theorem hookSide_zero : hookSide 0 = 0 := by
  rw [hookSide, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, smoothTransition_half]; ring

theorem monotone_hookSide : Monotone hookSide := fun a b h => by
  have := smoothTransition.monotone (show (a + 1) / 2 ≤ (b + 1) / 2 by linarith)
  simp only [hookSide]; linarith

theorem hookSide_lt (h : -1 ≤ T) (h' : T' ≤ 1) (hlt : T < T') : hookSide T < hookSide T' := by
  have := smoothTransition_lt_of_lt (show 0 ≤ (T + 1) / 2 by linarith)
    (show (T' + 1) / 2 ≤ 1 by linarith) (show (T + 1) / 2 < (T' + 1) / 2 by linarith)
  simp only [hookSide]; linarith

theorem abs_hookSide_lt (h : |T| < 1) : |hookSide T| < 1 := by
  rw [abs_lt] at h
  have h1 := hookSide_lt le_rfl h.2.le h.1
  have h2 := hookSide_lt h.1.le le_rfl h.2
  rw [hookSide_of_le le_rfl] at h1
  rw [hookSide_of_ge le_rfl] at h2
  exact abs_lt.2 ⟨h1, h2⟩

theorem mul_hookSide_eq (h : 1 ≤ |T|) : T * hookSide T = |T| := by
  rcases le_abs.1 h with h | h
  · rw [hookSide_of_ge h, mul_one, abs_of_nonneg (by linarith)]
  · rw [hookSide_of_le (by linarith), abs_of_nonpos (by linarith)]; ring

theorem hookRise_eq (h : 1 ≤ |T|) : hookRise T = |T| - 1 := by
  rw [hookRise, mul_hookSide_eq h]

theorem hookRise_nonneg_iff : 0 ≤ hookRise T ↔ 1 ≤ |T| := by
  refine ⟨fun h => ?_, fun h => by rw [hookRise_eq h]; linarith⟩
  by_contra hc
  rw [not_le] at hc
  have h1 : |T * hookSide T| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg T) (abs_hookSide_le T)) hc
  rw [hookRise] at h
  linarith [(abs_lt.1 h1).2]

theorem mul_hookSide_nonneg (T : ℝ) : 0 ≤ T * hookSide T := by
  rcases le_total 0 T with h | h
  · exact mul_nonneg h (hookSide_zero ▸ monotone_hookSide h)
  · exact mul_nonneg_of_nonpos_of_nonpos h (hookSide_zero ▸ monotone_hookSide h)

theorem neg_one_le_hookRise (T : ℝ) : -1 ≤ hookRise T := by
  rw [hookRise]; linarith [mul_hookSide_nonneg T]

theorem contDiff_hookRise : ContDiff ℝ ∞ hookRise :=
  (contDiff_id.mul contDiff_hookSide).sub contDiff_const

theorem contDiff_outward : ContDiff ℝ ∞ outward :=
  smoothTransition.contDiff.comp (contDiff_hookRise.sub contDiff_const)

theorem contDiff_discScale : ContDiff ℝ ∞ discScale :=
  contDiff_const.add (contDiff_const.mul contDiff_outward)

theorem contDiff_angle (a : ArcIndex g g) : ContDiff ℝ ∞ (angle a) :=
  contDiff_const.mul (contDiff_const.sub contDiff_outward)

theorem outward_of_le (h : hookRise T ≤ 2) : outward T = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem outward_of_ge (h : 3 ≤ hookRise T) : outward T = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem discScale_mem (T : ℝ) : discScale T ∈ Icc (1 / 4 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg (hookRise T - 2)
  have h1 := smoothTransition.le_one (hookRise T - 2)
  simp only [discScale, outward, mem_Icc]
  constructor <;> linarith

theorem faceSign_eq_or (a : ArcIndex g f) : faceSign a = 1 ∨ faceSign a = -1 := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem abs_faceSign (a : ArcIndex g f) : |faceSign a| = 1 := by
  rcases faceSign_eq_or a with h | h <;> simp [h]

theorem eq_of_faceSign_eq_of_pair_eq {a a' : ArcIndex g g} (hs : faceSign a = faceSign a')
    (hp : pair a = pair a') : a = a' := by
  rcases a with i | i <;> rcases a' with j | j <;> simp [faceSign, pair] at hs hp <;>
    first | exact congrArg _ hp | norm_num at hs

/-- The size of a hook through a point of the disc, where the disc is still small. -/
theorem hookSize_mem_of_le (h : hookRise T ≤ 2) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    hookSize T w ∈ Icc (5 / 24 : ℝ) (7 / 24) := by
  have := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  simp only [hookSize, discScale, outward_of_le h, mem_Icc]
  constructor <;> linarith

theorem hookSize_mem (T : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    hookSize T w ∈ Icc (1 / 12 : ℝ) (5 / 12) := by
  have := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  obtain ⟨h0, h1⟩ := discScale_mem T
  simp only [hookSize, mem_Icc]
  constructor <;> nlinarith

/-! ### Heights -/

theorem hookHeight_of_one_le {l : ℝ} (h : 1 ≤ hookRise T) : hookHeight T l = hookRise T / 5 := by
  rw [hookHeight, smoothTransition.one_of_one_le h]; ring

theorem hookHeight_of_nonpos {l : ℝ} (h : hookRise T ≤ 0) :
    hookHeight T l = 3 / 5 * (hookRise T * l) := by
  rw [hookHeight, smoothTransition.zero_of_nonpos h]; ring

/-- Below the point `1` of the rise a height is small. -/
theorem hookHeight_mem {l : ℝ} (hl : l ∈ Icc (5 / 24 : ℝ) (7 / 24)) (h : hookRise T < 1) :
    hookHeight T l ∈ Ioo (-(1 / 5) : ℝ) (1 / 5) := by
  rcases le_or_gt (hookRise T) 0 with h0 | h0
  · rw [hookHeight_of_nonpos h0]
    constructor <;> nlinarith [neg_one_le_hookRise T, hl.1, hl.2]
  · have s0 := smoothTransition.nonneg (hookRise T)
    have s1 := smoothTransition.le_one (hookRise T)
    have hm : l + (1 / 3 - l) * smoothTransition (hookRise T) ∈ Ioc (0 : ℝ) (1 / 3) :=
      ⟨by nlinarith [hl.1, hl.2], by nlinarith [hl.1, hl.2]⟩
    rw [hookHeight]
    constructor <;> nlinarith [hm.1, hm.2]

/-- The height increases along a leg. -/
theorem hookHeight_lt {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) (1 / 3)) (h : 0 ≤ hookRise T)
    (hlt : hookRise T < hookRise T') : hookHeight T l < hookHeight T' l := by
  have s0 := smoothTransition.nonneg (hookRise T)
  have hs := smoothTransition.monotone hlt.le
  have hm : 0 < l + (1 / 3 - l) * smoothTransition (hookRise T) := by nlinarith [hl.1, hl.2]
  have hm' : l + (1 / 3 - l) * smoothTransition (hookRise T) ≤
      l + (1 / 3 - l) * smoothTransition (hookRise T') := by nlinarith [hl.2]
  simp only [hookHeight]
  nlinarith [mul_le_mul_of_nonneg_left hm' (h.trans hlt.le), mul_lt_mul_of_pos_right hlt hm]

/-- A point of a hook determines its parameter and the size. -/
theorem hook_injective {l l' : ℝ} (hl : l ∈ Ioc (0 : ℝ) (1 / 3)) (hl' : l' ∈ Ioc (0 : ℝ) (1 / 3))
    (hc : l * hookSide T = l' * hookSide T') (hh : hookHeight T l = hookHeight T' l') :
    T = T' ∧ l = l' := by
  wlog hle : l ≤ l' generalizing T T' l l'
  · exact (this hl' hl hc.symm hh.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  by_cases h' : 1 ≤ |T'|
  · have e1 : |hookSide T'| = 1 := by
      rcases le_abs.1 h' with h'' | h''
      · simp [hookSide_of_ge h'']
      · simp [hookSide_of_le (show T' ≤ -1 by linarith)]
    have e := congrArg abs hc
    rw [abs_mul, abs_mul, abs_of_pos hl.1, abs_of_pos hl'.1, e1, mul_one] at e
    have hlle := mul_le_of_le_one_right hl.1.le (abs_hookSide_le T)
    obtain rfl : l = l' := by linarith
    have hCC := mul_left_cancel₀ hl.1.ne' hc
    have hT : 1 ≤ |T| := by
      by_contra hT
      rw [← hCC] at e1
      linarith [abs_hookSide_lt (not_le.1 hT)]
    have hR : hookRise T = hookRise T' := by
      rcases lt_trichotomy (hookRise T) (hookRise T') with h | h | h
      · exact absurd hh (hookHeight_lt hl (hookRise_nonneg_iff.2 hT) h).ne
      · exact h
      · exact absurd hh (hookHeight_lt hl (hookRise_nonneg_iff.2 h') h).ne'
    have hne : hookSide T' ≠ 0 := fun e => by simp [e] at e1
    rw [hookRise, hookRise, hCC] at hR
    exact ⟨mul_right_cancel₀ hne (by linarith), rfl⟩
  · have h'R : hookRise T' < 0 := not_le.1 (mt hookRise_nonneg_iff.1 h')
    have hR : hookRise T < 0 := by
      by_contra hR
      rw [not_lt] at hR
      have := smoothTransition.nonneg (hookRise T)
      rw [hookHeight_of_nonpos h'R.le, hookHeight] at hh
      nlinarith [mul_nonneg hR (show 0 ≤ l + (1 / 3 - l) * smoothTransition (hookRise T) by
        nlinarith [hl.1, hl.2]), mul_neg_of_neg_of_pos h'R hl'.1]
    have hT : |T| < 1 := not_le.1 (mt hookRise_nonneg_iff.2 (not_le.2 hR))
    rw [not_le] at h'
    rw [hookHeight_of_nonpos h'R.le, hookHeight_of_nonpos hR.le, hookRise, hookRise] at hh
    have key : l * hookSide T * (T - T') = l - l' := by linear_combination (5 / 3) * hh - T' * hc
    rw [abs_lt] at h' hT
    suffices hTT : T = T' from
      ⟨hTT, by rw [hTT, sub_self, mul_zero] at key; linarith⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hCC := hookSide_lt hT.1.le h'.2.le hlt
      rcases le_or_gt 0 (hookSide T) with hC | hC
      · nlinarith [hl.1, hl'.1, mul_le_mul_of_nonneg_right hle hC]
      · nlinarith [mul_neg_of_pos_of_neg hl.1 hC]
    · have hCC := hookSide_lt h'.1.le hT.2.le hlt
      rcases le_or_gt (hookSide T) 0 with hC | hC
      · nlinarith [hl.1, hl'.1, mul_le_mul_of_nonpos_right hle hC]
      · nlinarith [mul_pos hl.1 hC]

theorem hookParam_injective : Function.Injective hookParam := fun a b h => by
  simp only [hookParam] at h; linarith

theorem hookRise_le_five {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : hookRise (hookParam t) < 5 := by
  have h6 : |hookParam t| < 6 := abs_lt.2 (by
    obtain ⟨h0, h1⟩ := ht
    simp only [hookParam]; constructor <;> linarith)
  rcases le_or_gt 1 |hookParam t| with h | h
  · rw [hookRise_eq h]; linarith
  · linarith [not_le.1 (mt hookRise_nonneg_iff.1 (not_le.2 h))]

end Clasp

open Clasp

variable {g : ℕ}

theorem contDiff_claspTube (a : ArcIndex g g) : ContDiff ℝ ∞ (claspTube a) := by
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℂ => hookParam p.1 := by unfold hookParam; fun_prop
  have hC := contDiff_hookSide.comp hT
  have hR := contDiff_hookRise.comp hT
  have hD := contDiff_discScale.comp hT
  have hA := (contDiff_angle a).comp hT
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => smoothTransition (hookRise (hookParam p.1)) :=
    smoothTransition.contDiff.comp hR
  simp only [Function.comp_def] at hC hR hD hA
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [claspTube, handlePoint, hookSize, hookHeight, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

/-- The stretched first coordinate of a point of the tubes. -/
theorem handleCoord_claspTube (a : ArcIndex g g) (t : ℝ) (w : ℂ) :
    handleCoord g (pair a) (claspTube a (t, w)) =
      faceSign a * (hookSize (hookParam t) w * hookSide (hookParam t)) *
          cos (Clasp.angle a (hookParam t)) +
        discScale (hookParam t) * w.re / 12 * sin (Clasp.angle a (hookParam t)) := by
  simp [claspTube, handleCoord_handlePoint]

/-- The two horizontal coordinates of a point of the tubes are small. -/
theorem abs_claspTube_le (a : ArcIndex g g) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |handleCoord g (pair a) (claspTube a (t, w))| ≤ 5 / 12 ∧
      |claspTube a (t, w) 1| ≤ 5 / 12 := by
  rw [handleCoord_claspTube]
  set T := hookParam t with hT
  set r := faceSign a * (hookSize T w * hookSide T) with hr
  set b := discScale T * w.re / 12 with hb
  have h1 : claspTube a (t, w) 1 = r * sin (Clasp.angle a T) - b * cos (Clasp.angle a T) := by
    simp [claspTube, handlePoint, hr, hb, hT]
  have hsq : r ^ 2 + b ^ 2 ≤ (5 / 12) ^ 2 := by
    obtain ⟨hd0, hd1⟩ := discScale_mem T
    obtain ⟨hl0, hl1⟩ := hookSize_mem T hw
    have hn : w.re ^ 2 + w.im ^ 2 ≤ 4 := by
      have e := Complex.sq_norm w
      rw [Complex.normSq_apply] at e
      nlinarith [norm_nonneg w]
    have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
    have hC : hookSide T ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_hookSide_le T)
    have hr2 : r ^ 2 ≤ hookSize T w ^ 2 := by
      rw [hr]
      rcases faceSign_eq_or a with h | h <;> rw [h] <;>
        nlinarith [mul_le_mul_of_nonneg_left hC (sq_nonneg (hookSize T w))]
    have e : hookSize T w ^ 2 + b ^ 2 =
        1 / 16 + discScale T * w.im / 24 + discScale T ^ 2 * (w.re ^ 2 + w.im ^ 2) / 144 := by
      rw [hb, hookSize]; ring
    nlinarith [mul_le_mul (show discScale T ^ 2 ≤ 1 by nlinarith) hn (by positivity) zero_le_one]
  constructor
  · refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [sin_sq_add_cos_sq (Clasp.angle a T),
      sq_nonneg (r * sin (Clasp.angle a T) - b * cos (Clasp.angle a T))]
  · rw [h1]
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    nlinarith [sin_sq_add_cos_sq (Clasp.angle a T),
      sq_nonneg (r * cos (Clasp.angle a T) + b * sin (Clasp.angle a T))]

theorem claspTube_mem_openCube (a : ArcIndex g g) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : claspTube a (t, w) ∈ openCube := by
  obtain ⟨hX, hy⟩ := abs_claspTube_le a t hw
  refine ⟨abs_zero_lt_one (i := pair a) (by linarith), by linarith, ?_⟩
  have e : claspTube a (t, w) 2 =
      faceSign a * hookHeight (hookParam t) (hookSize (hookParam t) w) := by
    simp [claspTube, handlePoint]
  rw [e, abs_mul, abs_faceSign, one_mul]
  rcases lt_or_ge (hookRise (hookParam t)) 1 with h | h
  · have := hookHeight_mem (hookSize_mem_of_le (h.le.trans one_le_two) hw) h
    exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [hookHeight_of_one_le h, abs_of_pos (by linarith)]
    linarith [hookRise_le_five ht]

/-- At the start of a component its tube is the end disc moved vertically. -/
theorem claspTube_of_le (a : ArcIndex g g) {t : ℝ} (ht : t ≤ 1 / 6) (w : ℂ) :
    claspTube a (t, w) = flatEnd a false w - (12 / 5 * (faceSign a * t)) • vertical := by
  have hT : hookParam t ≤ -4 := by unfold hookParam; linarith
  have hR : hookRise (hookParam t) = -hookParam t - 1 := by
    rw [hookRise, hookSide_of_le (by linarith)]; ring
  have ho : outward (hookParam t) = 1 := outward_of_ge (by linarith)
  have hh := hookHeight_of_one_le (l := hookSize (hookParam t) w) (T := hookParam t) (by linarith)
  rcases a with i | i <;>
  · simp only [claspTube]
    rw [hh, hR]
    simp only [ hookSide_of_le (show hookParam t ≤ -1 by linarith), hookSize,
      discScale, Clasp.angle, ho]
    ext k
    fin_cases k <;>
      simp [handlePoint, flatEnd, vertical, pair, faceSign, ArcIndex.endX, ArcIndex.rightEnd,
        ArcIndex.footWidth, ArcIndex.isTop, pairPoint, faceHeight, hookParam] <;>
      field_simp <;> ring

/-- At the end of a component its tube is the end disc moved vertically. -/
theorem claspTube_of_ge (a : ArcIndex g g) {t : ℝ} (ht : 5 / 6 ≤ t) (w : ℂ) :
    claspTube a (t, w) = flatEnd a true w - (12 / 5 * (faceSign a * (1 - t))) • vertical := by
  have hT : 4 ≤ hookParam t := by unfold hookParam; linarith
  have hR : hookRise (hookParam t) = hookParam t - 1 := by
    rw [hookRise, hookSide_of_ge (by linarith)]; ring
  have ho : outward (hookParam t) = 1 := outward_of_ge (by linarith)
  have hh := hookHeight_of_one_le (l := hookSize (hookParam t) w) (T := hookParam t) (by linarith)
  rcases a with i | i <;>
  · simp only [claspTube]
    rw [hh, hR]
    simp only [ hookSide_of_ge (show 1 ≤ hookParam t by linarith), hookSize,
      discScale, Clasp.angle, ho]
    ext k
    fin_cases k <;>
      simp [handlePoint, flatEnd, vertical, pair, faceSign, ArcIndex.endX, ArcIndex.rightEnd,
        ArcIndex.footWidth, ArcIndex.isTop, pairPoint, faceHeight, hookParam] <;>
      field_simp <;> ring

theorem claspTube_zero (a : ArcIndex g g) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    claspTube a (0, w) = (endPoint a false w : Space) := by
  rw [claspTube_of_le a (by norm_num) w, flatEnd_eq a _ hw]; simp

theorem claspTube_one (a : ArcIndex g g) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    claspTube a (1, w) = (endPoint a true w : Space) := by
  rw [claspTube_of_ge a (by norm_num) w, flatEnd_eq a _ hw]; simp

/-- The tubes are disjointly embedded, for all parameters. -/
theorem injOn_claspTube : InjOn (fun p : ArcIndex g g × ℝ × ℂ => claspTube p.1 p.2)
    {p | ‖p.2.2‖ ≤ 2} := by
  rintro ⟨a, t, w⟩ (hw : ‖w‖ ≤ 2) ⟨a', t', w'⟩ (hw' : ‖w'‖ ≤ 2) e
  simp only at e
  obtain ⟨hX, -⟩ := abs_claspTube_le a t hw
  obtain ⟨hX', -⟩ := abs_claspTube_le a' t' hw'
  have hp : pair a = pair a' := by
    by_contra hne
    rw [← e] at hX'
    linarith [one_le_abs_handleCoord_add hne (claspTube a (t, w))]
  have e0 := congrArg (handleCoord g (pair a)) e
  rw [handleCoord_claspTube, hp, handleCoord_claspTube] at e0
  have e1 := congrArg (fun q : Space => q 1) e
  have e2 := congrArg (fun q : Space => q 2) e
  simp only [claspTube, handlePoint, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val] at e1 e2
  set T := hookParam t with hT
  set T' := hookParam t' with hT'
  -- both rises are at least one or both are less
  have hlow : ∀ {T : ℝ} {w : ℂ}, ‖w‖ ≤ 2 → hookRise T < 1 →
      hookHeight T (hookSize T w) ∈ Ioo (-(1 / 5) : ℝ) (1 / 5) := fun hw h =>
    hookHeight_mem (hookSize_mem_of_le (h.le.trans one_le_two) hw) h
  by_cases hsa : faceSign a = faceSign a'
  · obtain rfl := eq_of_faceSign_eq_of_pair_eq hsa hp
    have hs0 : faceSign a ≠ 0 := fun h => by simpa [h] using abs_faceSign a
    have hh := mul_left_cancel₀ hs0 e2
    have hboth : outward T = outward T' := by
      rcases lt_or_ge (hookRise T) 1 with h | h <;> rcases lt_or_ge (hookRise T') 1 with h' | h'
      · rw [outward_of_le (by linarith), outward_of_le (by linarith)]
      · rw [hookHeight_of_one_le h'] at hh
        linarith [(hlow hw h).2]
      · rw [hookHeight_of_one_le h] at hh
        linarith [(hlow hw' h').2]
      · rw [hookHeight_of_one_le h, hookHeight_of_one_le h'] at hh
        rw [outward, outward, show hookRise T = hookRise T' by linarith]
    have hθ : Clasp.angle a T = Clasp.angle a T' := by rw [Clasp.angle, Clasp.angle, hboth]
    have hd : discScale T = discScale T' := by rw [discScale, discScale, hboth]
    rw [← hθ] at e0 e1
    have hsc := sin_sq_add_cos_sq (Clasp.angle a T)
    have hr : hookSize T w * hookSide T = hookSize T' w' * hookSide T' :=
      mul_left_cancel₀ hs0 (by
        linear_combination cos (Clasp.angle a T) * e0 + sin (Clasp.angle a T) * e1 -
          (faceSign a * (hookSize T w * hookSide T) -
            faceSign a * (hookSize T' w' * hookSide T')) * hsc)
    have hb : discScale T * w.re / 12 = discScale T' * w'.re / 12 := by
      linear_combination sin (Clasp.angle a T) * e0 - cos (Clasp.angle a T) * e1 -
        (discScale T * w.re / 12 - discScale T' * w'.re / 12) * hsc
    suffices hTl : T = T' ∧ hookSize T w = hookSize T' w' by
      obtain rfl := hookParam_injective hTl.1
      have hd0 : discScale T ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (discScale_mem T).1)
      have him := hTl.2
      simp only [hookSize] at him
      refine Prod.ext rfl (Prod.ext rfl (Complex.ext ?_ ?_))
      · exact mul_left_cancel₀ hd0 (by linarith)
      · exact mul_left_cancel₀ hd0 (by linarith)
    rcases lt_or_ge (hookRise T) 1 with h | h
    · have h' : hookRise T' < 1 := by
        by_contra h'
        rw [hookHeight_of_one_le (not_lt.1 h')] at hh
        linarith [(hlow hw h).2]
      have hl := hookSize_mem_of_le (h.le.trans one_le_two) hw
      have hl' := hookSize_mem_of_le (h'.le.trans one_le_two) hw'
      exact hook_injective ⟨by linarith [hl.1], by linarith [hl.2]⟩
        ⟨by linarith [hl'.1], by linarith [hl'.2]⟩ hr hh
    · have h' : 1 ≤ hookRise T' := by
        by_contra h'
        rw [hookHeight_of_one_le h] at hh
        linarith [(hlow hw' (not_le.1 h')).2]
      rw [hookHeight_of_one_le h, hookHeight_of_one_le h'] at hh
      have hT1 := hookRise_nonneg_iff.1 (zero_le_one.trans h)
      have hT1' := hookRise_nonneg_iff.1 (zero_le_one.trans h')
      have hl := hookSize_mem T hw
      have hl' := hookSize_mem T' hw'
      rw [hookRise_eq hT1, hookRise_eq hT1'] at hh
      have habs : |T| = |T'| := by linarith
      rcases abs_eq_abs.1 habs with hTT | hTT
      · refine ⟨hTT, mul_right_cancel₀ (b := hookSide T) (fun h0 => ?_) (by rw [hr, hTT])⟩
        have := mul_hookSide_eq hT1
        rw [h0, mul_zero] at this
        linarith
      · exfalso
        rcases le_abs.1 hT1 with h1 | h1
        · rw [hookSide_of_ge h1, hookSide_of_le (show T' ≤ -1 by linarith)] at hr
          linarith [hl.1, hl'.1]
        · rw [hookSide_of_le (show T ≤ -1 by linarith),
            hookSide_of_ge (show 1 ≤ T' by linarith)] at hr
          linarith [hl.1, hl'.1]
  · exfalso
    have hopp : faceSign a' = -faceSign a := by
      rcases faceSign_eq_or a with h | h <;> rcases faceSign_eq_or a' with h' | h' <;>
        first | exact absurd (h.trans h'.symm) hsa | simp [h, h']
    have hs0 : faceSign a ≠ 0 := fun h => by simpa [h] using abs_faceSign a
    have hh : hookHeight T (hookSize T w) = -hookHeight T' (hookSize T' w') :=
      mul_left_cancel₀ hs0 (by rw [e2, hopp]; ring)
    rcases lt_or_ge (hookRise T) 1 with h | h
    · have h' : hookRise T' < 1 := by
        by_contra h'
        rw [hookHeight_of_one_le (not_lt.1 h')] at hh
        linarith [(hlow hw h).1, not_lt.1 h']
      have hl := hookSize_mem_of_le (h.le.trans one_le_two) hw
      have hl' := hookSize_mem_of_le (h'.le.trans one_le_two) hw'
      rw [Clasp.angle, Clasp.angle, outward_of_le (h.le.trans one_le_two),
        outward_of_le (h'.le.trans one_le_two), sub_zero, mul_one, mul_one, hopp] at e0 e1
      simp only [discScale, outward_of_le (h.le.trans one_le_two),
        outward_of_le (h'.le.trans one_le_two), mul_zero, add_zero] at e0 e1
      have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
      have hre' := abs_le.1 ((Complex.abs_re_le_norm w').trans hw')
      have h2 : 0 < √2 / 2 := by positivity
      have hsmall : ∀ {l C x : ℝ}, l ∈ Icc (5 / 24 : ℝ) (7 / 24) →
          l * C = x → -(1 / 24) ≤ x → x ≤ 1 / 24 → |C| < 1 := fun {l C x} hl hx h0 h1 =>
        abs_lt.2 ⟨by nlinarith [hl.1], by nlinarith [hl.1]⟩
      have hneg : ∀ {T l : ℝ}, |hookSide T| < 1 → l ∈ Icc (5 / 24 : ℝ) (7 / 24) →
          hookHeight T l < 0 := fun {T l} hC hl => by
        have hR : hookRise T < 0 := by
          by_contra hR
          have hT := hookRise_nonneg_iff.1 (not_lt.1 hR)
          rcases le_abs.1 hT with hT' | hT'
          · simp [hookSide_of_ge hT'] at hC
          · simp [hookSide_of_le (show T ≤ -1 by linarith)] at hC
        rw [hookHeight_of_nonpos hR.le]
        nlinarith [hl.1]
      rcases faceSign_eq_or a with hs | hs <;>
        simp [hs, cos_pi_div_four, sin_pi_div_four] at e0 e1
      all_goals
        have k0 := mul_right_cancel₀ (b := √2 / 2)
          (a := hookSize T w * hookSide T) (c := -(1 / 4 * w'.re / 12)) h2.ne'
          (by first | linear_combination (e0 + e1) / 2 | linear_combination (-e0 + e1) / 2)
        have k1 := mul_right_cancel₀ (b := √2 / 2)
          (a := hookSize T' w' * hookSide T') (c := -(1 / 4 * w.re / 12)) h2.ne'
          (by first | linear_combination (e0 - e1) / 2 | linear_combination -(e0 + e1) / 2)
        linarith [hneg (hsmall hl k0 (by linarith) (by linarith)) hl,
          hneg (hsmall hl' k1 (by linarith) (by linarith)) hl']
    · rw [hookHeight_of_one_le h] at hh
      rcases lt_or_ge (hookRise T') 1 with h' | h'
      · linarith [(hlow hw' h').1]
      · rw [hookHeight_of_one_le h'] at hh; linarith


end FiniteTypeFoundations

end
