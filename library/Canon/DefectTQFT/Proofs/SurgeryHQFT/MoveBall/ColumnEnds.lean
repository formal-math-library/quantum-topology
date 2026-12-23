/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ColumnChart
import Canon.Lemmas.LatticeConjectures.Skein.Loop.BendMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning the framings at the ends of a column

Near each end of the column a shear along the lines on which a form `X + λ Y` is constant turns
the horizontal vectors at three given values of the form by given amounts and moves no point
with such a value.  It is undone by the shear with opposite amounts, so a reading followed by it
has the inverse chart preceded by that one.

## Main definitions

* `DefectTQFT.MoveBall.bend`: a function with three given zeros and slopes there.
* `DefectTQFT.MoveBall.EndTurns`: the data at the two ends, with `EndTurns.shear`.
* `DefectTQFT.MoveBall.ColumnShape.turnedRead`, `DefectTQFT.MoveBall.ColumnShape.turnedChart`.

## Main results

* `DefectTQFT.MoveBall.EndTurns.shear_bottom`, `DefectTQFT.MoveBall.EndTurns.shear_top`: the
  effect on points and vectors at the ends.
-/

open Set Filter RibbonGraphB
open LatticeConjectures.Skein (IsPositiveMap)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

/-- A function with zeros at the places `r` and slopes `s` there. -/
def bend (r s : Fin 3 → ℝ) (l : ℝ) : ℝ :=
  ∑ i, s i * (l - r i) * ∏ j ∈ Finset.univ.erase i, ((l - r j) / (r i - r j)) ^ 2

theorem contDiff_bend (r s : Fin 3 → ℝ) : ContDiff ℝ ∞ (bend r s) := by
  unfold bend
  fun_prop

theorem bend_root (r s : Fin 3 → ℝ) (k : Fin 3) : bend r s (r k) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i = k
  · simp [h]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ k⟩) (by simp)]
    ring

theorem hasDerivAt_bend {r : Fin 3 → ℝ} (hr : Function.Injective r) (s : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (bend r s) (s k) (r k) := by
  have hterm : ∀ i, HasDerivAt
      (fun l => s i * (l - r i) * ∏ j ∈ Finset.univ.erase i, ((l - r j) / (r i - r j)) ^ 2)
      (if i = k then s k else 0) (r k) := by
    intro i
    have hf : DifferentiableAt ℝ
        (fun l => ∏ j ∈ Finset.univ.erase i, ((l - r j) / (r i - r j)) ^ 2) (r k) := by
      fun_prop
    have h := (((hasDerivAt_id' (r k)).sub_const (r i)).const_mul (s i)).mul hf.hasDerivAt
    refine h.congr_deriv ?_
    split_ifs with hik
    · subst hik
      rw [Finset.prod_eq_one fun j hj => by
        rw [div_self (sub_ne_zero.2 (hr.ne (Finset.ne_of_mem_erase hj).symm)), one_pow]]
      simp
    · have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hk (by simp)]
      have he : deriv (fun l => ∏ j ∈ Finset.univ.erase i, ((l - r j) / (r i - r j)) ^ 2)
          (r k) = 0 := by
        simp only [← Finset.mul_prod_erase _ _ hk]
        refine HasDerivAt.deriv ?_
        have h₁ : DifferentiableAt ℝ (fun l => ∏ j ∈ (Finset.univ.erase i).erase k,
            ((l - r j) / (r i - r j)) ^ 2) (r k) := by fun_prop
        refine (((((hasDerivAt_id' (r k)).sub_const (r k)).div_const (r i - r k)).pow 2).mul
          h₁.hasDerivAt).congr_deriv ?_
        simp
      rw [he]
      ring
  refine ((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => hterm i).congr_of_eventuallyEq
    (Eventually.of_forall fun l => by simp [bend])).congr_deriv ?_
  simp

/-- **The turns of the framings at the bottom and at the top of a column.** -/
structure EndTurns where
  /-- The coefficient of the form that the turns preserve, at each end. -/
  ratio : Bool → ℝ
  /-- The values of the form at the three points of an end. -/
  root : Bool → Fin 3 → ℝ
  /-- The amounts of the turns at those points. -/
  slope : Bool → Fin 3 → ℝ

namespace EndTurns

variable (T : EndTurns)

/-- The opposite turns. -/
def reverse : EndTurns :=
  ⟨T.ratio, T.root, fun top i => -T.slope top i⟩

/-- How much of the bottom turn acts at a height. -/
def lowWeight (h : ℝ) : ℝ :=
  Real.smoothTransition (2 - 40 * h)

/-- How much of the top turn acts at a height. -/
def highWeight (h : ℝ) : ℝ :=
  Real.smoothTransition (2 - 40 * (1 - h))

/-- The coefficient of the preserved form at a height. -/
def ratioAt (h : ℝ) : ℝ :=
  T.ratio false + (T.ratio true - T.ratio false) * Real.smoothTransition (3 * h - 1)

/-- The displacement across the lines at a value of the form and a height. -/
def push (q : ℝ × ℝ) : ℝ :=
  lowWeight q.2 * bend (T.root false) (T.slope false) q.1 +
    highWeight q.2 * bend (T.root true) (T.slope true) q.1

/-- The preserved form. -/
def form (x : ℝ × ℝ × ℝ) : ℝ :=
  x.1 + T.ratioAt x.2.2 * x.2.1

/-- **The shear that makes the turns.** -/
def shear (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 - T.ratioAt x.2.2 * T.push (T.form x, x.2.2), x.2.1 + T.push (T.form x, x.2.2), x.2.2)

theorem push_reverse (q : ℝ × ℝ) : T.reverse.push q = -T.push q := by
  simp only [push, reverse, bend, neg_mul, Finset.sum_neg_distrib]
  ring

theorem form_shear (x : ℝ × ℝ × ℝ) : T.form (T.shear x) = T.form x := by
  simp only [form, shear]
  ring

theorem reverse_shear_shear (x : ℝ × ℝ × ℝ) : T.reverse.shear (T.shear x) = x := by
  have hf : T.reverse.form (T.shear x) = T.form x := T.form_shear x
  rw [shear, hf, push_reverse]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [shear, show T.reverse.ratioAt = T.ratioAt from rfl]

theorem shear_reverse_shear (x : ℝ × ℝ × ℝ) : T.shear (T.reverse.shear x) = x := by
  have h := T.reverse.reverse_shear_shear x
  rwa [show T.reverse.reverse = T by simp [reverse]] at h

theorem contDiff_ratioAt : ContDiff ℝ ∞ T.ratioAt :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem contDiff_push : ContDiff ℝ ∞ T.push :=
  ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_snd))).mul
    ((contDiff_bend _ _).comp contDiff_fst)).add
  ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_snd)))).mul
    ((contDiff_bend _ _).comp contDiff_fst))

theorem contDiff_shear : ContDiff ℝ ∞ T.shear := by
  have hr := T.contDiff_ratioAt
  have hp := T.contDiff_push
  unfold shear form
  fun_prop

/-- The derivative of the shear along a horizontal vector. -/
theorem fderiv_shear_horizontal (x : ℝ × ℝ × ℝ) (a b : ℝ) :
    fderiv ℝ T.shear x (a, b, 0) =
      (a - T.ratioAt x.2.2 *
          (deriv (fun l => T.push (l, x.2.2)) (T.form x) * (a + T.ratioAt x.2.2 * b)),
        b + deriv (fun l => T.push (l, x.2.2)) (T.form x) * (a + T.ratioAt x.2.2 * b), 0) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • ((a, b, 0) : ℝ × ℝ × ℝ)) (a, b, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b, 0) : ℝ × ℝ × ℝ)).const_add x
  have h₁ := (T.contDiff_shear.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  refine h₁.unique ?_
  have haff : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + t * d) d 0 := fun c d => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hd : DifferentiableAt ℝ (fun l => T.push (l, x.2.2)) (T.form x) :=
    ((T.contDiff_push.differentiable (by simp) _).comp (T.form x)
      (differentiableAt_id.prodMk (differentiableAt_const _)))
  have hp : HasDerivAt (fun t : ℝ => T.push (T.form x + t * (a + T.ratioAt x.2.2 * b), x.2.2))
      (deriv (fun l => T.push (l, x.2.2)) (T.form x) * (a + T.ratioAt x.2.2 * b)) 0 := by
    have h₂ : HasDerivAt (fun l => T.push (l, x.2.2)) (deriv (fun l => T.push (l, x.2.2))
        (T.form x)) ((fun t : ℝ => T.form x + t * (a + T.ratioAt x.2.2 * b)) 0) := by
      simpa using hd.hasDerivAt
    exact h₂.comp (h := fun t : ℝ => T.form x + t * (a + T.ratioAt x.2.2 * b)) (0 : ℝ) (haff _ _)
  refine (((haff x.1 a).sub (hp.const_mul (T.ratioAt x.2.2))).prodMk
    (((haff x.2.1 b).add hp).prodMk (hasDerivAt_const (0 : ℝ) x.2.2))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  have hx : x + t • ((a, b, 0) : ℝ × ℝ × ℝ) = (x.1 + t * a, x.2.1 + t * b, x.2.2) := by
    ext <;> simp
  have hf : T.form (x.1 + t * a, x.2.1 + t * b, x.2.2) =
      T.form x + t * (a + T.ratioAt x.2.2 * b) := by
    simp only [form]
    ring
  simp only [Function.comp_apply, hx, shear, hf, Pi.add_apply, Pi.sub_apply]

theorem fderiv_shear_height (x v : ℝ × ℝ × ℝ) : (fderiv ℝ T.shear x v).2.2 = v.2.2 := by
  have h₂ : HasFDerivAt (fun y => (T.shear y).2.2) _ x :=
    ((T.contDiff_shear.differentiable (by simp) x).hasFDerivAt).snd.snd
  have h₁ : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2) _ x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  simpa using DFunLike.congr_fun (h₂.unique h₁) v

/-- **The shear is a positive map**: its Jacobian is one. -/
theorem isPositiveMap_shear : IsPositiveMap T.shear univ := by
  refine ⟨T.contDiff_shear.contDiffOn,
    (Function.LeftInverse.injective T.reverse_shear_shear).injOn, fun x _ => ?_⟩
  have h₃ := T.fderiv_shear_height x (0, 0, 1)
  rw [T.fderiv_shear_horizontal x 1 0, T.fderiv_shear_horizontal x 0 1]
  simp only [det3, h₃, mul_one, mul_zero, add_zero, zero_add, zero_sub]
  ring_nf
  norm_num

/-- Between the ends nothing moves. -/
theorem shear_of_mem {x : ℝ × ℝ × ℝ} (h : x.2.2 ∈ Icc (1 / 20 : ℝ) (19 / 20)) : T.shear x = x := by
  have h₁ : lowWeight x.2.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [h.1])
  have h₂ : highWeight x.2.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [h.2])
  simp [shear, push, h₁, h₂]

/-- Strictly between the ends the shear is the identity near each point. -/
theorem shear_eventuallyEq {x : ℝ × ℝ × ℝ} (h : x.2.2 ∈ Ioo (1 / 20 : ℝ) (19 / 20)) :
    T.shear =ᶠ[𝓝 x] id := by
  filter_upwards [((continuous_snd.comp continuous_snd).continuousAt (x := x)).preimage_mem_nhds
    (isOpen_Ioo.mem_nhds h)] with y hy
  exact T.shear_of_mem (Ioo_subset_Icc_self hy)

/-- **At the bottom** a point with one of the three values stays, and a horizontal vector there
is turned by the amount of that value, weighted by the height. -/
theorem shear_bottom (hr : Function.Injective (T.root false)) {x : ℝ × ℝ × ℝ} {k : Fin 3}
    (hh : x.2.2 ≤ 1 / 3) (hk : x.1 + T.ratio false * x.2.1 = T.root false k) :
    T.shear x = x ∧ ∀ a b, fderiv ℝ T.shear x (a, b, 0) =
      (a - T.ratio false * (lowWeight x.2.2 * T.slope false k * (a + T.ratio false * b)),
        b + lowWeight x.2.2 * T.slope false k * (a + T.ratio false * b), 0) := by
  have hratio : T.ratioAt x.2.2 = T.ratio false := by
    simp [ratioAt, Real.smoothTransition.zero_of_nonpos (show 3 * x.2.2 - 1 ≤ 0 by linarith)]
  have hhigh : highWeight x.2.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hform : T.form x = T.root false k := by rw [form, hratio, hk]
  refine ⟨by simp [shear, push, hhigh, hform, bend_root], fun a b => ?_⟩
  have hd : deriv (fun l => T.push (l, x.2.2)) (T.form x) = lowWeight x.2.2 * T.slope false k := by
    simp only [push, hhigh, zero_mul, add_zero, hform]
    exact ((hasDerivAt_bend hr (T.slope false) k).const_mul _).deriv
  rw [fderiv_shear_horizontal, hd, hratio]

/-- **At the top** a point with one of the three values stays, and a horizontal vector there
is turned by the amount of that value, weighted by the height. -/
theorem shear_top (hr : Function.Injective (T.root true)) {x : ℝ × ℝ × ℝ} {k : Fin 3}
    (hh : 2 / 3 ≤ x.2.2) (hk : x.1 + T.ratio true * x.2.1 = T.root true k) :
    T.shear x = x ∧ ∀ a b, fderiv ℝ T.shear x (a, b, 0) =
      (a - T.ratio true * (highWeight x.2.2 * T.slope true k * (a + T.ratio true * b)),
        b + highWeight x.2.2 * T.slope true k * (a + T.ratio true * b), 0) := by
  have hratio : T.ratioAt x.2.2 = T.ratio true := by
    simp [ratioAt, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * x.2.2 - 1 by linarith)]
  have hlow : lowWeight x.2.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hform : T.form x = T.root true k := by rw [form, hratio, hk]
  refine ⟨by simp [shear, push, hlow, hform, bend_root], fun a b => ?_⟩
  have hd : deriv (fun l => T.push (l, x.2.2)) (T.form x) = highWeight x.2.2 * T.slope true k := by
    simp only [push, hlow, zero_mul, zero_add, hform]
    exact ((hasDerivAt_bend hr (T.slope true) k).const_mul _).deriv
  rw [fderiv_shear_horizontal, hd, hratio]

/-- Next to the bottom of the cube and below it the bottom turn acts fully. -/
theorem lowWeight_of_le {h : ℝ} (hh : h ≤ 1 / 40) : lowWeight h = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Next to the top of the cube and above it the top turn acts fully. -/
theorem highWeight_of_ge {h : ℝ} (hh : 39 / 40 ≤ h) : highWeight h = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

end EndTurns

namespace ColumnShape

variable (S : ColumnShape) (T : EndTurns)

/-- A reading with its framings turned at the ends. -/
def turnedRead : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  T.shear ∘ S.read

/-- The chart of a turned reading. -/
def turnedChart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  S.chart ∘ T.reverse.shear

theorem turnedRead_turnedChart : Function.LeftInverse (S.turnedRead T) (S.turnedChart T) :=
  fun q => by simp [turnedRead, turnedChart, S.read_chart, T.shear_reverse_shear]

theorem turnedChart_turnedRead : Function.LeftInverse (S.turnedChart T) (S.turnedRead T) :=
  fun x => by simp [turnedRead, turnedChart, S.chart_read, T.reverse_shear_shear]

theorem contDiff_turnedChart : ContDiff ℝ ∞ (S.turnedChart T) :=
  S.contDiff_chart.comp T.reverse.contDiff_shear

theorem turnedChart_height (q : ℝ × ℝ × ℝ) :
    (S.turnedChart T q).2.2 = S.levelHomeomorph.symm q.2.2 :=
  S.chart_height _

/-- The reading is a positive map. -/
theorem isPositiveMap_read : IsPositiveMap S.read univ :=
  ⟨S.contDiff_read.contDiffOn, (Function.LeftInverse.injective S.chart_read).injOn,
    fun x _ => S.det3_read_pos x⟩

theorem isPositiveMap_turnedRead : IsPositiveMap (S.turnedRead T) univ :=
  T.isPositiveMap_shear.comp_univ S.isPositiveMap_read

theorem isPositiveMap_turnedChart : IsPositiveMap (S.turnedChart T) univ :=
  S.isPositiveMap_chart.comp_univ T.reverse.isPositiveMap_shear

/-- A turned reading sends the points of a column's chart to their height. -/
theorem turnedRead_height (x : ℝ × ℝ × ℝ) : (S.turnedRead T x).2.2 = S.level x.2.2 :=
  rfl

end ColumnShape

end DefectTQFT.MoveBall

end
