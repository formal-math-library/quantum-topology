/-
Lateral coordinates along a link in diagram position.
-/
import Canon.Knot.StateSurface.Proofs.Model.Discs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Lateral coordinates along the curves of a diagram

Along each curve of a diagram with boxes the lateral map `(i, t, w)` leaves the curve to the left
and is, over the axes of the boxes, the chart of the box. With the height it gives coordinates
near a link in diagram position.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.lateral`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.lateral_over`, `…lateral_under`
* `SkeinStructure.StateSurface.BoxSystem.planeDet_lateral_pos`
* `SkeinStructure.StateSurface.BoxSystem.exists_hasStrictFDerivAt_lateral`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The quarter turn of the plane, anticlockwise. -/
def quarterTurn (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0]

/-- A periodic window: one at the parameters within `a` of a multiple of the period, zero at those
further than `b` from all of them. -/
def window (a b r : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos r - Real.cos b) / (Real.cos a - Real.cos b))

/-- The window is smooth. -/
theorem contDiff_window (a b : ℝ) : ContDiff ℝ ∞ (window a b) :=
  Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)

/-- The window is periodic. -/
theorem window_periodic (a b : ℝ) : Function.Periodic (window a b) (2 * Real.pi) := fun r => by
  simp only [window, Real.cos_add_two_pi]

/-- The window is one at the parameters within `a` of zero. -/
theorem window_eq_one {a b r : ℝ} (hab : a < b) (hb : b < Real.pi) (hr : |r| ≤ a) :
    window a b r = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : Real.cos b < Real.cos a :=
    Real.cos_lt_cos_of_nonneg_of_le_pi ((abs_nonneg r).trans hr) hb.le hab
  rw [le_div_iff₀ (sub_pos.2 h1), one_mul, sub_le_sub_iff_right, ← Real.cos_abs r]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg r) (hab.le.trans hb.le) hr

/-- The window is supported within `b` of the multiples of the period. -/
theorem mem_near_of_window_ne_zero {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < Real.pi)
    (h : window a b r ≠ 0) : r ∈ near 0 b := by
  have h1 : Real.cos b < Real.cos a := Real.cos_lt_cos_of_nonneg_of_le_pi ha hb.le hab
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : Real.cos b < Real.cos r := by
    by_contra hc
    exact h (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  set k := toIcoDiv hp (-Real.pi) r
  have hmem := sub_toIcoDiv_zsmul_mem_Ico hp (-Real.pi) r
  rw [zsmul_eq_mul] at hmem
  refine ⟨k, ?_⟩
  rw [sub_zero]
  by_contra hle
  push Not at hle
  refine hc.not_ge ?_
  rw [← Real.cos_sub_int_mul_two_pi r k, ← Real.cos_abs (r - k * (2 * Real.pi))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans hab.le)
    (abs_le.2 ⟨hmem.1, by linarith [hmem.2]⟩) hle

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The component of the upper (`true`) or lower branch at a crossing. -/
def branchComp (c : D.crossings × Bool) : Fin n :=
  if c.2 then X.overComp c.1 else X.underComp c.1

/-- The parameter of the upper (`true`) or lower branch at a crossing. -/
def branchParam (c : D.crossings × Bool) : ℝ :=
  if c.2 then X.overParam c.1 else X.underParam c.1

/-- The move of a point off a branch along the other one, in the box, to the left of the branch. -/
def branchShift (c : D.crossings × Bool) (w : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  D (X.branchComp (c.1, !c.2)) (X.branchParam (c.1, !c.2) +
    (if c.2 then 1 else -1) * (X.sgn c.1 * w)) - c.1

open Classical in
/-- The weight of a branch at a parameter: one near the box, supported in the wide box. -/
def weight (c : D.crossings × Bool) (i : Fin n) (t : ℝ) : ℝ :=
  if i = X.branchComp c then window (3 / 2 * X.unit) (2 * X.unit) (t - X.branchParam c) else 0

/-- The lateral map: to the left of the curve `i` at `t`, by `w`, and the chart of the box over
the axes of the boxes. -/
def lateral (i : Fin n) (t w : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  D i t + (1 - ∑ᶠ c, X.weight c i t) • (w • quarterTurn (deriv (D i) t)) +
    ∑ᶠ c, X.weight c i t • X.branchShift c w

/-- Twice the unit of the boxes is less than half the period. -/
theorem two_mul_unit_lt : 2 * X.unit < Real.pi := by linarith [Real.two_le_pi, X.unit_lt]

/-- A branch passes through its crossing. -/
theorem apply_branch (c : D.crossings × Bool) :
    D (X.branchComp c) (X.branchParam c) = c.1 := by
  obtain ⟨x, b⟩ := c
  cases b <;> simp [branchComp, branchParam, X.apply_over, X.apply_under]

/-- Branches at one parameter of one circle are equal. -/
theorem branch_injective {c c' : D.crossings × Bool}
    (h : SameParam (X.branchComp c) (X.branchComp c') (X.branchParam c) (X.branchParam c')) :
    c = c' := by
  have hx : c.1 = c'.1 := Subtype.ext (by
    rw [← X.apply_branch c, ← X.apply_branch c', D.apply_eq_of_sameParam h])
  obtain ⟨x, b⟩ := c
  obtain ⟨y, b'⟩ := c'
  obtain rfl : x = y := hx
  obtain ⟨hc, k, hk⟩ := h
  have hiff : D.IsOver (X.branchComp (x, b)) (X.branchParam (x, b)) ↔
      D.IsOver (X.branchComp (x, b')) (X.branchParam (x, b')) := by
    rw [show X.branchParam (x, b') = X.branchParam (x, b) - k • (2 * Real.pi) by
      rw [zsmul_eq_mul]; linarith, D.isOver_sub_zsmul, ← hc]
  cases b <;> cases b' <;>
    simp [branchComp, branchParam, X.isOver, X.not_isOver] at hiff ⊢

/-- At most one weight is not zero at a parameter. -/
theorem eq_of_weight_ne_zero {c c' : D.crossings × Bool} {i : Fin n} {t : ℝ}
    (h : X.weight c i t ≠ 0) (h' : X.weight c' i t ≠ 0) : c = c' := by
  rw [weight, ne_eq, ite_eq_right_iff, Classical.not_imp] at h h'
  obtain ⟨hi, hw⟩ := h
  obtain ⟨hi', hw'⟩ := h'
  refine X.branch_injective ?_
  rw [← hi, ← hi']
  by_contra hne
  obtain ⟨k, hk⟩ := mem_near_of_window_ne_zero (by linarith [X.unit_pos])
    (by linarith [X.unit_pos]) X.two_mul_unit_lt hw
  obtain ⟨k', hk'⟩ := mem_near_of_window_ne_zero (by linarith [X.unit_pos])
    (by linarith [X.unit_pos]) X.two_mul_unit_lt hw'
  rw [sub_zero] at hk hk'
  have hsep := X.separated (i := i) (by rw [hi, X.apply_branch]; exact c.1.2)
    (by rw [hi', X.apply_branch]; exact c'.1.2) hne (k' - k)
  rw [abs_lt] at hk hk'
  push_cast at hsep
  rcases le_abs.1 hsep with h1 | h1 <;> linarith

/-- The sum over the branches at a parameter is a single term or empty. -/
theorem finsum_weight_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (i : Fin n) (t : ℝ)
    (f : D.crossings × Bool → M) :
    (∀ c, X.weight c i t ≠ 0 → ∑ᶠ c, X.weight c i t • f c = X.weight c i t • f c) ∧
      ((∀ c, X.weight c i t = 0) → ∑ᶠ c, X.weight c i t • f c = 0) := by
  refine ⟨fun c hc => finsum_eq_single _ c fun c' hne => ?_, fun h => by simp [h]⟩
  rw [not_ne_iff.1 fun h' => hne (X.eq_of_weight_ne_zero h' hc), zero_smul]

/-- Within three halves of a unit of a branch its weight is one. -/
theorem weight_eq_one (c : D.crossings × Bool) {θ : ℝ} (hθ : |θ| ≤ 3 / 2 * X.unit) :
    X.weight c (X.branchComp c) (X.branchParam c + θ) = 1 := by
  rw [weight, if_pos rfl, add_sub_cancel_left]
  exact window_eq_one (by linarith [X.unit_pos]) X.two_mul_unit_lt hθ

/-- Near a branch the lateral map moves along the other branch of the crossing. -/
theorem lateral_branch (c : D.crossings × Bool) {θ : ℝ} (hθ : |θ| ≤ 3 / 2 * X.unit) (w : ℝ) :
    X.lateral (X.branchComp c) (X.branchParam c + θ) w =
      D (X.branchComp c) (X.branchParam c + θ) + X.branchShift c w := by
  have h1 := X.weight_eq_one c hθ
  have hne : X.weight c (X.branchComp c) (X.branchParam c + θ) ≠ 0 := by
    rw [h1]; exact one_ne_zero
  have hs := (X.finsum_weight_smul _ _ fun _ => (1 : ℝ)).1 c hne
  simp only [smul_eq_mul, mul_one] at hs
  rw [lateral, hs, (X.finsum_weight_smul _ _ fun c => X.branchShift c w).1 c hne, h1]
  simp

/-- Near an overcrossing the lateral map is the chart of the box. -/
theorem lateral_over (x : D.crossings) {u : ℝ} (hu : |u| ≤ 3 / 2) (w : ℝ) :
    X.lateral (X.overComp x) (X.overParam x + X.unit * u) w = X.box x (u, w / X.unit) := by
  have h := X.lateral_branch (x, true) (θ := X.unit * u)
    (by rw [abs_mul, abs_of_pos X.unit_pos]; nlinarith [X.unit_pos]) w
  simp only [branchComp, branchParam, branchShift, Bool.not_true, if_pos, if_neg,
    Bool.false_eq_true, not_false_eq_true, one_mul] at h
  rw [h]
  simp only [box, crossChart, Prod.smul_mk, smul_eq_mul]
  rw [mul_div_cancel₀ _ X.unit_pos.ne', add_sub_assoc]

/-- Near an undercrossing the lateral map is the chart of the box. -/
theorem lateral_under (x : D.crossings) {v : ℝ} (hv : |v| ≤ 3 / 2) (w : ℝ) :
    X.lateral (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) w =
      X.box x (-X.sgn x * w / X.unit, v) := by
  have h := X.lateral_branch (x, false) (θ := X.sgn x * (X.unit * v)) (by
    rcases X.sgn_eq x with e | e <;>
      rw [e] <;> simp [abs_mul, abs_of_pos X.unit_pos] <;> nlinarith [X.unit_pos]) w
  simp only [branchComp, branchParam, branchShift, Bool.not_false, if_pos, if_neg,
    Bool.false_eq_true, not_false_eq_true] at h
  rw [h]
  simp only [box, crossChart, Prod.smul_mk, smul_eq_mul]
  rw [mul_div_cancel₀ _ X.unit_pos.ne', neg_mul, one_mul, ← neg_mul]
  abel

/-- A branch shift starts at the branch. -/
theorem branchShift_zero (c : D.crossings × Bool) : X.branchShift c 0 = 0 := by
  rw [branchShift, mul_zero, mul_zero, add_zero, X.apply_branch, sub_self]

/-- The lateral map starts on the curve. -/
theorem lateral_zero (i : Fin n) (t : ℝ) : X.lateral i t 0 = D i t := by
  simp [lateral, X.branchShift_zero]

/-- The weights are periodic. -/
theorem weight_periodic (c : D.crossings × Bool) (i : Fin n) :
    Function.Periodic (X.weight c i) (2 * Real.pi) := fun t => by
  rw [weight, weight, show t + 2 * Real.pi - X.branchParam c =
    t - X.branchParam c + 2 * Real.pi by ring, window_periodic]

/-- The lateral map is periodic along the curves. -/
theorem lateral_periodic (i : Fin n) (w : ℝ) :
    Function.Periodic (fun t => X.lateral i t w) (2 * Real.pi) := fun t => by
  simp only [lateral, X.weight_periodic _ i t, (D.periodic i) t]
  rw [show deriv (D i) (t + 2 * Real.pi) = deriv (D i) t by
    rw [← deriv_comp_add_const, funext (D.periodic i)]]

/-- The lateral map is smooth. -/
theorem contDiff_lateral (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => X.lateral i p.1 p.2 := by
  classical
  have := Fintype.ofFinite D.crossings
  simp only [lateral, finsum_eq_sum_of_fintype]
  have hd : ContDiff ℝ ∞ (deriv (D i)) := (contDiff_infty_iff_deriv.1 (D.contDiff i)).2
  have hJ : ContDiff ℝ ∞ fun p : ℝ × ℝ => quarterTurn (deriv (D i) p.1) := by
    rw [contDiff_piLp]
    intro l
    fin_cases l
    · simpa [quarterTurn] using ((contDiff_piLp _).1 (hd.comp contDiff_fst) 1).neg
    · simpa [quarterTurn] using (contDiff_piLp _).1 (hd.comp contDiff_fst) 0
  have hw : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => X.weight c i p.1 := fun c => by
    unfold weight
    split_ifs
    exacts [(contDiff_window _ _).comp (contDiff_fst.sub contDiff_const), contDiff_const]
  refine (((D.contDiff i).comp contDiff_fst).add
    ((contDiff_const.sub (ContDiff.sum fun c _ => hw c)).smul (contDiff_snd.smul hJ))).add
      (ContDiff.sum fun c _ => (hw c).smul ?_)
  unfold branchShift
  exact ((D.contDiff _).comp (contDiff_const.add
    (contDiff_const.mul (contDiff_const.mul contDiff_snd)))).sub contDiff_const

/-- The derivative of a branch shift at the branch. -/
theorem hasDerivAt_branchShift (c : D.crossings × Bool) :
    HasDerivAt (X.branchShift c) (((if c.2 then 1 else -1) * X.sgn c.1) •
      deriv (D (X.branchComp (c.1, !c.2))) (X.branchParam (c.1, !c.2))) 0 := by
  set k : ℝ := (if c.2 then 1 else -1) * X.sgn c.1
  have h1 : HasDerivAt (fun w : ℝ => X.branchParam (c.1, !c.2) +
      (if c.2 then 1 else -1) * (X.sgn c.1 * w)) k 0 := by
    simpa [k, mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul k).const_add
      (X.branchParam (c.1, !c.2))
  have h2 := ((D.contDiff (X.branchComp (c.1, !c.2))).differentiable (by simp)
    (X.branchParam (c.1, !c.2) + (if c.2 then 1 else -1) * (X.sgn c.1 * 0))).hasDerivAt.scomp 0 h1
  simp only [mul_zero, add_zero] at h2
  exact h2.sub_const _

/-- The derivative of the lateral map across the curve. -/
theorem hasDerivAt_lateral_zero (i : Fin n) (t : ℝ) :
    HasDerivAt (X.lateral i t) ((1 - ∑ᶠ c, X.weight c i t) • quarterTurn (deriv (D i) t) +
      ∑ᶠ c, X.weight c i t • (((if c.2 then 1 else -1) * X.sgn c.1) •
        deriv (D (X.branchComp (c.1, !c.2))) (X.branchParam (c.1, !c.2)))) 0 := by
  classical
  have := Fintype.ofFinite D.crossings
  unfold lateral
  simp only [finsum_eq_sum_of_fintype]
  refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun c _ =>
    (X.hasDerivAt_branchShift c).const_smul (X.weight c i t))
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (quarterTurn (deriv (D i) t))).const_smul
    (1 - ∑ c, X.weight c i t)).const_add (D i t)

/-- The lateral map leaves each curve to the left. -/
theorem planeDet_lateral_pos (i : Fin n) (t : ℝ) :
    0 < planeDet (deriv (D i) t) (deriv (X.lateral i t) 0) := by
  rw [(X.hasDerivAt_lateral_zero i t).deriv]
  set v := deriv (D i) t
  have hJ : 0 < planeDet v (quarterTurn v) := by
    have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      refine D.deriv_ne_zero' i t ?_
      ext l
      fin_cases l
      exacts [hc.1, hc.2]
    simp only [planeDet, quarterTurn, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rcases hv with h | h <;>
      nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  set f : D.crossings × Bool → EuclideanSpace ℝ (Fin 2) := fun c =>
    ((if c.2 then 1 else -1) * X.sgn c.1) •
      deriv (D (X.branchComp (c.1, !c.2))) (X.branchParam (c.1, !c.2))
  by_cases h : ∀ c, X.weight c i t = 0
  · rw [(X.finsum_weight_smul i t f).2 h]
    simpa [h] using hJ
  push Not at h
  obtain ⟨c, hc⟩ := h
  have hs := (X.finsum_weight_smul i t fun _ => (1 : ℝ)).1 c hc
  simp only [smul_eq_mul, mul_one] at hs
  rw [(X.finsum_weight_smul i t f).1 c hc, hs]
  have hw0 : 0 ≤ X.weight c i t ∧ X.weight c i t ≤ 1 := by
    rw [weight]
    split_ifs
    exacts [⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      ⟨le_rfl, zero_le_one⟩]
  have hb : 0 < planeDet v (f c) := by
    rw [weight, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc
    obtain ⟨rfl, hwin⟩ := hc
    obtain ⟨k, hk⟩ := mem_near_of_window_ne_zero (by linarith [X.unit_pos])
      (by linarith [X.unit_pos]) X.two_mul_unit_lt hwin
    rw [sub_zero] at hk
    set θ := t - X.branchParam c - k * (2 * Real.pi) with hθ
    have hv : v = deriv (D (X.branchComp c)) (X.branchParam c + θ) := by
      simp only [v, hθ]
      rw [show X.branchParam c + (t - X.branchParam c - k * (2 * Real.pi)) =
        t - k * (2 * Real.pi) by ring]
      have hper : Function.Periodic (deriv (D (X.branchComp c))) (2 * Real.pi) := fun r => by
        rw [← deriv_comp_add_const, funext (D.periodic _)]
      exact (hper.sub_int_mul_eq k).symm
    obtain ⟨x, b⟩ := c
    have he := X.unit_pos
    have hu : |θ / X.unit| ≤ 2 := by
      rw [abs_div, abs_of_pos he, div_le_iff₀ he]
      exact hk.le
    rw [hv]
    cases b
    · have hp : ((0 : ℝ), X.sgn x * θ / X.unit) ∈ wide :=
        (X.mem_wide_of_abs_le (by rwa [abs_div, abs_of_pos he, div_le_iff₀ he] at hu) x).2
      have := X.det_pos x _ hp
      rw [mul_zero, add_zero, show X.sgn x * (X.unit * (X.sgn x * θ / X.unit)) =
        X.sgn x * X.sgn x * θ by field_simp, X.sgn_mul_sgn, one_mul] at this
      simp only [f, branchComp, branchParam, Bool.not_false, if_pos, Bool.false_eq_true,
        if_false, neg_mul, one_mul]
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at this ⊢
      linarith
    · have hp : (θ / X.unit, (0 : ℝ)) ∈ wide :=
        (X.mem_wide_of_abs_le (by rwa [abs_div, abs_of_pos he, div_le_iff₀ he] at hu) x).1
      have := X.det_pos x _ hp
      rw [mul_zero, mul_zero, add_zero, show X.unit * (θ / X.unit) = θ by field_simp] at this
      simp only [f, branchComp, branchParam, Bool.not_true, if_pos, Bool.false_eq_true, if_false,
        one_mul]
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at this ⊢
      linarith
  simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hJ hb ⊢
  rcases eq_or_lt_of_le hw0.2 with h1 | h1
  · rw [h1]; linarith
  · nlinarith [mul_pos (sub_pos.2 h1) hJ, mul_nonneg hw0.1 hb.le]

/-- At each point of a curve the derivative of the lateral map is bijective. -/
theorem exists_hasStrictFDerivAt_lateral (i : Fin n) (t : ℝ) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2), HasStrictFDerivAt
      (fun p : ℝ × ℝ => X.lateral i p.1 p.2)
      (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (t, 0) := by
  set f := fun p : ℝ × ℝ => X.lateral i p.1 p.2
  have hf := X.contDiff_lateral i
  set A := fderiv ℝ f (t, 0)
  have h1 : A (1, 0) = deriv (D i) t := by
    have h := ((hf.differentiable (by simp) (t, 0)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
    have e : f ∘ (fun r => (id r, (0 : ℝ))) = D i := funext fun r => X.lateral_zero i r
    rw [e] at h
    exact h.deriv.symm
  have h2 : A (0, 1) = deriv (X.lateral i t) 0 :=
    (((hf.differentiable (by simp) (t, 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))).deriv.symm
  have hpos := X.planeDet_lateral_pos i t
  rw [← h1, ← h2] at hpos
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun p hp => ?_
    have hdec : A p = p.1 • A (1, 0) + p.2 • A (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hp] at hdec
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hdec
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hdec
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
    unfold planeDet at hpos
    have a1 : p.1 * (A (1, 0) 0 * A (0, 1) 1 - A (1, 0) 1 * A (0, 1) 0) = 0 := by
      linear_combination A (0, 1) 0 * e1 - A (0, 1) 1 * e0
    have a2 : p.2 * (A (1, 0) 0 * A (0, 1) 1 - A (1, 0) 1 * A (0, 1) 0) = 0 := by
      linear_combination A (1, 0) 1 * e0 - A (1, 0) 0 * e1
    exact Prod.ext ((mul_eq_zero.1 a1).resolve_right hpos.ne')
      ((mul_eq_zero.1 a2).resolve_right hpos.ne')
  set L := (A.toLinearMap.linearEquivOfInjective hinj (by simp)).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (t, 0) := by
    rw [show (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = A from
      ContinuousLinearMap.ext fun _ => rfl]
    exact (hf.differentiable (by simp) (t, 0)).hasFDerivAt
  exact ⟨L, hf.contDiffAt.hasStrictFDerivAt' hL (by simp)⟩

/-- Near each point of a curve the lateral map is a homeomorphism onto an open set. -/
theorem exists_lateral_chart (i : Fin n) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)),
      (t, 0) ∈ e.source ∧ ∀ p, e p = X.lateral i p.1 p.2 := by
  obtain ⟨A, hA⟩ := X.exists_hasStrictFDerivAt_lateral i t
  exact ⟨hA.toOpenPartialHomeomorph _, hA.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

end BoxSystem

end SkeinStructure.StateSurface
