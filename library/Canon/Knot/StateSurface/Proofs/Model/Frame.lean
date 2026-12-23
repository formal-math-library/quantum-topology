/-
A frame along the components of a link in diagram position over boxes.
-/
import Canon.Knot.StateSurface.Proofs.Model.UnderSection
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The frame along the curves

The frames of the undercrossing arcs are put together into two periodic functions `A`, `B` on each
curve: `(A, B) = (-1, 0)` outside the undercrossing arcs, and on such an arc the frame of its box,
with the second function in lateral units, so that `A w₂ + B w₁` is the level of the surface at
the height `w₂` over the curve and the lateral distance `w₁`.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.exists_frame`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n}

namespace BoxSystem

variable (X : BoxSystem D)

/-- The parameters near an undercrossing are four units from every other branch. -/
theorem eq_zero_of_near_branch {i : Fin n} {s : ℝ} {x : D.crossings} {b : ℝ → ℝ}
    (hb : ∀ t, (∀ k : ℤ, 2 * X.unit ≤ |t - X.underParam x - k * (2 * Real.pi)|) → b t = 0)
    (hi : i = X.underComp x) (hs : D i s ∈ D.crossings)
    (hne : ¬ SameParam i i s (X.underParam x)) {ϑ : ℝ} (hϑ : |ϑ| ≤ 2 * X.unit) :
    b (s + ϑ) = 0 := by
  refine hb _ fun k => ?_
  have ht : D i (X.underParam x) ∈ D.crossings := by rw [hi, X.apply_under]; exact x.2
  have h1 := X.separated hs ht hne k
  rw [show s + ϑ - X.underParam x - k * (2 * Real.pi) =
    s - X.underParam x - k * (2 * Real.pi) + ϑ by ring]
  have h2 := abs_sub_abs_le_abs_sub (s - X.underParam x - k * (2 * Real.pi)) (-ϑ)
  rw [abs_neg, sub_neg_eq_add] at h2
  linarith

/-- A function on the axis of a box, vanishing beyond five quarters, as a periodic function of
the parameter of the undercrossing branch. -/
theorem exists_axisBump (x : D.crossings) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hzero : ∀ v, 5 / 4 ≤ |v| → f v = 0) :
    ∃ b : ℝ → ℝ, Continuous b ∧ Function.Periodic b (2 * Real.pi) ∧
      (∀ v, |v| ≤ 2 → b (X.underParam x + X.sgn x * (X.unit * v)) = f v) ∧
      (∀ t, (∀ k : ℤ, 2 * X.unit ≤ |t - X.underParam x - k * (2 * Real.pi)|) → b t = 0) ∧
      ∀ t, t ∉ near (X.underParam x) (5 / 4 * X.unit) → b t = 0 := by
  have he := X.unit_pos
  obtain ⟨b, h1, h2, h3, h4⟩ := PeriodicBump.exists_contDiff_periodic_bump
    (ζ := fun y => f (X.sgn x * (2 * y)))
    (hf.comp (contDiff_const.mul (contDiff_const.mul contDiff_id)))
    (r := 5 / 8) (by norm_num) (fun y hy => hzero _ (by
      rw [abs_mul, abs_mul, show |X.sgn x| = 1 by rcases X.sgn_eq x with e | e <;> rw [e] <;> simp,
        abs_two, one_mul]
      linarith)) (X.underParam x) (show 0 < 2 * X.unit by linarith)
    (by linarith [Real.two_le_pi, X.unit_lt])
  refine ⟨b, h1.continuous, h2, fun v hv => ?_, h4, fun t ht => ?_⟩
  · have habs : |X.sgn x * (X.unit * v)| ≤ 2 * X.unit := by
      rw [abs_mul, abs_mul, show |X.sgn x| = 1 by rcases X.sgn_eq x with e | e <;> rw [e] <;> simp,
        abs_of_pos he, one_mul]
      nlinarith
    rw [h3 _ habs]
    congr 1
    field_simp
    linear_combination v * X.sgn_mul_sgn x
  · by_cases hfar : ∀ k : ℤ, 2 * X.unit ≤ |t - X.underParam x - k * (2 * Real.pi)|
    · exact h4 t hfar
    · push Not at hfar
      obtain ⟨k, hk⟩ := hfar
      set ϑ := t - X.underParam x - k * (2 * Real.pi) with hϑ
      have ht' : b t = b (X.underParam x + ϑ) := by
        rw [← h2.int_mul k (X.underParam x + ϑ), hϑ]
        congr 1
        ring
      rw [ht', h3 ϑ hk.le]
      refine hzero _ ?_
      by_contra hc
      refine ht ⟨k, ?_⟩
      push Not at hc
      rw [abs_mul, show |X.sgn x| = 1 by rcases X.sgn_eq x with e | e <;> rw [e] <;> simp, one_mul,
        show 2 * (ϑ / (2 * X.unit)) = ϑ / X.unit by field_simp, abs_div, abs_of_pos he,
        div_lt_iff₀ he] at hc
      exact hc

namespace StateDiscs

variable {X} (S : X.StateDiscs) {δ : ℝ}

/-- The two functions of a frame of an arc do not vanish together. -/
theorem IsUnderFrame.ne_zero {x : D.crossings} {A B : ℝ → ℝ} (h : S.IsUnderFrame x δ A B) {v : ℝ}
    (hv : |v| < 2) : A v ≠ 0 ∨ B v ≠ 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact Or.inl h.center.1.ne'
  rcases lt_or_ge |v| 1 with hlt | hge
  · by_contra hc
    push Not at hc
    have hpos := abs_pos.2 hv0
    have := h.band v hpos 0 (min |v| (1 - |v|)) le_rfl (lt_min hpos (by linarith))
      (min_le_left _ _) (by linarith [min_le_right |v| (1 - |v|)])
    rw [hc.1, hc.2] at this
    simp at this
  · obtain ⟨-, -, -, -, -, -, -, hA, -⟩ := h.disc v hge hv
    exact Or.inl (by rw [hA]; norm_num)

/-- **The frame along the curves**: periodic, nowhere zero, `(-1, 0)` outside the undercrossing
arcs and along the overcrossing arcs, and the frame of each box on its undercrossing arc. -/
theorem exists_frame (hδ : 0 < δ) :
    ∃ A B : Fin n → ℝ → ℝ, (∀ i, Continuous (A i)) ∧ (∀ i, Continuous (B i)) ∧
      (∀ i, Function.Periodic (A i) (2 * Real.pi)) ∧
      (∀ i, Function.Periodic (B i) (2 * Real.pi)) ∧ (∀ i t, A i t ≠ 0 ∨ B i t ≠ 0) ∧
      (∀ i t, (∀ x : D.crossings,
          i = X.underComp x → t ∉ near (X.underParam x) (5 / 4 * X.unit)) →
        A i t = -1 ∧ B i t = 0) ∧
      (∀ (x : D.crossings) (u : ℝ), |u| ≤ 2 →
        A (X.overComp x) (X.overParam x + X.unit * u) = -1 ∧
        B (X.overComp x) (X.overParam x + X.unit * u) = 0) ∧
      ∀ x : D.crossings, ∃ a b : ℝ → ℝ, S.IsUnderFrame x δ a b ∧ ∀ v : ℝ, |v| ≤ 2 →
        A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) = a v ∧
        B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) =
          X.sgn x * b v / X.unit := by
  classical
  have := Fintype.ofFinite D.crossings
  choose a b ha hb hout hfr using fun x => S.exists_isUnderFrame hδ x
  choose p hpc hpp hp hpfar hpout using fun x => X.exists_axisBump x (f := fun v => a x v + 1)
    ((ha x).add contDiff_const) (fun v hv => by rw [(hout x v hv).1]; norm_num)
  choose q hqc hqp hq hqfar hqout using fun x => X.exists_axisBump x
    (f := fun v => X.sgn x * b x v / X.unit)
    ((contDiff_const.mul (hb x)).div_const _) (fun v hv => by rw [(hout x v hv).2]; simp)
  set A := fun (i : Fin n) (t : ℝ) =>
    -1 + ∑ x : D.crossings, if i = X.underComp x then p x t else 0 with hA
  set B := fun (i : Fin n) (t : ℝ) =>
    ∑ x : D.crossings, if i = X.underComp x then q x t else 0 with hB
  have hunder : ∀ (x : D.crossings) (v : ℝ), |v| ≤ 2 →
      A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) = a x v ∧
      B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v)) = X.sgn x * b x v / X.unit := by
    intro x v hv
    have hϑ : |X.sgn x * (X.unit * v)| ≤ 2 * X.unit := by
      rcases X.sgn_eq x with e | e <;> rw [e] <;>
        simp only [one_mul, neg_one_mul, abs_neg, abs_mul, abs_of_pos X.unit_pos] <;>
        nlinarith [X.unit_pos]
    have hzero : ∀ y : D.crossings, y ≠ x → X.underComp x = X.underComp y →
        ∀ c : ℝ → ℝ, (∀ t, (∀ k : ℤ, 2 * X.unit ≤ |t - X.underParam y - k * (2 * Real.pi)|) →
          c t = 0) → c (X.underParam x + X.sgn x * (X.unit * v)) = 0 := by
      intro y hy he c hc
      refine X.eq_zero_of_near_branch hc he (by rw [X.apply_under]; exact x.2) (fun hs => hy ?_) hϑ
      have := D.apply_eq_of_sameParam hs
      rw [X.apply_under, he, X.apply_under] at this
      exact Subtype.ext this.symm
    constructor
    · simp only [hA]
      rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl, hp x v hv]
      · ring
      · split_ifs with he
        exacts [hzero y hy he _ (hpfar y), rfl]
    · simp only [hB]
      rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl, hq x v hv]
      split_ifs with he
      exacts [hzero y hy he _ (hqfar y), rfl]
  have hfree : ∀ i t, (∀ x : D.crossings,
      i = X.underComp x → t ∉ near (X.underParam x) (5 / 4 * X.unit)) → A i t = -1 ∧ B i t = 0 := by
    intro i t ht
    constructor
    · simp only [hA]
      rw [Finset.sum_eq_zero fun x _ => ?_, add_zero]
      split_ifs with he
      exacts [hpout x t (ht x he), rfl]
    · simp only [hB]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with he
      exacts [hqout x t (ht x he), rfl]
  refine ⟨A, B, fun i => continuous_const.add (continuous_finsetSum _ fun x _ => ?_),
    fun i => continuous_finsetSum _ fun x _ => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_,
    hfree, fun x u hu => ?_, fun x => ⟨a x, b x, hfr x, hunder x⟩⟩
  · split_ifs
    exacts [hpc x, continuous_const]
  · split_ifs
    exacts [hqc x, continuous_const]
  · simp only [hA, (hpp _) t]
  · simp only [hB, (hqp _) t]
  · by_cases h : ∀ x : D.crossings,
        i = X.underComp x → t ∉ near (X.underParam x) (5 / 4 * X.unit)
    · exact Or.inl (by rw [(hfree i t h).1]; norm_num)
    · push Not at h
      obtain ⟨x, rfl, k, hk⟩ := h
      set v := X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit with hv
      have hv5 : |v| < 5 / 4 := by
        rw [hv, abs_div, abs_mul, abs_of_pos X.unit_pos, div_lt_iff₀ X.unit_pos,
          show |X.sgn x| = 1 by rcases X.sgn_eq x with e | e <;> rw [e] <;> simp, one_mul]
        exact hk
      obtain ⟨e1, e2⟩ := hunder x v (by linarith)
      have ht' : X.underParam x + X.sgn x * (X.unit * v) = t - k * (2 * Real.pi) := by
        have := X.unit_pos.ne'
        rw [hv]
        field_simp
        linear_combination (t - X.underParam x - k * (2 * Real.pi)) * X.sgn_mul_sgn x
      have hAp : Function.Periodic (A (X.underComp x)) (2 * Real.pi) := fun t => by
        simp only [hA, (hpp _) t]
      have hBp : Function.Periodic (B (X.underComp x)) (2 * Real.pi) := fun t => by
        simp only [hB, (hqp _) t]
      rw [ht', hAp.sub_int_mul_eq] at e1
      rw [ht', hBp.sub_int_mul_eq] at e2
      rw [e1, e2]
      rcases (hfr x).ne_zero S (show |v| < 2 by linarith) with h | h
      · exact Or.inl h
      · refine Or.inr (div_ne_zero (mul_ne_zero ?_ h) X.unit_pos.ne')
        rcases X.sgn_eq x with e | e <;> rw [e] <;> norm_num
  · have hϑ : |X.unit * u| ≤ 2 * X.unit := by
      rw [abs_mul, abs_of_pos X.unit_pos]
      nlinarith [X.unit_pos]
    have hzero : ∀ y : D.crossings, X.overComp x = X.underComp y → ∀ c : ℝ → ℝ,
        (∀ t, (∀ k : ℤ, 2 * X.unit ≤ |t - X.underParam y - k * (2 * Real.pi)|) → c t = 0) →
        c (X.overParam x + X.unit * u) = 0 := by
      intro y he c hc
      refine X.eq_zero_of_near_branch hc he (by rw [X.apply_over]; exact x.2)
        (fun hs => X.not_isOver y ?_) hϑ
      exact he ▸ (D.over_iff_of_sameParam hs).1 (X.isOver x)
    constructor
    · simp only [hA]
      rw [Finset.sum_eq_zero fun y _ => ?_, add_zero]
      split_ifs with he
      exacts [hzero y he _ (hpfar y), rfl]
    · simp only [hB]
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with he
      exacts [hzero y he _ (hqfar y), rfl]

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
