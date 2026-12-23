/-
The rim of a triangle, run through at constant speed, and the disc over it.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.PrismCone
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The rim of a triangle

The broken line through the corners at `0`, `1/3`, `2/3` of a period runs once round the rim of
the triangle of weights, and the cone over it is a disc.

## Main definitions

* `Canon.ShadowRow.rimWeights`: the broken line.
* `Canon.ShadowRow.triangleRim`: the broken line as weights on three given points.

## Main results

* `Canon.ShadowRow.exists_discWeights`: the disc over the rim.
* `Canon.ShadowRow.triangleRim_rotate`: the turn of a third.
-/

noncomputable section

open Set Metric Topology
open scoped Real

namespace Canon.ShadowRow

/-- The weights of the broken line round the rim of the standard triangle. -/
def rimWeights (s : ℝ) : Fin 3 → ℝ :=
  ![max 0 (max (1 - 3 * Int.fract s) (3 * Int.fract s - 2)), max 0 (1 - |3 * Int.fract s - 1|),
    max 0 (1 - |3 * Int.fract s - 2|)]

theorem rimWeights_add_int (s : ℝ) (m : ℤ) : rimWeights (s + m) = rimWeights s := by
  simp only [rimWeights, Int.fract_add_intCast]

theorem rimWeights_fract (s : ℝ) : rimWeights (Int.fract s) = rimWeights s := by
  simp only [rimWeights, Int.fract_fract]

theorem rimWeights_eq_first {s : ℝ} (h : s ∈ Icc 0 (1 / 3)) :
    rimWeights s = ![1 - 3 * s, 3 * s, 0] := by
  rw [rimWeights, Int.fract_eq_self.2 ⟨h.1, by linarith [h.2]⟩]
  funext i
  fin_cases i <;> simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
    Fin.zero_eta]
  · rw [max_eq_left (by linarith [h.2] : 3 * s - 2 ≤ 1 - 3 * s), max_eq_right (by linarith [h.2])]
  · rw [abs_of_nonpos (by linarith [h.2]), max_eq_right (by linarith [h.1])]
    ring
  · rw [abs_of_nonpos (by linarith [h.2]), max_eq_left (by linarith [h.2])]

theorem rimWeights_eq_second {s : ℝ} (h : s ∈ Icc (1 / 3) (2 / 3)) :
    rimWeights s = ![0, 2 - 3 * s, 3 * s - 1] := by
  rw [rimWeights, Int.fract_eq_self.2 ⟨by linarith [h.1], by linarith [h.2]⟩]
  funext i
  fin_cases i <;> simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
    Fin.zero_eta]
  · rw [max_eq_left (max_le (by linarith [h.1]) (by linarith [h.2]))]
  · rw [abs_of_nonneg (by linarith [h.1]), max_eq_right (by linarith [h.2])]
    ring
  · rw [abs_of_nonpos (by linarith [h.2]), max_eq_right (by linarith [h.1])]
    ring

theorem rimWeights_eq_third {s : ℝ} (h : s ∈ Icc (2 / 3) 1) :
    rimWeights s = ![3 * s - 2, 0, 3 - 3 * s] := by
  rcases h.2.eq_or_lt with rfl | h1
  · have := rimWeights_add_int 0 1
    rw [Int.cast_one, zero_add, rimWeights_eq_first ⟨le_rfl, by norm_num⟩] at this
    rw [this]
    norm_num
  rw [rimWeights, Int.fract_eq_self.2 ⟨by linarith [h.1], h1⟩]
  funext i
  fin_cases i <;> simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
    Fin.zero_eta]
  · rw [max_eq_right (by linarith [h.1] : 1 - 3 * s ≤ 3 * s - 2), max_eq_right (by linarith [h.1])]
  · rw [abs_of_nonneg (by linarith [h.1]), max_eq_left (by linarith [h.1])]
  · rw [abs_of_nonneg (by linarith [h.1]), max_eq_right (by linarith [h.2])]
    ring

/-- A value of the broken line is that at a place of one of the three sides. -/
theorem rimWeights_cases (s : ℝ) : ∃ r ∈ Icc (0 : ℝ) 1, rimWeights s = rimWeights r ∧
    (r ∈ Icc 0 (1 / 3) ∨ r ∈ Icc (1 / 3) (2 / 3) ∨ r ∈ Icc (2 / 3) 1) := by
  have h0 := Int.fract_nonneg s
  have h1 := (Int.fract_lt_one s).le
  refine ⟨Int.fract s, ⟨h0, h1⟩, (rimWeights_fract s).symm, ?_⟩
  rcases le_total (Int.fract s) (1 / 3) with h | h
  · exact .inl ⟨h0, h⟩
  rcases le_total (Int.fract s) (2 / 3) with h' | h'
  exacts [.inr (.inl ⟨h, h'⟩), .inr (.inr ⟨h', h1⟩)]

/-- The broken line stays on the rim. -/
theorem rimWeights_spec (s : ℝ) :
    rimWeights s ∈ stdSimplex ℝ (Fin 3) ∧ ∃ i, rimWeights s i = 0 := by
  obtain ⟨r, hr, e, h | h | h⟩ := rimWeights_cases s <;> rw [e]
  · rw [rimWeights_eq_first h]
    refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]⟩, 2, by simp⟩
    fin_cases i <;> simp <;> linarith [h.1, h.2]
  · rw [rimWeights_eq_second h]
    refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩, 0, by simp⟩
    fin_cases i <;> simp <;> linarith [h.1, h.2]
  · rw [rimWeights_eq_third h]
    refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩, 1, by simp⟩
    fin_cases i <;> simp <;> linarith [h.1, h.2]

theorem continuous_rimWeights : Continuous rimWeights := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [rimWeights, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
    Fin.zero_eta]
  · exact (ContinuousOn.comp_fract'' (f := fun f : ℝ => max 0 (max (1 - 3 * f) (3 * f - 2)))
      (by fun_prop) (by norm_num))
  · exact (ContinuousOn.comp_fract'' (f := fun f : ℝ => max 0 (1 - |3 * f - 1|))
      (by fun_prop) (by norm_num))
  · exact (ContinuousOn.comp_fract'' (f := fun f : ℝ => max 0 (1 - |3 * f - 2|))
      (by fun_prop) (by norm_num))

/-- The broken line runs once round. -/
theorem fract_eq_of_rimWeights_eq {s s' : ℝ} (h : rimWeights s = rimWeights s') :
    Int.fract s = Int.fract s' := by
  rw [← rimWeights_fract s, ← rimWeights_fract s'] at h
  have key : ∀ r ∈ Ico (0 : ℝ) 1, rimWeights r 1 + rimWeights r 2 ≠ 0 → 3 * r =
      if rimWeights r 2 = 0 then rimWeights r 1
      else if rimWeights r 0 = 0 then 1 + rimWeights r 2 else 3 - rimWeights r 2 := by
    intro r hr
    rcases le_or_gt r (1 / 3) with h1 | h1
    · simp [rimWeights_eq_first ⟨hr.1, h1⟩]
    rcases le_or_gt r (2 / 3) with h2 | h2
    · simp [rimWeights_eq_second ⟨h1.le, h2⟩, show 3 * r - 1 ≠ 0 by linarith]
    · simp [rimWeights_eq_third ⟨h2.le, hr.2.le⟩, show 3 - 3 * r ≠ 0 by linarith [hr.2],
        show 3 * r - 2 ≠ 0 by linarith]
  have hmem : ∀ s : ℝ, Int.fract s ∈ Ico (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
  have hzero : ∀ r ∈ Ico (0 : ℝ) 1, rimWeights r 1 + rimWeights r 2 = 0 → r = 0 := by
    intro r hr
    rcases le_or_gt r (1 / 3) with h1 | h1
    · simp [rimWeights_eq_first ⟨hr.1, h1⟩]
    rcases le_or_gt r (2 / 3) with h2 | h2
    · simp [rimWeights_eq_second ⟨h1.le, h2⟩]
      norm_num
    · simp [rimWeights_eq_third ⟨h2.le, hr.2.le⟩]
      intro
      linarith [hr.2]
  by_cases h0 : rimWeights (Int.fract s) 1 + rimWeights (Int.fract s) 2 = 0
  · rw [hzero _ (hmem s) h0, hzero _ (hmem s') (h ▸ h0)]
  · have e := key _ (hmem s) h0
    have e' := key _ (hmem s') (h ▸ h0)
    rw [← h] at e'
    linarith

/-- Every point of the rim is passed. -/
theorem exists_rimWeights_eq {w : Fin 3 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 3)) {i : Fin 3}
    (hi : w i = 0) : ∃ s, rimWeights s = w := by
  obtain ⟨h0, h1⟩ := hw
  rw [Fin.sum_univ_three] at h1
  have := h0 0
  have := h0 1
  have := h0 2
  fin_cases i <;> simp at hi
  · refine ⟨(1 + w 2) / 3, ?_⟩
    rw [rimWeights_eq_second ⟨by linarith, by linarith⟩]
    funext j
    fin_cases j <;> simp <;> linarith
  · refine ⟨(2 + w 0) / 3, ?_⟩
    rw [rimWeights_eq_third ⟨by linarith, by linarith⟩]
    funext j
    fin_cases j <;> simp <;> linarith
  · refine ⟨w 1 / 3, ?_⟩
    rw [rimWeights_eq_first ⟨by linarith, by linarith⟩]
    funext j
    fin_cases j <;> simp <;> linarith

/-- A turn of a third moves each corner to the next. -/
theorem rimWeights_add_third (s : ℝ) :
    rimWeights (s + 1 / 3) = ![rimWeights s 2, rimWeights s 0, rimWeights s 1] := by
  have e0 : rimWeights (s + 1 / 3) = rimWeights (Int.fract s + 1 / 3) := by
    rw [← rimWeights_add_int (Int.fract s + 1 / 3) ⌊s⌋, Int.fract]
    congr 1
    ring
  rw [e0, ← rimWeights_fract s]
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  rcases le_total (Int.fract s) (1 / 3) with h | h
  · rw [rimWeights_eq_first ⟨h0, h⟩, rimWeights_eq_second ⟨by linarith, by linarith⟩]
    funext i
    fin_cases i <;> simp <;> ring
  rcases le_total (Int.fract s) (2 / 3) with h' | h'
  · rw [rimWeights_eq_second ⟨h, h'⟩, rimWeights_eq_third ⟨by linarith, by linarith⟩]
    funext i
    fin_cases i <;> simp <;> ring
  · rw [rimWeights_eq_third ⟨h', h1.le⟩, show Int.fract s + 1 / 3 =
      (Int.fract s + 1 / 3 - 1) + ((1 : ℤ) : ℝ) by simp, rimWeights_add_int,
      rimWeights_eq_first ⟨by linarith, by linarith⟩]
    funext i
    fin_cases i <;> simp <;> ring

/-- The middle weight is the largest on the third round the middle corner. -/
theorem rimWeights_middle {s : ℝ} (hs : s ∈ Ico 0 1) :
    (rimWeights s 0 ≤ rimWeights s 1 ∧ rimWeights s 2 ≤ rimWeights s 1) ↔
      s ∈ Icc (1 / 6) (1 / 2) := by
  rcases le_or_gt s (1 / 3) with h1 | h1
  · rw [rimWeights_eq_first ⟨hs.1, h1⟩]
    constructor
    · rintro ⟨a, -⟩; simp at a; constructor <;> linarith
    · rintro ⟨a, -⟩; simp; constructor <;> linarith
  rcases le_or_gt s (2 / 3) with h2 | h2
  · rw [rimWeights_eq_second ⟨h1.le, h2⟩]
    constructor
    · rintro ⟨-, a⟩; simp at a; constructor <;> linarith
    · rintro ⟨-, a⟩; simp; constructor <;> linarith
  · rw [rimWeights_eq_third ⟨h2.le, hs.2.le⟩]
    constructor
    · rintro ⟨-, a⟩; simp at a; linarith [hs.2]
    · rintro ⟨-, a⟩; linarith

/-- The disc over the rim: the cone from the middle of the triangle. -/
theorem exists_discWeights :
    ∃ W : ℂ → Fin 3 → ℝ, ContinuousOn W (closedBall 0 1) ∧
      BijOn W (closedBall 0 1) (stdSimplex ℝ (Fin 3)) ∧
      (∀ s : ℝ, W (Circle.exp (2 * π * s)) = rimWeights s) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (∃ i, W z i = 0) ↔ ‖z‖ = 1 := by
  let W : ℂ → Fin 3 → ℝ := fun z i =>
    (1 - ‖z‖) / 3 + ‖z‖ * rimWeights (Complex.arg z / (2 * π)) i
  let polar : ℝ × ℝ → ℂ := fun p => p.1 • (Circle.exp (2 * π * p.2) : ℂ)
  have hpolar : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ‖polar p‖ = p.1 ∧
      W (polar p) = fun i => (1 - p.1) / 3 + p.1 * rimWeights p.2 i := by
    rintro ⟨r, s⟩ (hr : 0 ≤ r)
    have hn : ‖polar (r, s)‖ = r := by
      simp only [polar, norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
    refine ⟨hn, funext fun i => ?_⟩
    rcases hr.eq_or_lt with rfl | hr'
    · simp [W, polar]
    have harg : Circle.exp (Complex.arg (polar (r, s))) = Circle.exp (2 * π * s) := by
      have h := Complex.norm_mul_exp_arg_mul_I (polar (r, s))
      rw [hn] at h
      refine Subtype.ext ?_
      rw [Circle.coe_exp]
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr'.ne') (h.trans ?_)
      simp [polar, Complex.real_smul]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 harg
    show (1 - ‖polar (r, s)‖) / 3 + ‖polar (r, s)‖ * rimWeights _ i = _
    rw [hn, hm, show (2 * π * s + m * (2 * π)) / (2 * π) = s + m by
      have := Real.pi_pos.ne'
      field_simp, rimWeights_add_int]
  have hsurj : ∀ z ∈ closedBall (0 : ℂ) 1,
      ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, polar p = z := by
    intro z hz
    refine ⟨(‖z‖, Int.fract (Complex.arg z / (2 * π))),
      ⟨⟨norm_nonneg z, mem_closedBall_zero_iff.1 hz⟩, Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩
    have : Circle.exp (2 * π * Int.fract (Complex.arg z / (2 * π))) =
        Circle.exp (Complex.arg z) := by
      refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg z / (2 * π)⌋, ?_⟩
      rw [Int.fract]
      have := Real.pi_pos.ne'
      push_cast
      field_simp
      ring
    simp only [polar]
    rw [this, Circle.coe_exp, Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hbij : BijOn W (closedBall 0 1) (stdSimplex ℝ (Fin 3)) := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
    · obtain ⟨⟨h0, h1⟩, -⟩ := rimWeights_spec (Complex.arg z / (2 * π))
      have hz1 := mem_closedBall_zero_iff.1 hz
      refine ⟨fun i => add_nonneg (div_nonneg (by linarith) (by norm_num))
        (mul_nonneg (norm_nonneg z) (h0 i)), ?_⟩
      simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
      simp
      ring
    · obtain ⟨⟨r, s⟩, ⟨hr, -⟩, rfl⟩ := hsurj z hz
      obtain ⟨⟨r', s'⟩, ⟨hr', -⟩, rfl⟩ := hsurj z' hz'
      rw [(hpolar _ hr.1).2, (hpolar _ hr'.1).2] at e
      obtain ⟨⟨h0, -⟩, i, hi⟩ := rimWeights_spec s
      obtain ⟨⟨h0', -⟩, i', hi'⟩ := rimWeights_spec s'
      have a := congrFun e i
      have a' := congrFun e i'
      simp only [hi, hi', mul_zero, add_zero] at a a'
      have := mul_nonneg hr'.1 (h0' i)
      have := mul_nonneg hr.1 (h0 i')
      obtain rfl : r = r' := by linarith
      rcases hr.1.eq_or_lt with h | h
      · simp [polar, show r = 0 from h.symm]
      have hs : rimWeights s = rimWeights s' := funext fun j => by
        have := congrFun e j
        exact mul_left_cancel₀ h.ne' (by linarith)
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 (fract_eq_of_rimWeights_eq hs)
      simp only [polar]
      rw [show Circle.exp (2 * π * s) = Circle.exp (2 * π * s') from
        Circle.exp_eq_exp.2 ⟨m, by linear_combination (2 * π) * hm⟩]
    · obtain ⟨j, hj⟩ := Finite.exists_min w
      have h3 : 3 * w j ≤ 1 := by
        have := hw.2
        rw [Fin.sum_univ_three] at this
        linarith [hj 0, hj 1, hj 2]
      rcases h3.eq_or_lt with h | h
      · refine ⟨0, mem_closedBall_self zero_le_one, funext fun i => ?_⟩
        have := hw.2
        rw [Fin.sum_univ_three] at this
        simp only [W, norm_zero, sub_zero, zero_mul, add_zero]
        fin_cases i <;> simp <;> linarith [hj 0, hj 1, hj 2]
      have hr : 0 < 1 - 3 * w j := by linarith
      obtain ⟨s, hs⟩ := exists_rimWeights_eq (w := fun i => (w i - w j) / (1 - 3 * w j))
        ⟨fun i => div_nonneg (sub_nonneg.2 (hj i)) hr.le, by
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, hw.2]
          simp [hr.ne']⟩ (i := j) (by simp)
      refine ⟨polar (1 - 3 * w j, s), mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [(hpolar (1 - 3 * w j, s) hr.le).1]
        linarith [hw.1 j]
      · rw [(hpolar (1 - 3 * w j, s) hr.le).2]
        funext i
        simp only [hs]
        field_simp
        ring
  refine ⟨W, ?_, hbij, fun s => ?_, fun z hz => ?_⟩
  · have hD : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hc : Continuous polar := by fun_prop
    refine (continuousOn_image_of_comp hD hc.continuousOn ?_).mono fun z hz => hsurj z hz
    refine ContinuousOn.congr (f := fun (p : ℝ × ℝ) i => (1 - p.1) / 3 + p.1 * rimWeights p.2 i)
      ?_ fun p hp => (hpolar p hp.1.1).2
    have := continuous_rimWeights
    fun_prop
  · have := (hpolar (1, s) zero_le_one).2
    simpa [polar] using this
  · obtain ⟨⟨h0, -⟩, i, hi⟩ := rimWeights_spec (Complex.arg z / (2 * π))
    constructor
    · rintro ⟨j, hj⟩
      have h1 : (1 - ‖z‖) / 3 + ‖z‖ * rimWeights (Complex.arg z / (2 * π)) j = 0 := hj
      linarith [mul_nonneg (norm_nonneg z) (h0 j), mem_closedBall_zero_iff.1 hz]
    · intro h
      exact ⟨i, by simp [W, h, hi]⟩

variable {E : Type*} [DecidableEq E] {a b c : E}

/-- Three weights on three points. -/
def triangleWeights (a b c : E) (w : Fin 3 → ℝ) (u : E) : ℝ :=
  if u = a then w 0 else if u = b then w 1 else if u = c then w 2 else 0

/-- The broken line as weights on three points. -/
def triangleRim (a b c : E) (s : ℝ) : E → ℝ :=
  triangleWeights a b c (rimWeights s)

theorem triangleWeights_apply (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : Fin 3 → ℝ) :
    triangleWeights a b c w a = w 0 ∧ triangleWeights a b c w b = w 1 ∧
      triangleWeights a b c w c = w 2 := by
  simp [triangleWeights, hab.symm, hac.symm, hbc.symm]

/-- Weights of the standard triangle are weights on the three points. -/
theorem triangleWeights_spec (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {w : Fin 3 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 3)) :
    (∀ u ∈ ({a, b, c} : Finset E), 0 ≤ triangleWeights a b c w u) ∧
      ∑ u ∈ ({a, b, c} : Finset E), triangleWeights a b c w u = 1 := by
  obtain ⟨ha, hb, hc⟩ := triangleWeights_apply hab hac hbc w
  refine ⟨fun u hu => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [ha ▸ hw.1 0, hb ▸ hw.1 1, hc ▸ hw.1 2]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ha, hb, hc, ← hw.2,
      Fin.sum_univ_three, add_assoc]

/-- The turn of a third takes the corners on by one. -/
theorem triangleRim_rotate (hab : a ≠ b) (hac : a ≠ c) (s : ℝ) :
    triangleRim b c a s = triangleRim a b c (s + 1 / 3) := by
  funext u
  simp only [triangleRim, triangleWeights, rimWeights_add_third, Matrix.cons_val]
  by_cases ha : u = a
  · simp [ha, hab, hac]
  by_cases hb : u = b
  · simp [hb, hab.symm]
  simp [ha, hb]

end Canon.ShadowRow

end
