/-
The most general lift of the five-term relation.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Diagram
import Canon.Lemmas.FurtherTheory.FlattenedBloch.FiveTermComponent

/-!
# The most general lift of the five-term relation

Take the five shapes `x`, `y`, `y / x`, ... of a five-term relation, all in the upper half-plane,
and five pairs of integers `(pᵢ, qᵢ)`. The alternating sum of the flattenings `(xᵢ; pᵢ, qᵢ)` is a
lifted five-term relation exactly when the integers satisfy five linear equations. These are also
the only integers for which `ν` kills the sum whatever the shapes are.

For the second statement, `ν` of the sum is `A ∧ πi`, where the real part of `A` is a combination
of the logarithms of `|x|`, `|1 - x|`, `|y|`, `|1 - y|`, `|x - y|`; if it vanishes identically, then
so do the coefficients.

## Main results

* `Checks.GeneralLift.isLiftedFiveTerm_iff`: the lifted relations with positive shapes.
* `Checks.GeneralLift.forall_nu_eq_zero_iff`: `ν` vanishes on no other lifts.
-/

noncomputable section

open Complex FlattenedBloch FurtherTheory.FlattenedBlochGroup

open scoped Real Topology

namespace Checks.GeneralLift

/-- The five shapes of a five-term relation, all in the upper half-plane. -/
def IsPositive (s : Fin 5 → PreBloch.Shape) : Prop :=
  (∃ u ∈ fivePairs, ∀ i, (s i).1 = fiveShapes u.1 u.2 i) ∧ ∀ i, 0 < (s i).1.im

/-- The five linear equations in the integers of five flattenings. -/
def Equations (p q : Fin 5 → ℤ) : Prop :=
  p 2 = p 1 - p 0 ∧ p 3 = p 1 - p 0 + q 1 - q 0 ∧ q 3 = q 2 - q 1 ∧ p 4 = q 1 - q 0 ∧
    q 4 = q 2 - q 1 - p 0

/-- Over positive shapes the lifted relations are given by the five equations. -/
theorem isLiftedFiveTerm_iff {s : Fin 5 → PreBloch.Shape} (hs : IsPositive s) (p q : Fin 5 → ℤ) :
    IsLiftedFiveTerm (fun i => ⟨s i, p i, q i⟩) ↔ Equations p q := by
  obtain ⟨⟨u, hu, h⟩, hpos⟩ := hs
  have h₀ : IsLiftedFiveTerm fun i => ⟨s i, 0, 0⟩ :=
    isLiftedFiveTerm_of_im_pos hu h hpos (fun _ => rfl) fun _ => rfl
  constructor
  · intro hF
    obtain ⟨k₂, k₃, l₃, k₄, l₄⟩ := sub_eq_of_isLiftedFiveTerm hF h₀ fun _ => rfl
    simp only [sub_zero] at k₂ k₃ l₃ k₄ l₄
    exact ⟨k₂, by omega, l₃, k₄, l₄⟩
  · rintro ⟨k₂, k₃, l₃, k₄, l₄⟩
    obtain ⟨hs, m₂, m₃, n₃, m₄, n₄⟩ := h₀
    simp only [Flattening.logParam, Matrix.cons_val, Int.cast_zero, zero_mul, add_zero]
      at m₂ m₃ n₃ m₄ n₄
    refine ⟨hs, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Flattening.logParam, Matrix.cons_val, k₂, k₃, l₃, k₄, l₄] <;> push_cast
    · linear_combination m₂
    · linear_combination m₃
    · linear_combination n₃
    · linear_combination m₄
    · linear_combination n₄

/-- The dependence of `ν` on the integers of a flattening. -/
theorem nu_symbol_eq (z : PreBloch.Shape) (p q : ℤ) : nu (PreBlochGroup.symbol ⟨z, p, q⟩) =
    nu (PreBlochGroup.symbol ⟨z, 0, 0⟩) +
      wedge (q • log z.1 + p • log (1 - z.1)) (π * I) := by
  have e : ∀ n : ℤ, (n : ℂ) * π * I = n • (π * I : ℂ) := fun n => by rw [zsmul_eq_mul]; ring
  rw [nu_symbol, nu_symbol]
  simp only [Flattening.logParam, Matrix.cons_val, e, zero_smul, add_zero, map_add, map_neg,
    map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply, wedge_self, smul_zero]
  rw [wedge_swap (π * I) (log (1 - z.1)), smul_neg]
  abel

/-- The alternating sum of `ν` at five flattenings of positive shapes. -/
theorem sum_nu_eq {s : Fin 5 → PreBloch.Shape} (hs : IsPositive s) (p q : Fin 5 → ℤ) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • nu (PreBlochGroup.symbol ⟨s i, p i, q i⟩) =
      wedge (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • (q i • log (s i).1 + p i • log (1 - (s i).1)))
        (π * I) := by
  have h := congrArg nu (fiveTerm_eq_zero ((isLiftedFiveTerm_iff hs 0 0).2 (by simp [Equations])))
  have h' : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • nu (PreBlochGroup.symbol ⟨s i, 0, 0⟩) = 0 := by
    rw [← map_zero nu, ← h]
    simp [Fin.sum_univ_five]
    abel
  have e : ∀ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • nu (PreBlochGroup.symbol ⟨s i, p i, q i⟩) =
      (-1 : ℤ) ^ (i : ℕ) • nu (PreBlochGroup.symbol ⟨s i, 0, 0⟩) +
        wedge ((-1 : ℤ) ^ (i : ℕ) • (q i • log (s i).1 + p i • log (1 - (s i).1))) (π * I) :=
    fun i => by rw [nu_symbol_eq _ (p i), smul_add, map_zsmul, AddMonoidHom.zsmul_apply]
  rw [map_sum, AddMonoidHom.finsetSum_apply, Finset.sum_congr rfl fun i _ => e i,
    Finset.sum_add_distrib, h', zero_add]

/-- If `ν` vanishes at the alternating sum over `x`, `y`, then a combination of five real logarithms
does. -/
theorem log_relation {s : Fin 5 → PreBloch.Shape} (hs : IsPositive s) {x y : ℂ}
    (hu : (x, y) ∈ fivePairs) (hx : ∀ i, (s i).1 = fiveShapes x y i) {p q : Fin 5 → ℤ}
    (h : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • nu (PreBlochGroup.symbol ⟨s i, p i, q i⟩) = 0) :
    ((q 0 - p 2 - q 2 + p 3 + q 3 : ℤ) : ℝ) * Real.log ‖x‖ +
      ((p 0 - q 3 + q 4 : ℤ) : ℝ) * Real.log ‖1 - x‖ +
      ((-q 1 + q 2 - q 3 : ℤ) : ℝ) * Real.log ‖y‖ +
      ((-p 1 + p 3 + q 3 - p 4 - q 4 : ℤ) : ℝ) * Real.log ‖1 - y‖ +
      ((p 2 - p 3 + p 4 : ℤ) : ℝ) * Real.log ‖x - y‖ = 0 := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  obtain ⟨r, hr⟩ := (wedge_eq_zero_iff hπ).1 ((sum_nu_eq hs p q).symm.trans h)
  have k := congrArg re hr
  rw [Fin.sum_univ_five] at k
  have k₁ : ∀ i, (log (s i).1).re = Real.log ‖fiveShapes x y i‖ := fun i => by rw [log_re, hx]
  have k₂ : ∀ i, (log (1 - (s i).1)).re = Real.log ‖1 - fiveShapes x y i‖ := fun i => by
    rw [log_re, hx]
  have x0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hu.1
  have x1 : ‖1 - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hu.2.1.symm)
  have y0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hu.2.2.1
  have y1 : ‖1 - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hu.2.2.2.1.symm)
  have xy : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hu.2.2.2.2)
  simp only [(fiveShapes_eq hu).2] at k₂
  simp only [(fiveShapes_eq hu).1] at k₁
  have a₀ := k₁ 0
  have a₁ := k₁ 1
  have a₂ := k₁ 2
  have a₃ := k₁ 3
  have a₄ := k₁ 4
  have b₀ := k₂ 0
  have b₁ := k₂ 1
  have b₂ := k₂ 2
  have b₃ := k₂ 3
  have b₄ := k₂ 4
  simp only [Matrix.cons_val, norm_div, norm_mul] at a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄
  rw [Real.log_div y0 x0] at a₂
  rw [Real.log_div (mul_ne_zero y0 x1) (mul_ne_zero x0 y1), Real.log_mul y0 x1,
    Real.log_mul x0 y1] at a₃
  rw [Real.log_div x1 y1] at a₄
  rw [Real.log_div xy x0] at b₂
  rw [Real.log_div xy (mul_ne_zero x0 y1), Real.log_mul x0 y1] at b₃
  rw [Real.log_div xy y1] at b₄
  have e : ∀ n : ℤ, ∀ z : ℂ, (n • z).re = n * z.re := fun n z => by simp
  simp only [e, add_re, a₀, a₁, a₂, a₃, a₄, b₀, b₁, b₂, b₃, b₄] at k
  have hr0 : ((r : ℂ) * (π * I)).re = 0 := by simp
  rw [hr0] at k
  push_cast
  norm_num [pow_succ] at k
  linear_combination k

/-- The imaginary part of a quotient has the sign of that of the numerator times the conjugate
denominator. -/
theorem div_im_pos {z w : ℂ} (hw : w ≠ 0) (h : 0 < z.im * w.re - z.re * w.im) : 0 < (z / w).im := by
  rw [div_im, ← sub_div]
  exact div_pos h (normSq_pos.2 hw)

/-- Over a point `y` of the upper half-plane the points `x` inside the triangle `0`, `1`, `y` give
five positive shapes. -/
theorem exists_isPositive {y : ℂ} (hy : 0 < y.im) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < 1) : ((a + b * y : ℂ), y) ∈ fivePairs ∧
      ∃ s, IsPositive s ∧ ∀ i, (s i).1 = fiveShapes (a + b * y) y i := by
  set x : ℂ := a + b * y with hx
  have xre : x.re = a + b * y.re := by simp [hx]
  have xim : x.im = b * y.im := by simp [hx]
  have hxim : 0 < x.im := xim ▸ mul_pos hb hy
  have ne : ∀ {z : ℂ} (r : ℝ), 0 < z.im → z ≠ r := fun r hz h => by simp [h] at hz
  have hu : (x, y) ∈ fivePairs := by
    refine ⟨by simpa using ne 0 hxim, by simpa using ne 1 hxim, by simpa using ne 0 hy,
      by simpa using ne 1 hy, fun h => ?_⟩
    have h' : x.im = y.im := congrArg im h
    rw [xim] at h'
    nlinarith
  have pos : ∀ i, 0 < (fiveShapes x y i).im := by
    have x0 : x ≠ 0 := hu.1
    have y1 : 1 - y ≠ 0 := sub_ne_zero.2 hu.2.2.2.1.symm
    rw [(fiveShapes_eq hu).1]
    intro i
    fin_cases i
    · exact hxim
    · exact hy
    · refine div_im_pos x0 ?_
      rw [xre, xim]
      nlinarith [mul_pos ha hy]
    · refine div_im_pos (mul_ne_zero x0 y1) ?_
      simp only [mul_im, mul_re, sub_re, sub_im, one_re, one_im, xre, xim]
      have hc : 0 < 1 - a - b := by linarith
      have key : 0 < y.im * (a * b * ((1 - y.re) ^ 2 + y.im ^ 2) + a * (1 - a - b) +
          b * (1 - a - b) * (y.re ^ 2 + y.im ^ 2)) := by positivity
      convert key using 1
      ring
    · refine div_im_pos y1 ?_
      simp only [sub_re, sub_im, one_re, one_im, xre, xim]
      nlinarith [mul_pos (show 0 < 1 - a - b by linarith) hy]
  exact ⟨hu, fun i => ⟨fiveShapes x y i, (fiveShapes_ne hu i).1,
    fun h => (fiveShapes_ne hu i).2 (sub_eq_zero.2 h.symm)⟩, ⟨⟨(x, y), hu, fun _ => rfl⟩, pos⟩,
    fun _ => rfl⟩

/-- A multiple of the logarithm that stays bounded near `0` is zero. -/
theorem eq_zero_of_log_add {c : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (h : ∀ t, 0 < t → t < 1 / 2 → c * Real.log t + f t = 0) : c = 0 := by
  by_contra hc
  have h₁ : Filter.Tendsto (fun t => -(f t / c)) (𝓝[>] 0) (𝓝 (-(f 0 / c))) :=
    ((hf.div_const c).neg).mono_left nhdsWithin_le_nhds
  refine not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ (h₁.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  rw [eq_comm, ← neg_div, eq_div_iff hc]
  linear_combination h t ht.1 ht.2

/-- The values of `ν` vanish at the alternating sums of flattenings with given integers over all
positive shapes exactly when the integers satisfy the five equations. -/
theorem forall_nu_eq_zero_iff (p q : Fin 5 → ℤ) :
    (∀ s, IsPositive s →
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • nu (PreBlochGroup.symbol ⟨s i, p i, q i⟩) = 0) ↔
      Equations p q := by
  constructor
  · intro h
    set c₁ : ℤ := q 0 - p 2 - q 2 + p 3 + q 3 with hc₁
    set c₂ : ℤ := p 0 - q 3 + q 4 with hc₂
    set c₃ : ℤ := -q 1 + q 2 - q 3 with hc₃
    set c₄ : ℤ := -p 1 + p 3 + q 3 - p 4 - q 4 with hc₄
    set c₅ : ℤ := p 2 - p 3 + p 4 with hc₅
    have rel : ∀ {y : ℂ} {a b : ℝ}, 0 < y.im → 0 < a → 0 < b → a + b < 1 →
        (c₁ : ℝ) * Real.log ‖(a + b * y : ℂ)‖ + c₂ * Real.log ‖1 - (a + b * y : ℂ)‖ +
          c₃ * Real.log ‖y‖ + c₄ * Real.log ‖1 - y‖ + c₅ * Real.log ‖(a + b * y : ℂ) - y‖ = 0 :=
      fun hy ha hb hab => by
        obtain ⟨hu, s, hs, hx⟩ := exists_isPositive hy ha hb hab
        exact log_relation hs hu hx (h s hs)
    have log_smul : ∀ {t : ℝ} {z : ℂ}, 0 < t → z ≠ 0 →
        Real.log ‖(t : ℂ) * z‖ = Real.log t + Real.log ‖z‖ := fun ht hz => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le,
        Real.log_mul ht.ne' (norm_ne_zero_iff.2 hz)]
    have I1 : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg im h
    have e₅ : c₅ = 0 := by
      refine Int.cast_eq_zero.1 (eq_zero_of_log_add (c := (c₅ : ℝ)) (f := fun t =>
        (c₁ : ℝ) * Real.log ‖((t : ℝ) + ((1 - 2 * t : ℝ) : ℂ) * I : ℂ)‖ +
          c₂ * Real.log ‖1 - ((t : ℝ) + ((1 - 2 * t : ℝ) : ℂ) * I : ℂ)‖ +
          c₃ * Real.log ‖I‖ + c₄ * Real.log ‖1 - I‖ + c₅ * Real.log ‖(1 - 2 * I : ℂ)‖) ?_ ?_)
      · have h₁ : ContinuousAt (fun t : ℝ =>
            Real.log ‖((t : ℝ) + ((1 - 2 * t : ℝ) : ℂ) * I : ℂ)‖) 0 :=
          ContinuousAt.log (Continuous.continuousAt (by fun_prop)) (by simp)
        have h₂ : ContinuousAt (fun t : ℝ =>
            Real.log ‖1 - ((t : ℝ) + ((1 - 2 * t : ℝ) : ℂ) * I : ℂ)‖) 0 :=
          ContinuousAt.log (Continuous.continuousAt (by fun_prop)) (by simpa using I1)
        fun_prop
      · intro t ht ht'
        have := rel (y := I) (a := t) (b := 1 - 2 * t) (by simp) ht (by linarith) (by linarith)
        rw [show ((t : ℝ) + ((1 - 2 * t : ℝ) : ℂ) * I : ℂ) - I = t * (1 - 2 * I) by push_cast; ring,
          log_smul ht (fun h => by simpa using congrArg re h)] at this
        linear_combination this
    have e₁ : c₁ = 0 := by
      refine Int.cast_eq_zero.1 (eq_zero_of_log_add (c := (c₁ : ℝ)) (f := fun t =>
        (c₁ : ℝ) * Real.log ‖(1 + I : ℂ)‖ + c₂ * Real.log ‖1 - ((t : ℝ) + (t : ℝ) * I : ℂ)‖ +
          c₃ * Real.log ‖I‖ + c₄ * Real.log ‖1 - I‖) ?_ ?_)
      · have h₂ : ContinuousAt (fun t : ℝ => Real.log ‖1 - ((t : ℝ) + (t : ℝ) * I : ℂ)‖) 0 :=
          ContinuousAt.log (Continuous.continuousAt (by fun_prop)) (by simp)
        fun_prop
      · intro t ht ht'
        have := rel (y := I) (a := t) (b := t) (by simp) ht ht (by linarith)
        rw [e₅, Int.cast_zero, zero_mul, add_zero,
          show Real.log ‖((t : ℝ) + (t : ℝ) * I : ℂ)‖ = Real.log t + Real.log ‖(1 + I : ℂ)‖ by
            rw [← log_smul ht fun h => by simpa using congrArg im h, mul_add, mul_one]] at this
        linear_combination this
    have e₂ : c₂ = 0 := by
      refine Int.cast_eq_zero.1 (eq_zero_of_log_add (c := (c₂ : ℝ)) (f := fun t =>
        (c₂ : ℝ) * Real.log ‖(2 - I : ℂ)‖ + c₃ * Real.log ‖I‖ + c₄ * Real.log ‖1 - I‖)
        continuousAt_const ?_)
      intro t ht ht'
      have := rel (y := I) (a := 1 - 2 * t) (b := t) (by simp) (by linarith) ht (by linarith)
      rw [e₅, e₁, Int.cast_zero, zero_mul, zero_mul, add_zero, zero_add,
        show (1 : ℂ) - (((1 - 2 * t : ℝ) : ℂ) + (t : ℝ) * I) = t * (2 - I) by push_cast; ring,
        log_smul ht fun h => by simpa using congrArg im h] at this
      linear_combination this
    have last : ∀ {y : ℂ}, 0 < y.im →
        (c₃ : ℝ) * Real.log ‖y‖ + c₄ * Real.log ‖1 - y‖ = 0 := fun {y} hy => by
      have := rel (y := y) (a := 1 / 3) (b := 1 / 3) hy (by norm_num) (by norm_num) (by norm_num)
      rw [e₅, e₁, e₂] at this
      simpa using this
    have e₄ : c₄ = 0 := by
      have := last (y := I) (by simp)
      rw [norm_I, Real.log_one, mul_zero, zero_add] at this
      refine Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (Real.log_pos ?_).ne')
      rw [← one_lt_sq_iff₀ (norm_nonneg _), ← normSq_eq_norm_sq]
      norm_num [normSq_apply]
    have e₃ : c₃ = 0 := by
      have := last (y := 2 * I) (by simp)
      rw [e₄, Int.cast_zero, zero_mul, add_zero] at this
      refine Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (Real.log_pos ?_).ne')
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h s hs
    have h' := congrArg nu (fiveTerm_eq_zero ((isLiftedFiveTerm_iff hs p q).2 h))
    rw [← map_zero nu, ← h']
    simp [Fin.sum_univ_five]
    abel

end Checks.GeneralLift

end
