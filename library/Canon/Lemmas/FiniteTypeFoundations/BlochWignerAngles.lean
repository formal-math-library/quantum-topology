/-
The Bloch–Wigner function by the angles of a triangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Lemmas.Hyperbolic.IdealSimplex

/-!
# The Bloch–Wigner function and the angles of a triangle

The five-term relation of a number `z` above the real line and its conjugate has, besides these
two, three terms on the unit circle, where the function is a value of the Lobachevsky function. So
the value at `z` is the sum of the values of the Lobachevsky function at the angles of the triangle
with the vertices `0`, `1` and `z`. On the real line the function vanishes.

## Main results

* `FiniteTypeFoundations.wignerShape_eq_sum_lobachevsky`
* `FiniteTypeFoundations.wignerShape_of_eq_conj`, `FiniteTypeFoundations.wignerShape_eq_zero`
-/

noncomputable section

open Complex RogersSheets ComplexConjugate Hyperbolic
open scoped Real

namespace FiniteTypeFoundations

/-- **The five-term relation of two shapes.** -/
theorem wignerShape_five_pair {p q : PreBloch.Shape} (h : p.1 ≠ q.1) :
    ∃ u v t : PreBloch.Shape, u.1 * p.1 = q.1 ∧ v.1 * (p.1 * (1 - q.1)) = q.1 * (1 - p.1) ∧
      t.1 * (1 - q.1) = 1 - p.1 ∧
      wignerShape p = wignerShape q - wignerShape u + wignerShape v - wignerShape t := by
  set x : Fin 5 → OnePoint ℂ := ![(q.1 : OnePoint ℂ), (p.1 : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
    OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)] with hx
  have hinj : Function.Injective x := by
    have h1 := p.2
    have h2 := q.2
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  set s : Fin 5 → PreBloch.Shape := fun i =>
    PreBloch.shape (x ∘ i.succAbove) (hinj.comp Fin.succAbove_right_injective) with hs
  obtain ⟨h2, h3, h4⟩ := crossRatio_five x hinj s fun _ => rfl
  have e (a : ℂ) : PreBloch.crossRatio a (1 : ℂ) OnePoint.infty (0 : ℂ) = a := by
    simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
  have e0 : s 0 = p := Subtype.ext (e p.1)
  have e1 : s 1 = q := Subtype.ext (e q.1)
  have h5 := wignerShape_five x hinj
  rw [Fin.sum_univ_five] at h5
  rw [e0, e1] at h2 h3 h4
  refine ⟨s 2, s 3, s 4, h2, h3, h4, ?_⟩
  change (-1 : ℤ) ^ 0 • wignerShape (s 0) + (-1 : ℤ) ^ 1 • wignerShape (s 1) +
    (-1 : ℤ) ^ 2 • wignerShape (s 2) + (-1 : ℤ) ^ 3 • wignerShape (s 3) +
    (-1 : ℤ) ^ 4 • wignerShape (s 4) = 0 at h5
  rw [e0, e1] at h5
  simp only [zsmul_eq_mul] at h5
  norm_num at h5
  linarith

/-- The function changes its sign under complex conjugation, off the cut. -/
theorem wignerShape_of_eq_conj {z w : PreBloch.Shape} (h : 1 - z.1 ∈ slitPlane)
    (hw : w.1 = conj z.1) : wignerShape w = -wignerShape z := by
  have h' : 1 - w.1 = conj (1 - z.1) := by rw [hw, map_sub, map_one]
  have hn : (1 - z.1).arg ≠ π := slitPlane_arg_ne_pi h
  have hd : dilog w.1 = conj (dilog z.1) := by
    simp only [dilog, map_neg, intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_conj, neg_inj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [map_div₀, conj_ofReal, hw, ← log_conj _ (slitPlane_arg_ne_pi
      (one_sub_mul_mem_slitPlane h (Set.Ioc_subset_Icc_self ht))), map_sub, map_one, map_mul]
  rw [wignerShape_eq_dilog z h, wignerShape_eq_dilog w (by
    rw [h', mem_slitPlane_iff]
    simpa [mem_slitPlane_iff] using h), hd, h', log_conj _ hn, hw]
  simp [log_re]
  ring

/-- The function vanishes at the real shapes. -/
theorem wignerShape_eq_zero {z : PreBloch.Shape} (h : z.1.im = 0) : wignerShape z = 0 := by
  have h0 : ∀ (w : PreBloch.Shape) (y : ℝ), w.1 = y → y < 1 → wignerShape w = 0 :=
    fun w y hw hy => by
      have := wignerShape_of_eq_conj (z := w) (w := w)
        (mem_slitPlane_iff.2 (.inl (by simpa [hw] using hy))) (by rw [hw, conj_ofReal])
      linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, z.1 = x := ⟨z.1.re, Complex.ext rfl h⟩
  rcases lt_or_ge x 1 with hr | hr
  · exact h0 z x hx hr
  have hx0 : (x : ℂ) ≠ 0 := hx ▸ z.2.1
  obtain ⟨u, v, t, hu, hv, ht, e⟩ := wignerShape_five_pair (p := z)
    (q := ⟨((-1 : ℝ) : ℂ), by norm_num, by norm_num⟩) (by
      rw [hx]
      exact ofReal_injective.ne (by linarith))
  rw [hx] at hu hv ht
  rw [e, h0 _ (-1) rfl (by norm_num),
    h0 u (-1 / x) (by push_cast at hu ⊢; exact eq_div_of_mul_eq hx0 hu)
      (by rw [div_lt_one] <;> linarith),
    h0 v ((x - 1) / (2 * x)) (by
      push_cast at hv ⊢
      rw [eq_div_iff (mul_ne_zero two_ne_zero hx0)]
      linear_combination hv) (by rw [div_lt_one] <;> linarith),
    h0 t ((1 - x) / 2) (by
      push_cast at ht ⊢
      linear_combination ht / 2) (by linarith)]
  norm_num

/-- The value at a point of the unit circle. -/
theorem wignerShape_of_eq_exp {z : PreBloch.Shape} {θ : ℝ} (h : z.1 = exp (θ * I)) :
    wignerShape z = 2 * lobachevsky (θ / 2) := by
  have hn : ‖z.1‖ = 1 := by rw [h, norm_exp_ofReal_mul_I]
  have hre : z.1.re < 1 := ((re_le_norm z.1).trans_eq hn).lt_of_ne fun e => z.2.2 <|
    Complex.ext e (abs_re_eq_norm.1 (by rw [e, hn, abs_one]))
  rw [wignerShape_eq_dilog z (mem_slitPlane_iff.2 (.inl (by simpa using hre))), log_re, hn,
    Real.log_one, zero_mul, add_zero, h, dilog_exp_mul_I_im]

/-- **The value at a triangle.** -/
theorem wignerShape_eq_sum_lobachevsky {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) {z : PreBloch.Shape} (hz : z.1 = angleVertex α β γ) :
    wignerShape z = lobachevsky α + lobachevsky β + lobachevsky γ := by
  have sa := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sc := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hK : ((Real.sin β / Real.sin γ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (div_pos sb sc).ne'
  have hL : ((Real.sin α / Real.sin γ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (div_pos sa sc).ne'
  have e1 := one_sub_angleVertex h sc.ne'
  rw [← hz] at e1
  rw [angleVertex] at hz
  have ez : conj z.1 = (Real.sin β / Real.sin γ : ℝ) * exp (-(α * I)) := by
    rw [hz, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal, mul_neg]
  have e2 : 1 - conj z.1 = (Real.sin α / Real.sin γ : ℝ) * exp (β * I) := by
    have := congrArg conj e1
    rwa [map_sub, map_one, map_mul, conj_ofReal, ← exp_conj, map_neg, map_mul, conj_I,
      conj_ofReal, mul_neg, neg_neg] at this
  have him : 0 < z.1.im := by
    rw [hz, im_ofReal_mul, exp_ofReal_mul_I_im]
    positivity
  have hq : conj z.1 ≠ 0 ∧ conj z.1 ≠ 1 :=
    ⟨fun e => z.2.1 (by simpa using e), fun e => z.2.2 (by simpa using congrArg conj e)⟩
  obtain ⟨u, v, t, hu, hv, ht, e⟩ := wignerShape_five_pair (p := z) (q := ⟨conj z.1, hq⟩)
    fun e => him.ne' (conj_eq_iff_im.1 e.symm)
  have hc := wignerShape_of_eq_conj (z := z) (w := ⟨conj z.1, hq⟩)
    (mem_slitPlane_iff.2 (.inr (by simpa using him.ne'))) rfl
  have key {s : ℂ} {a θ : ℝ} {c : ℂ} (hc : c ≠ 0)
      (hs : s * (c * exp (a * I)) = c * exp ((a + θ) * I)) : s = exp (θ * I) := by
    rw [add_mul, exp_add] at hs
    exact mul_left_cancel₀ (mul_ne_zero hc (exp_ne_zero _)) (by linear_combination hs)
  change u.1 * z.1 = conj z.1 at hu
  change v.1 * (z.1 * (1 - conj z.1)) = conj z.1 * (1 - z.1) at hv
  change t.1 * (1 - conj z.1) = 1 - z.1 at ht
  rw [ez, hz] at hu
  rw [e2, e1, ez, hz] at hv
  rw [e2, e1] at ht
  have hu' := wignerShape_of_eq_exp (key (θ := -2 * α) hK (hu.trans (by push_cast; ring_nf)))
  have ht' := wignerShape_of_eq_exp (key (θ := -2 * β) hL (ht.trans (by push_cast; ring_nf)))
  have hv' := wignerShape_of_eq_exp (z := v) (θ := -2 * α + -2 * β) <|
    key (a := α + β) (mul_ne_zero hK hL) (by
      have r : exp ((α + β : ℝ) * I) = exp (α * I) * exp (β * I) := by
        rw [← exp_add]
        push_cast
        ring_nf
      have l : exp (((α + β : ℝ) + (-2 * α + -2 * β : ℝ)) * I) =
          exp (-(α * I)) * exp (-(β * I)) := by
        rw [← exp_add]
        push_cast
        ring_nf
      rw [r, l]
      linear_combination hv)
  have hγ' : lobachevsky ((-2 * α + -2 * β) / 2) = lobachevsky γ := by
    rw [← lobachevsky_add_pi, show (-2 * α + -2 * β) / 2 + π = γ by linarith]
  rw [show -2 * α / 2 = -α by ring, lobachevsky_neg] at hu'
  rw [show -2 * β / 2 = -β by ring, lobachevsky_neg] at ht'
  rw [hγ'] at hv'
  linarith

/-- Below the real line the value is the negative of that at the mirror image. -/
theorem wignerShape_eq_neg_sum_lobachevsky {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) {z : PreBloch.Shape} (him : z.1.im < 0)
    (hz : conj z.1 = angleVertex α β γ) :
    wignerShape z = -(lobachevsky α + lobachevsky β + lobachevsky γ) := by
  have hq : conj z.1 ≠ 0 ∧ conj z.1 ≠ 1 :=
    ⟨fun e => z.2.1 (by simpa using e), fun e => z.2.2 (by simpa using congrArg conj e)⟩
  have hc := wignerShape_of_eq_conj (z := z) (w := ⟨conj z.1, hq⟩)
    (mem_slitPlane_iff.2 (.inr (by simpa using him.ne))) rfl
  rw [← wignerShape_eq_sum_lobachevsky hα hβ hγ h (z := ⟨conj z.1, hq⟩) hz, hc, neg_neg]

end FiniteTypeFoundations
