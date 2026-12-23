/-
Crossings of graphs over axes.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Strip
import Canon.Lemmas.BorderedFloer.CurvePosition.SelfMeeting
import Canon.Lemmas.BorderedFloer.CurvePosition.Meeting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Crossings of graphs over axes

For two axes and slightly wobbling graphs in their strips: translates of distinct axes give graphs
that meet at most once, only if the axes cross, and transversely if one of the graphs is straight.
The bounds are uniform in the translate because distinct integral axes are apart.

## Main definitions

* `BorderedFloer.CurvePosition.IsSmall`: small periodic functions.

## Main results

* `BorderedFloer.CurvePosition.Axis.exists_threshold`: crossings with translates of other axes.
* `BorderedFloer.CurvePosition.Axis.line_meet_of_fix`: crossings over a common axis.
* `BorderedFloer.CurvePosition.Axis.exists_isTightLine`: graphs over axes are tight.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-- A periodic function with value and slope at most `ε`. -/
structure IsSmall (σ : ℝ → ℝ) (ε : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  periodic : Function.Periodic σ 1
  abs_le : ∀ t, |σ t| ≤ ε
  abs_deriv_le : ∀ t, |deriv σ t| ≤ ε

/-- A bound on the slope bounds the differences. -/
theorem IsSmall.abs_sub_le {σ : ℝ → ℝ} {ε : ℝ} (h : IsSmall σ ε) (s t : ℝ) :
    |σ s - σ t| ≤ ε * |s - t| := by
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := σ) (C := ε)
    (fun x _ => h.contDiff.differentiable (by simp) x)
    (fun x _ => by rw [norm_eq_abs]; exact h.abs_deriv_le x) (mem_univ t) (mem_univ s)
  simpa [norm_eq_abs] using this

/-- Zero is small. -/
theorem isSmall_zero {ε : ℝ} (hε : 0 ≤ ε) : IsSmall (fun _ => 0) ε :=
  ⟨contDiff_const, fun _ => rfl, fun _ => by simpa, fun _ => by simpa⟩

/-- Smaller is small. -/
theorem IsSmall.mono {σ : ℝ → ℝ} {ε ε' : ℝ} (h : IsSmall σ ε) (hε : ε ≤ ε') : IsSmall σ ε' :=
  ⟨h.contDiff, h.periodic, fun t => (h.abs_le t).trans hε, fun t => (h.abs_deriv_le t).trans hε⟩

/-- The wobble with one period and height `ε / 8`. -/
def wobble (ε t : ℝ) : ℝ :=
  ε / 8 * Real.sin (2 * π * t)

/-- The derivative of the wobble. -/
theorem hasDerivAt_wobble (ε t : ℝ) :
    HasDerivAt (wobble ε) (ε / 8 * (Real.cos (2 * π * t) * (2 * π))) t := by
  unfold wobble
  simpa using (((hasDerivAt_id t).const_mul (2 * π)).sin).const_mul (ε / 8)

/-- The wobble is small. -/
theorem isSmall_wobble {ε : ℝ} (hε : 0 ≤ ε) : IsSmall (wobble ε) ε := by
  refine ⟨by unfold wobble; fun_prop, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · simp only [wobble]
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  · rw [wobble, abs_mul, abs_of_nonneg (by positivity)]
    nlinarith [Real.abs_sin_le_one (2 * π * t), abs_nonneg (Real.sin (2 * π * t))]
  · rw [(hasDerivAt_wobble ε t).deriv, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ε / 8 by positivity),
      abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    have h1 := Real.abs_cos_le_one (2 * π * t)
    have h2 : 2 * π ≤ 8 := by linarith [pi_le_four]
    have h3 : |Real.cos (2 * π * t)| * (2 * π) ≤ 8 := by nlinarith [abs_nonneg (Real.cos (2 * π * t))]
    nlinarith

/-- At a zero the wobble has a slope. -/
theorem deriv_wobble_ne_zero {ε t : ℝ} (hε : ε ≠ 0) (h : wobble ε t = 0) :
    deriv (wobble ε) t ≠ 0 := by
  rw [(hasDerivAt_wobble ε t).deriv]
  have hs : Real.sin (2 * π * t) = 0 := by simpa [wobble, hε] using h
  have hc : Real.cos (2 * π * t) ≠ 0 := fun hc => by
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this
    norm_num at this
  positivity

/-- Unit future vectors over one point of the disc are equal. -/
theorem eq_of_pr_eq {x y : Space} (hx : Timelike x) (hy : Timelike y) (hx1 : form x x = 1)
    (hy1 : form y y = 1) (h : pr x = pr y) : x = y := by
  set z := pr x
  have ex : x.1 • ((1 : ℝ), z) = x := smul_pr hx.1.ne'
  have ey : y.1 • ((1 : ℝ), z) = y := by rw [h]; exact smul_pr hy.1.ne'
  rw [← ex, form_smul_left, form_smul_right] at hx1
  rw [← ey, form_smul_left, form_smul_right] at hy1
  have hz : form (1, z) (1, z) ≠ 0 := fun hc => by rw [hc] at hx1; simp at hx1
  have h2 : x.1 * x.1 = y.1 * y.1 :=
    mul_right_cancel₀ hz (by linear_combination hx1 - hy1)
  rw [← ex, ← ey, (mul_self_inj hx.1.le hy.1.le).1 h2]

namespace Axis

variable {W W' : FreeGroup (Fin 2)} (A : Axis W) (A' : Axis W')

/-- The second coordinate of a point given by a unit vector. -/
theorem strip_coord_pr {x : Space} (hx : Timelike x) (hx1 : form x x = 1) :
    (A.strip.coord (pr x)).2 = -form x A.e := by
  have e : ((1 : ℝ), pr x) = x.1⁻¹ • x := by
    rw [Prod.ext_iff]; exact ⟨by simp [hx.1.ne'], rfl⟩
  have := hx.1
  rw [strip_coord_snd, e, form_smul_left, form_smul_left, form_smul_right, hx1, mul_one,
    sqrt_mul_self (inv_pos.2 this).le]
  field_simp

/-- A translate of a graph is the graph over the translated axis. -/
theorem act_strip_line (g : FreeGroup (Fin 2)) (σ : ℝ → ℝ) (t : ℝ) :
    act g (A.strip.line σ t) = (A.conj g).strip.line σ t := by
  rw [Strip.line, Strip.line, strip_toFun, strip_toFun, act_pr (A.timelike_point _).1.ne']
  congr 1
  simp only [point, pt, conj, map_add, map_smul]

/-- The product of a point over the axis with a vector. -/
theorem form_point_right (s y : ℝ) (m : Space) :
    form (A.point (s, y)) m = √(1 + y ^ 2) * form (A.pt s) m + y * form A.e m := by
  simp [point, form_add_left, form_smul_left]

/-- The product of the moving point with a vector and its velocity. -/
theorem hasDerivAt_form_pt (m : Space) (s : ℝ) :
    HasDerivAt (fun u => form (A.pt u) m)
      (A.ℓ * (form A.f m * sinh (A.ℓ * s) + form A.h m * cosh (A.ℓ * s))) s := by
  have h1 := ((hasDerivAt_id' s).const_mul A.ℓ).cosh.mul_const (form A.f m)
  have h2 := ((hasDerivAt_id' s).const_mul A.ℓ).sinh.mul_const (form A.h m)
  refine ((h1.add h2).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp [pt, form_add_left, form_smul_left]

/-- The velocity and the value are the sides of a hyperbola. -/
theorem velocity_sq {m : Space} (hm : form m m = -1) (s : ℝ) :
    (form A.f m * sinh (A.ℓ * s) + form A.h m * cosh (A.ℓ * s)) ^ 2 =
      form (A.pt s) m ^ 2 + (1 - form A.e m ^ 2) := by
  have h := A.form_eq m m
  rw [hm, form_comm m A.f, form_comm m A.h, form_comm m A.e] at h
  simp only [pt, form_add_left, form_smul_left]
  linear_combination h + (form A.h m ^ 2 - form A.f m ^ 2) * cosh_sq_sub_sinh_sq (A.ℓ * s)

/-- When the axes cross the value moves at least linearly. -/
theorem le_abs_form_pt_sub {m : Space} (hm : form m m = -1) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : κ ^ 2 ≤ 1 - form A.e m ^ 2) (s s' : ℝ) :
    κ * |A.ℓ| * |s - s'| ≤ |form (A.pt s) m - form (A.pt s') m| := by
  set μ := A.ℓ * ((s + s') / 2)
  set ν := A.ℓ * ((s - s') / 2)
  have e : form (A.pt s) m - form (A.pt s') m =
      2 * sinh ν * (form A.f m * sinh μ + form A.h m * cosh μ) := by
    simp only [pt, form_add_left, form_smul_left]
    rw [show A.ℓ * s = μ + ν by simp only [μ, ν]; ring,
      show A.ℓ * s' = μ - ν by simp only [μ, ν]; ring, cosh_add, cosh_sub, sinh_add, sinh_sub]
    ring
  have h1 : κ ≤ |form A.f m * sinh μ + form A.h m * cosh μ| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
    rw [sq_abs, A.velocity_sq hm]
    nlinarith [sq_nonneg (form (A.pt ((s + s') / 2)) m)]
  have h2 : |ν| ≤ |sinh ν| := by rw [abs_sinh]; exact self_le_sinh_iff.2 (abs_nonneg ν)
  rw [e, abs_mul, abs_mul, abs_two]
  calc κ * |A.ℓ| * |s - s'| = 2 * |ν| * κ := by
        simp only [ν, abs_mul, abs_div, abs_two]; ring
    _ ≤ _ := mul_le_mul (by linarith) h1 hκ (by positivity)

/-- The equation of a meeting seen from the other axis. -/
theorem form_of_meet {s t y y' : ℝ} (h : A.strip.toFun (s, y) = A'.strip.toFun (t, y')) :
    √(1 + y ^ 2) * form (A.pt s) A'.e + y * form A.e A'.e = -y' := by
  rw [strip_toFun, strip_toFun] at h
  have e := eq_of_pr_eq (A.timelike_point _) (A'.timelike_point _) (A.form_point_point _)
    (A'.form_point_point _) h
  rw [← A.form_point_right, e, (A'.form_point _).1]

/-- Two graphs over crossing axes: the times of two meetings are close in terms of each other. -/
theorem abs_sub_le_of_meet {ε κ : ℝ} (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (hγ : κ ^ 2 ≤ 1 - form A.e A'.e ^ 2) {σ σ' : ℝ → ℝ} (hσ : IsSmall σ ε) (hσ' : IsSmall σ' ε)
    {s t s' t' : ℝ} (h : A.strip.line σ s = A'.strip.line σ' t)
    (h' : A.strip.line σ s' = A'.strip.line σ' t') :
    κ * |A.ℓ| * |s - s'| ≤ 3 * ε * |s - s'| + ε * |t - t'| := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hσ.abs_le 0)
  have e1 := A.form_of_meet A' h
  have e2 := A.form_of_meet A' h'
  have hγ1 : |form A.e A'.e| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
  set γ := form A.e A'.e
  set a := form (A.pt s) A'.e
  set a' := form (A.pt s') A'.e
  set r := √(1 + σ s ^ 2)
  set r' := √(1 + σ s' ^ 2)
  have hr : 1 ≤ r := one_le_sqrt.2 (by nlinarith)
  have hr' : 1 ≤ r' := one_le_sqrt.2 (by nlinarith)
  have hrr : |r - r'| ≤ |σ s - σ s'| := by
    have h1 : r ^ 2 = 1 + σ s ^ 2 := sq_sqrt (by positivity)
    have h2 : r' ^ 2 = 1 + σ s' ^ 2 := sq_sqrt (by positivity)
    have h3 : |σ s| ≤ r := abs_le_of_sq_le_sq' (by rw [sq_abs, h1]; linarith) (by linarith) |>.2
    have h4 : |σ s'| ≤ r' := abs_le_of_sq_le_sq' (by rw [sq_abs, h2]; linarith) (by linarith) |>.2
    have h5 : |r - r'| * (r + r') = |σ s - σ s'| * |σ s + σ s'| := by
      rw [← abs_of_pos (show 0 < r + r' by linarith), ← abs_mul, ← abs_mul]
      congr 1
      linear_combination h1 - h2
    nlinarith [abs_add_le (σ s) (σ s'), abs_nonneg (σ s - σ s')]
  have ha : |a'| ≤ 2 * ε := by
    have : |r' * a'| ≤ 2 * ε := by
      rw [show r' * a' = -σ' t' + -(σ s' * γ) by linarith]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul]
      nlinarith [hσ'.abs_le t', hσ.abs_le s', abs_nonneg (σ s'), abs_nonneg γ]
    rw [abs_mul, abs_of_pos (show 0 < r' by linarith)] at this
    nlinarith [abs_nonneg a']
  have hd : |a - a'| ≤ |σ' t - σ' t'| + |σ s - σ s'| + 2 * ε * |σ s - σ s'| := by
    have e3 : r * (a - a') = -(σ' t - σ' t') + (-(γ * (σ s - σ s')) + -(a' * (r - r'))) := by
      linear_combination e1 - e2
    have h6 : |r * (a - a')| ≤ |σ' t - σ' t'| + |σ s - σ s'| + 2 * ε * |σ s - σ s'| := by
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, add_assoc]
      refine add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [abs_neg, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hγ1
      · rw [abs_neg, abs_mul]
        exact mul_le_mul ha hrr (abs_nonneg _) (by linarith)
    rw [abs_mul, abs_of_pos (show 0 < r by linarith)] at h6
    nlinarith [abs_nonneg (a - a')]
  calc κ * |A.ℓ| * |s - s'| ≤ |a - a'| := A.le_abs_form_pt_sub A'.form_ee hκ hγ s s'
    _ ≤ _ := hd
    _ ≤ _ := by
      nlinarith [hσ'.abs_sub_le t t', hσ.abs_sub_le s s', abs_nonneg (s - s'),
        abs_nonneg (σ s - σ s')]

/-- Graphs over axes that do not cross do not meet. -/
theorem not_meet {C ε : ℝ} (hC : 0 < C) (hε : ε * (2 + 3 * C) ≤ 1)
    (hgap : 1 ≤ C * |form A.e A'.e ^ 2 - 1|) (hγ : 1 < |form A.e A'.e|)
    {s t y y' : ℝ} (hy : |y| ≤ ε) (hy' : |y'| ≤ ε) :
    A.strip.toFun (s, y) ≠ A'.strip.toFun (t, y') := by
  intro h
  have e := A.form_of_meet A' h
  have hv := A.velocity_sq A'.form_ee s
  set γ := form A.e A'.e
  set a := form (A.pt s) A'.e
  set r := √(1 + y ^ 2)
  have hr : 1 ≤ r := one_le_sqrt.2 (by nlinarith)
  have hsq : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
  rw [abs_of_pos (by nlinarith : (0 : ℝ) < γ ^ 2 - 1)] at hgap
  have h1 : (1 + |γ|) ^ 2 ≤ (4 + 6 * C) * (γ ^ 2 - 1) := by
    rcases le_or_gt |γ| 2 with h2 | h2 <;> nlinarith
  have h2 : r * |a| ≤ ε * (1 + |γ|) := by
    rw [← abs_of_pos (show 0 < r by linarith), ← abs_mul,
      show r * a = -y' + -(y * γ) by linarith]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul]
    nlinarith [abs_nonneg γ]
  have h3 : |a| ≤ ε * (1 + |γ|) := le_trans (by nlinarith [abs_nonneg a]) h2
  have h4 : γ ^ 2 - 1 ≤ a ^ 2 := by
    nlinarith [sq_nonneg (form A.f A'.e * sinh (A.ℓ * s) + form A.h A'.e * cosh (A.ℓ * s))]
  have h5 : a ^ 2 ≤ ε ^ 2 * ((4 + 6 * C) * (γ ^ 2 - 1)) := by
    rw [← sq_abs a]
    calc |a| ^ 2 ≤ (ε * (1 + |γ|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg a) h3 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
  have h6 : ε ^ 2 * (4 + 6 * C) < 1 := by
    have hε0 : 0 ≤ ε := (abs_nonneg y).trans hy
    have h7 : ε * (4 + 6 * C) ≤ 2 := by nlinarith
    have h8 : ε ≤ 1 / 2 := by nlinarith
    rcases hε0.eq_or_lt with h9 | h9
    · rw [← h9]; norm_num
    · nlinarith
  nlinarith

/-- The value of the coordinate across another axis along a graph has a slope at a meeting. -/
theorem deriv_form_point_ne_zero {ε κ : ℝ} (hε1 : ε ≤ 1)
    (hγ : κ ^ 2 ≤ 1 - form A.e A'.e ^ 2) (hlt : 2 * ε < κ * |A.ℓ|) {σ : ℝ → ℝ} (hσ : IsSmall σ ε)
    {s t : ℝ} (h : A.strip.toFun (s, σ s) = A'.strip.toFun (t, 0)) :
    deriv (fun u => -form (A.point (u, σ u)) A'.e) s ≠ 0 := by
  have e := A.form_of_meet A' h
  have hv := A.velocity_sq A'.form_ee s
  have hγ1 : |form A.e A'.e| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
  have hd := (hσ.contDiff.differentiable (by simp) s).hasDerivAt
  have hs := ((hd.pow 2).const_add 1).sqrt (show (1 + σ s ^ 2) ≠ 0 by positivity)
  have h1 := ((hs.mul (A.hasDerivAt_form_pt A'.e s)).add (hd.mul_const (form A.e A'.e))).neg
  have h2 := h1.congr_of_eventuallyEq
    (Eventually.of_forall fun u => by simp [A.form_point_right] :
      (fun u => -form (A.point (u, σ u)) A'.e) =ᶠ[𝓝 s] _)
  rw [h2.deriv]
  intro hz
  set γ := form A.e A'.e
  set a := form (A.pt s) A'.e
  set r := √(1 + σ s ^ 2)
  set Q := form A.f A'.e * sinh (A.ℓ * s) + form A.h A'.e * cosh (A.ℓ * s)
  set d := deriv σ s
  have hr : 1 ≤ r := one_le_sqrt.2 (by nlinarith)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hσ.abs_le 0)
  have ha : |a| ≤ ε := by
    have h3 : r * |a| ≤ ε := by
      rw [← abs_of_pos (show 0 < r by linarith), ← abs_mul,
        show r * a = -(σ s * γ) by linarith, abs_neg, abs_mul]
      nlinarith [hσ.abs_le s, abs_nonneg (σ s), abs_nonneg γ]
    nlinarith [abs_nonneg a]
  have hQ : κ ≤ |Q| := abs_le_of_sq_le_sq' (by rw [sq_abs, hv]; nlinarith [sq_nonneg a])
    (abs_nonneg _) |>.2
  have h4 : r * (A.ℓ * Q) = -(σ s * d * a / r) + -(d * γ) := by
    simp at hz
    field_simp at hz ⊢
    linear_combination -hz
  have h5 : |σ s * d * a / r| ≤ ε := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (show 0 < r by linarith), div_le_iff₀ (by linarith)]
    calc |σ s| * |d| * |a| ≤ 1 * 1 * ε := by
          gcongr
          · exact (hσ.abs_le s).trans hε1
          · exact (hσ.abs_deriv_le s).trans hε1
      _ ≤ ε * r := by nlinarith
  have h6 : |d * γ| ≤ ε := by
    rw [abs_mul]
    nlinarith [hσ.abs_deriv_le s, abs_nonneg d, abs_nonneg γ]
  have h7 : κ * |A.ℓ| ≤ |r * (A.ℓ * Q)| := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < r by linarith)]
    calc κ * |A.ℓ| ≤ 1 * (|A.ℓ| * |Q|) := by nlinarith [abs_nonneg A.ℓ]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)
  rw [h4] at h7
  linarith [abs_add_le (-(σ s * d * a / r)) (-(d * γ)), abs_neg (σ s * d * a / r), abs_neg (d * γ)]

/-- Curves that the projection of the second differs from by translation have the same velocity. -/
theorem deriv_proj_act {M : ℝ → ℝ × ℝ} (hM : ∀ t, M t ∈ disc) (g : FreeGroup (Fin 2)) (t : ℝ) :
    deriv (fun u => proj (act g (M u))) t = deriv (fun u => proj (M u)) t := by
  simp only [fun u => proj_act g (hM u), deriv_add_const]

/-- Small graphs over two axes: a translate of the second that is on another line meets the first
at most once, only if the lines cross, and transversely if the second is straight. -/
theorem exists_threshold : ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ σ σ' : ℝ → ℝ, IsSmall σ ε₀ → IsSmall σ' ε₀ →
    ∀ g, ¬(boost g A'.e = A.e ∨ boost g A'.e = -A.e) →
      ∀ s t, A.strip.line σ s = act g (A'.strip.line σ' t) →
        |form A.e (boost g A'.e)| < 1 ∧
        (∀ s' t', A.strip.line σ s' = act g (A'.strip.line σ' t') → s' = s ∧ t' = t) ∧
        ((∀ u, σ' u = 0) → cross (deriv (fun u => proj (A.strip.line σ u)) s)
          (deriv (fun u => proj (A'.strip.line σ' u)) t) ≠ 0) := by
  set S := A.size * A'.size
  have hS : 0 < S := mul_pos A.size_pos A'.size_pos
  set κ := S⁻¹
  have hκ : 0 < κ := inv_pos.2 hS
  have hℓ : 0 < |A.ℓ| := abs_pos.2 A.ℓ_ne
  have hℓ' : 0 < |A'.ℓ| := abs_pos.2 A'.ℓ_ne
  set ε₀ := min (min 1 (1 / (2 + 3 * S ^ 2))) (min (κ * |A.ℓ| / 5) (κ * |A'.ℓ| / 5))
  have hε0 : 0 < ε₀ := by positivity
  have hε1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε₀ * (2 + 3 * S ^ 2) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε₀ ≤ κ * |A.ℓ| / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε₀ ≤ κ * |A'.ℓ| / 5 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, hε0, hε1, fun σ σ' hσ hσ' g hg s t h => ?_⟩
  rw [A'.act_strip_line] at h
  set B := A'.conj g
  have hgap := (A.one_le_gap A' g).resolve_left hg
  change 1 ≤ S ^ 2 * |form A.e B.e ^ 2 - 1| at hgap
  change |form A.e B.e| < 1 ∧ _
  have hlt : |form A.e B.e| < 1 := by
    rcases lt_trichotomy |form A.e B.e| 1 with h1 | h1 | h1
    · exact h1
    · rw [← sq_abs (form A.e B.e), h1] at hgap
      norm_num at hgap
    · exact absurd h (A.not_meet B (by positivity) hε2 hgap h1 (hσ.abs_le s) (hσ'.abs_le t))
  have hγ : κ ^ 2 ≤ 1 - form A.e B.e ^ 2 := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    rw [abs_of_neg (by nlinarith [sq_abs (form A.e B.e), abs_nonneg (form A.e B.e)])] at hgap
    linarith
  have hγ' : κ ^ 2 ≤ 1 - form B.e A.e ^ 2 := by rwa [form_comm]
  refine ⟨hlt, fun s' t' h' => ?_, fun h0 => ?_⟩
  · rw [A'.act_strip_line] at h'
    have k1 := A.abs_sub_le_of_meet B hε1 hκ.le hγ hσ hσ' h' h
    have k2 := B.abs_sub_le_of_meet A hε1 hκ.le hγ' hσ' hσ h'.symm h.symm
    change κ * |A'.ℓ| * _ ≤ _ at k2
    have : |s' - s| ≤ 0 ∧ |t' - t| ≤ 0 := by
      constructor <;> nlinarith [abs_nonneg (s' - s), abs_nonneg (t' - t)]
    exact ⟨sub_eq_zero.1 (abs_nonpos_iff.1 this.1), sub_eq_zero.1 (abs_nonpos_iff.1 this.2)⟩
  · have hσ'0 : σ' = fun _ => 0 := funext h0
    subst hσ'0
    rw [← deriv_proj_act (M := A'.strip.line fun _ => 0) (fun u => A'.strip.mem_disc _) g t]
    simp only [fun u => A'.act_strip_line g (fun _ => 0) u]
    refine cross_deriv_proj_comp_ne_zero ((A.strip.contDiff_line hσ.contDiff).differentiable
      (by simp) s) ((B.strip.contDiff_line contDiff_const).differentiable (by simp) t)
      (A.strip.mem_disc _) h (B.strip.deriv_line_ne_zero contDiff_const t)
      (F := fun z => (B.strip.coord z).2)
      ((B.strip.contDiffAt_coord _ (A.strip.mem_disc _)).snd.differentiableAt (by simp)) ?_ ?_
    · have e : (fun u => (B.strip.coord (A.strip.line σ u)).2) =
          fun u => -form (A.point (u, σ u)) B.e := funext fun u => by
        rw [Strip.line, strip_toFun,
          B.strip_coord_pr (A.timelike_point _) (A.form_point_point _)]
      rw [e]
      exact A.deriv_form_point_ne_zero B hε1 hγ (by linarith) hσ h
    · show deriv (fun u => (B.strip.coord (B.strip.line (fun _ => 0) u)).2) t = 0
      simp only [Strip.coord_line, deriv_const]

/-- A straight translate over the same axis meets a graph where the function vanishes, and
transversely where it vanishes with a slope. -/
theorem line_meet_of_fix {g : FreeGroup (Fin 2)} (hg : boost g A'.e = A.e ∨ boost g A'.e = -A.e)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {s t : ℝ}
    (h : A.strip.line σ s = act g (A'.strip.line (fun _ => 0) t)) :
    σ s = 0 ∧ (deriv σ s ≠ 0 → cross (deriv (fun u => proj (A.strip.line σ u)) s)
      (deriv (fun u => proj (A'.strip.line (fun _ => 0) u)) t) ≠ 0) := by
  rw [A'.act_strip_line] at h
  set B := A'.conj g
  obtain ⟨τ, hτ, hBe⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ B.e = τ • A.e := by
    rcases hg with hg | hg
    · exact ⟨1, one_ne_zero, by simpa [B, conj] using hg⟩
    · exact ⟨-1, by norm_num, by simpa [B, conj] using hg⟩
  have hF : ∀ u, (B.strip.coord (A.strip.line σ u)).2 = τ * σ u := fun u => by
    rw [Strip.line, strip_toFun, B.strip_coord_pr (A.timelike_point _) (A.form_point_point _),
      hBe, form_smul_right, (A.form_point _).1]
    ring
  have h0 : σ s = 0 := by
    have e := hF s
    rw [h, B.strip.coord_line] at e
    simpa [hτ] using e.symm
  refine ⟨h0, fun hd => ?_⟩
  rw [← deriv_proj_act (M := A'.strip.line fun _ => 0) (fun u => A'.strip.mem_disc _) g t]
  simp only [fun u => A'.act_strip_line g (fun _ => 0) u]
  refine cross_deriv_proj_comp_ne_zero ((A.strip.contDiff_line hσ).differentiable
    (by simp) s) ((B.strip.contDiff_line contDiff_const).differentiable (by simp) t)
    (A.strip.mem_disc _) h (B.strip.deriv_line_ne_zero contDiff_const t)
    (F := fun z => (B.strip.coord z).2)
    ((B.strip.contDiffAt_coord _ (A.strip.mem_disc _)).snd.differentiableAt (by simp)) ?_ ?_
  · simp only [hF, deriv_const_mul_field']
    exact mul_ne_zero hτ hd
  · show deriv (fun u => (B.strip.coord (B.strip.line (fun _ => 0) u)).2) t = 0
    simp only [Strip.coord_line, deriv_const]

/-- Small graphs over the axis of a primitive element are tight. -/
theorem exists_isTightLine (hW : IsPrimitive W) :
    ∃ ε₀ > 0, ∀ σ, IsSmall σ ε₀ → IsTightLine W (A.strip.line σ) := by
  obtain ⟨ε₀, hε, -, h⟩ := A.exists_threshold A
  refine ⟨ε₀, hε, fun σ hσ => ⟨A.strip.isEquivariantCurve_line hσ.contDiff.continuous hσ.periodic,
    A.strip.line_injective σ, fun g hg s t e => ?_⟩⟩
  have hne : ¬(boost g A.e = A.e ∨ boost g A.e = -A.e) := fun hfix => by
    obtain ⟨n, hn⟩ := A.eq_zpow_of_fix hW hfix
    exact hg n hn
  obtain ⟨hlink, huniq, -⟩ := h σ σ hσ hσ g hne s t e
  exact ⟨huniq, fun L' hL' => exists_meet A (A.conj g) hL' (hL'.translate g) hlink⟩

end Axis

end BorderedFloer.CurvePosition
