/-
The sides of the square annulus and of the square cylinder are smooth immersions.
-/
import Canon.Lemmas.Knot.TrivalentGraph.Immersed
import Canon.Models.SquareCylinder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Square annuli and square cylinders are piecewise immersed

The sweep of the square loop `SquareLoop.sweep` is a smooth immersion on each quarter turn
between two corners, and the square cylinder `SquareCylinder.cyl` is affine on each of its sides.
-/

open Set Function Real
open scoped ContDiff

namespace Knot.KTG

/-- A quarter turn: rotation of the plane by `k π / 2`. -/
noncomputable def quarterTurn (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos (k * π / 2) * p.1 - sin (k * π / 2) * p.2, sin (k * π / 2) * p.1 + cos (k * π / 2) * p.2)

/-- The sup norm is invariant under quarter turns. -/
theorem norm_quarterTurn (k : ℤ) (p : ℝ × ℝ) : ‖quarterTurn k p‖ = ‖p‖ := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have e : ((m + m : ℤ) : ℝ) * π / 2 = m * π := by push_cast; ring
    have hs := sin_int_mul_pi m
    have hc : |cos ((m : ℝ) * π)| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
      have := sin_sq_add_cos_sq ((m : ℝ) * π)
      rw [hs] at this
      linarith
    rw [quarterTurn, e, hs]
    simp [Prod.norm_def, hc]
  · have e : ((2 * m + 1 : ℤ) : ℝ) * π / 2 = m * π + π / 2 := by push_cast; ring
    have hs := sin_int_mul_pi m
    have hc : |cos ((m : ℝ) * π)| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
      have := sin_sq_add_cos_sq ((m : ℝ) * π)
      rw [hs] at this
      linarith
    rw [quarterTurn, e, sin_add, cos_add, sin_pi_div_two, cos_pi_div_two, hs]
    simp [Prod.norm_def, hc, max_comm]

/-- Between two corners the square loop is `(1, tan a)` turned by quarter turns. -/
theorem sq_eq_quarterTurn (k : ℤ) {t : ℝ} (ht : |2 * π * t - k * π / 2| ≤ π / 4) :
    SquareLoop.sq t = quarterTurn k (1, tan (2 * π * t - k * π / 2)) := by
  set a := 2 * π * t - k * π / 2 with ha
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have hπ := pi_pos
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsa : |sin a| ≤ cos a := by
    have h4 : √2 / 2 ≤ cos a := by
      rw [← cos_pi_div_four, ← cos_abs a]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ht
    have h5 : |sin a| ≤ √2 / 2 := by
      rw [abs_le, ← sin_pi_div_four, ← sin_neg]
      exact ⟨sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1,
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2⟩
    exact h5.trans h4
  have hcirc : SquareLoop.circ t = quarterTurn k (cos a, sin a) := by
    have : 2 * π * t = k * π / 2 + a := by rw [ha]; ring
    simp only [SquareLoop.circ, quarterTurn, this, cos_add, sin_add]
  rw [SquareLoop.sq, hcirc, norm_quarterTurn, Prod.norm_def, norm_eq_abs, norm_eq_abs,
    abs_of_pos hc, max_eq_left hsa]
  ext <;> simp only [quarterTurn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, tan_eq_sin_div_cos] <;>
    field_simp

/-- The sweep of the square loop is piecewise immersed on the strip of width `2`. -/
theorem isPiecewiseImmersed_sweep (c : ℝ × ℝ) {m w : ℝ} (hw : 0 < w) (hm : w < m) :
    IsPiecewiseImmersed (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
      fun q => SquareLoop.sweep c m w (q.1, q.2) := by
  refine IsPiecewiseImmersed.of_strips (-(1 / 8)) (δ := 1 / 4) (by norm_num) fun k => ?_
  refine ⟨fun q => c + (m + w * q.2) • quarterTurn k (1, tan (2 * π * q.1 - k * π / 2)), ?_⟩
  rintro ⟨t, s, hs⟩ ⟨ht1, ht2⟩
  have hπ := pi_pos
  have ha : |2 * π * t - k * π / 2| ≤ π / 4 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hc : cos (2 * π * t - k * π / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 ha).1], by linarith [(abs_le.1 ha).2]⟩).ne'
  have hr : 0 < m + w * s := by nlinarith [hs.1]
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      c + (m + w * q.2) • quarterTurn k (1, tan (2 * π * q.1 - k * π / 2))) (t, s) := by
    have hlin : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 2 * π * q.1 - k * π / 2) (t, s) := by fun_prop
    have : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => tan (2 * π * q.1 - k * π / 2)) (t, s) :=
      ContDiffAt.comp (g := tan) (f := fun q : ℝ × ℝ => 2 * π * q.1 - k * π / 2) _
        (contDiffAt_tan.2 hc) hlin
    unfold quarterTurn
    fun_prop
  refine ⟨?_, hd, ?_⟩
  · show c + (m + w * s) • quarterTurn k (1, tan (2 * π * t - k * π / 2)) = SquareLoop.sweep c m w _
    rw [← sq_eq_quarterTurn k ha]
    rfl
  -- turn back, then read `s` from the first coordinate and `t` from the slope
  let X : ℝ × ℝ → ℝ := fun z => cos (k * π / 2) * (z - c).1 + sin (k * π / 2) * (z - c).2
  let Z : ℝ × ℝ → ℝ := fun z => -sin (k * π / 2) * (z - c).1 + cos (k * π / 2) * (z - c).2
  refine injective_fderiv_of_leftInverse
    (g := fun z => ((arctan (Z z / X z) + k * π / 2) / (2 * π), (X z - m) / w)) ?_
    (hd.differentiableAt (by simp)) ?_
  · have hX : X (c + (m + w * s) • quarterTurn k (1, tan (2 * π * t - k * π / 2))) = m + w * s := by
      simp only [X, quarterTurn, add_sub_cancel_left, Prod.smul_mk, smul_eq_mul]
      linear_combination (m + w * s) * cos_sq_add_sin_sq ((k : ℝ) * π / 2)
    have hXd : Differentiable ℝ X := by fun_prop
    have hZd : Differentiable ℝ Z := by fun_prop
    have : DifferentiableAt ℝ (fun z => Z z / X z)
        (c + (m + w * s) • quarterTurn k (1, tan (2 * π * t - k * π / 2))) :=
      (hZd _).fun_mul ((hXd _).fun_inv (hX.trans_ne hr.ne'))
    simp only [div_eq_mul_inv] at this ⊢
    exact ((this.arctan.add_const _).mul_const _).prodMk (((hXd _).sub_const m).mul_const _)
  · have hopen : ∀ᶠ q : ℝ × ℝ in nhds (t, s), 0 < m + w * q.2 ∧
        2 * π * q.1 - k * π / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
      ((isOpen_lt continuous_const
          (show Continuous fun q : ℝ × ℝ => m + w * q.2 by fun_prop)).inter
        (isOpen_Ioo.preimage
          (show Continuous fun q : ℝ × ℝ => 2 * π * q.1 - k * π / 2 by fun_prop))).mem_nhds
        ⟨hr, ⟨show -(π / 2) < 2 * π * t - k * π / 2 by linarith [(abs_le.1 ha).1],
          show 2 * π * t - k * π / 2 < π / 2 by linarith [(abs_le.1 ha).2]⟩⟩
    filter_upwards [hopen] with q ⟨hq, hq'⟩
    have hX : X (c + (m + w * q.2) • quarterTurn k (1, tan (2 * π * q.1 - k * π / 2))) =
        m + w * q.2 := by
      simp only [X, quarterTurn, add_sub_cancel_left, Prod.smul_mk, smul_eq_mul]
      linear_combination (m + w * q.2) * cos_sq_add_sin_sq ((k : ℝ) * π / 2)
    have hZ : Z (c + (m + w * q.2) • quarterTurn k (1, tan (2 * π * q.1 - k * π / 2))) =
        (m + w * q.2) * tan (2 * π * q.1 - k * π / 2) := by
      simp only [Z, quarterTurn, add_sub_cancel_left, Prod.smul_mk, smul_eq_mul]
      linear_combination
        (m + w * q.2) * tan (2 * π * q.1 - k * π / 2) * cos_sq_add_sin_sq ((k : ℝ) * π / 2)
    rw [hX, hZ, mul_div_cancel_left₀ _ hq.ne', arctan_tan hq'.1 hq'.2]
    ext <;> field_simp <;> ring

/-- The square loop of period `8` is affine, with nonzero slope, between two corners. -/
theorem exists_Q_eq_affine (k : ℤ) :
    ∃ u v : ℝ × ℝ, v ≠ 0 ∧
      ∀ θ ∈ Icc (-1 / 2 + k * 2 : ℝ) (-1 / 2 + (k + 1) * 2), SquareCylinder.Q θ = u + θ • v := by
  obtain ⟨n, r, hr, rfl⟩ : ∃ (n : ℤ) (r : ℤ), (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) ∧ k = 4 * n + r :=
    ⟨k / 4, k % 4, by omega, (Int.mul_ediv_add_emod k 4).symm⟩
  have key : ∀ u v : ℝ × ℝ, v ≠ 0 →
      (∀ θ ∈ Icc (-1 / 2 + r * 2 : ℝ) (-1 / 2 + (r + 1) * 2), SquareCylinder.Q θ = u + θ • v) →
      ∃ u v : ℝ × ℝ, v ≠ 0 ∧ ∀ θ ∈ Icc (-1 / 2 + (4 * n + r : ℤ) * 2 : ℝ)
        (-1 / 2 + ((4 * n + r : ℤ) + 1) * 2), SquareCylinder.Q θ = u + θ • v := by
    intro u v hv h
    refine ⟨u - ((n : ℝ) * 8) • v, v, hv, fun θ hθ => ?_⟩
    push_cast at hθ
    rw [← SquareCylinder.Q_periodic.sub_int_mul_eq n (x := θ),
      h (θ - n * 8) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, sub_smul]
    abel
  rcases hr with rfl | rfl | rfl | rfl
  · refine key (-(1 / 2), 1) (1, 0) (by simp) fun θ hθ => ?_
    norm_num at hθ
    rw [SquareCylinder.Q_top (by linarith) (by linarith)]
    simp; ring
  · refine key (1, 5 / 2) (0, -1) (by simp) fun θ hθ => ?_
    norm_num at hθ
    rw [SquareCylinder.Q_right (by linarith) (by linarith)]
    simp; ring
  · refine key (9 / 2, -1) (-1, 0) (by simp) fun θ hθ => ?_
    norm_num at hθ
    rw [SquareCylinder.Q_bottom (by linarith) (by linarith)]
    simp; ring
  · refine key (-1, -(13 / 2)) (0, 1) (by simp) fun θ hθ => ?_
    norm_num at hθ
    rw [SquareCylinder.Q_left (by linarith) (by linarith)]
    simp; ring

/-- The square cylinder, read in affine coordinates of the plane, is piecewise immersed: a band
round the cylinder over `(x₀ + a s, θ₀ + b t)`, with `a` and `b` not zero. -/
theorem isPiecewiseImmersed_cyl {Y : Type*} (φ : Y → ℝ × ℝ) (x₀ θ₀ : ℝ) {a b : ℝ} (ha : a ≠ 0)
    (hb : 0 < b) :
    IsPiecewiseImmersed φ
      fun y => SquareCylinder.cyl (x₀ + a * (φ y).2) (θ₀ + b * (φ y).1) 1 := by
  refine IsPiecewiseImmersed.of_strips ((-1 / 2 - θ₀) / b) (δ := 2 / b) (by positivity) fun k => ?_
  obtain ⟨u, v, hv, hQ⟩ := exists_Q_eq_affine k
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (((x₀ + a * q.2, 1 / 2 + (u + (θ₀ + b * q.1) • v).1), -1 + (u + (θ₀ + b * q.1) • v).2) :
        (ℝ × ℝ) × ℝ) := by fun_prop
  refine ⟨_, fun y hy => ⟨?_, hd.contDiffAt, ?_⟩⟩
  · have : θ₀ + b * (φ y).1 ∈ Icc (-1 / 2 + k * 2 : ℝ) (-1 / 2 + (k + 1) * 2) := by
      obtain ⟨h1, h2⟩ := hy
      have e : ∀ j : ℝ, b * ((-1 / 2 - θ₀) / b + j * (2 / b)) = -1 / 2 - θ₀ + j * 2 := fun j => by
        field_simp
      constructor
      · have := mul_le_mul_of_nonneg_left h1 hb.le
        rw [e] at this
        linarith
      · have := mul_le_mul_of_nonneg_left h2 hb.le
        rw [e] at this
        linarith
    simp only [SquareCylinder.cyl, hQ _ this, one_mul]
  · refine injective_fderiv_of_leftInverse
      (g := fun z : (ℝ × ℝ) × ℝ => (((((z.1.2 - 1 / 2) - u.1) * v.1 + ((z.2 + 1) - u.2) * v.2) /
        (v.1 ^ 2 + v.2 ^ 2) - θ₀) / b, (z.1.1 - x₀) / a))
      (by fun_prop) (hd.differentiable (by simp) _) (.of_forall fun q => ?_)
    have hv2 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := fun h => hv <| by
      have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext h1 h2
    ext <;> simp <;> field_simp; ring

end Knot.KTG
