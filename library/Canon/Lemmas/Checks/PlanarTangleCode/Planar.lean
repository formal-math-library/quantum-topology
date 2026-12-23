/-
The code of the plane diagram of a tangle is planar, whatever the numbers of its end points.
-/
import Canon.Lemmas.Tangle.BendFamily
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.PresentsEven

/-!
# Codes of plane diagrams of tangles are planar

The code read off the plane diagram of a tangle is planar.  The library has this for tangles with
evenly many end points on each face.  In general the strip is bent by an exponential map, which
brings all end points to the bottom line; there are evenly many in all.

## Main result

* `Checks.PlanarTangleCode.isPlanar_of_presents`: a raw code that presents a tangle is planar.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.PlanarTangleCode

/-- The bend of a strip of height `h`: the exponential map carries it to a half disc about the
point `(2, 0)`, the bottom line to the left half of the diameter and the top line to the right
half. -/
noncomputable def bend (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 - Real.exp (-(Real.pi / h * p.1)) * Real.cos (Real.pi / h * p.2),
    Real.exp (-(Real.pi / h * p.1)) * Real.sin (Real.pi / h * p.2))

/-- The bend is smooth. -/
theorem contDiff_bend (h : ℝ) : ContDiff ℝ ∞ (bend h) := by
  unfold bend
  fun_prop

/-- The bend has positive Jacobian determinant. -/
theorem det2_fderiv_bend {h : ℝ} (hh : 0 < h) (p : ℝ × ℝ) :
    0 < det2 (fderiv ℝ (bend h) p (1, 0)) (fderiv ℝ (bend h) p (0, 1)) := by
  have hd := ((contDiff_bend h).differentiable (by simp)).differentiableAt (x := p).hasFDerivAt
  have hx : HasDerivAt (fun x => bend h (x, p.2)) (fderiv ℝ (bend h) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x => (x, p.2)) p.1 hd
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hz : HasDerivAt (fun z => bend h (p.1, z)) (fderiv ℝ (bend h) p (0, 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt (f := fun z => (p.1, z)) p.2 hd
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hc : 0 < Real.pi / h := div_pos Real.pi_pos hh
  have ex := ((hasDerivAt_id p.1).const_mul (Real.pi / h)).neg.exp
  have hx' := ((ex.mul_const (Real.cos (Real.pi / h * p.2))).const_sub 2).prodMk
    (ex.mul_const (Real.sin (Real.pi / h * p.2)))
  have ez := (hasDerivAt_id p.2).const_mul (Real.pi / h)
  have hz' := ((ez.cos.const_mul (Real.exp (-(Real.pi / h * p.1)))).const_sub 2).prodMk
    (ez.sin.const_mul (Real.exp (-(Real.pi / h * p.1))))
  rw [hx.unique hx', hz.unique hz']
  have he := Real.exp_pos (-(Real.pi / h * p.1))
  have hs := Real.sin_sq_add_cos_sq (Real.pi / h * p.2)
  have e : det2 (-(Real.exp (-(Real.pi / h * p.1)) * -(Real.pi / h * 1) *
        Real.cos (Real.pi / h * p.2)),
      Real.exp (-(Real.pi / h * p.1)) * -(Real.pi / h * 1) * Real.sin (Real.pi / h * p.2))
      (-(Real.exp (-(Real.pi / h * p.1)) * (-Real.sin (Real.pi / h * p.2) * (Real.pi / h * 1))),
        Real.exp (-(Real.pi / h * p.1)) * (Real.cos (Real.pi / h * p.2) * (Real.pi / h * 1))) =
      (Real.pi / h * Real.exp (-(Real.pi / h * p.1))) ^ 2 := by
    simp only [det2]
    linear_combination (Real.pi / h * Real.exp (-(Real.pi / h * p.1))) ^ 2 * hs
  exact e ▸ by positivity

/-- The angle of a point of the strip lies between the angles `0` and `π`. -/
theorem angle_mem {h z : ℝ} (hh : 0 < h) (hz : z ∈ Icc 0 h) : Real.pi / h * z ∈ Icc 0 Real.pi := by
  have h1 : Real.pi / h * h = Real.pi := div_mul_cancel₀ _ hh.ne'
  have h2 := Real.pi_pos
  exact ⟨mul_nonneg (div_nonneg h2.le hh.le) hz.1,
    (mul_le_mul_of_nonneg_left hz.2 (div_nonneg h2.le hh.le)).trans_eq h1⟩

/-- The bend is injective on the strip. -/
theorem injOn_bend {h : ℝ} (hh : 0 < h) (s : Set ℝ) : InjOn (bend h) (s ×ˢ Icc 0 h) := by
  rintro ⟨x, z⟩ ⟨-, hz⟩ ⟨x', z'⟩ ⟨-, hz'⟩ e
  have hc : 0 < Real.pi / h := div_pos Real.pi_pos hh
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only at e1 e2
  have hr := Real.exp_pos (-(Real.pi / h * x))
  have hr' := Real.exp_pos (-(Real.pi / h * x'))
  have hs := Real.sin_sq_add_cos_sq (Real.pi / h * z)
  have hs' := Real.sin_sq_add_cos_sq (Real.pi / h * z')
  have e3 : Real.exp (-(Real.pi / h * x)) * Real.cos (Real.pi / h * z) =
      Real.exp (-(Real.pi / h * x')) * Real.cos (Real.pi / h * z') := by linarith
  have hsq : Real.exp (-(Real.pi / h * x)) ^ 2 = Real.exp (-(Real.pi / h * x')) ^ 2 := by
    have h1 := congrArg (fun r : ℝ => r ^ 2) e3
    have h2 := congrArg (fun r : ℝ => r ^ 2) e2
    linear_combination h1 + h2 - Real.exp (-(Real.pi / h * x)) ^ 2 * hs +
      Real.exp (-(Real.pi / h * x')) ^ 2 * hs'
  have hre := (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 hsq
  have hx : x = x' := mul_left_cancel₀ hc.ne' (neg_inj.1 (Real.exp_injective hre))
  rw [hre] at e3
  have hcos := mul_left_cancel₀ hr'.ne' e3
  exact Prod.ext hx (mul_left_cancel₀ hc.ne'
    (Real.injOn_cos (angle_mem hh hz) (angle_mem hh hz') hcos))

/-- The points of the bottom line are bent to the left half of the diameter. -/
theorem bend_bot (h x : ℝ) : bend h (x, 0) = (2 - Real.exp (-(Real.pi / h * x)), 0) := by
  simp [bend]

/-- The points of the top line are bent to the right half of the diameter. -/
theorem bend_top {h : ℝ} (hh : 0 < h) (x : ℝ) :
    bend h (x, h) = (2 + Real.exp (-(Real.pi / h * x)), 0) := by
  have h1 : Real.pi / h * h = Real.pi := div_mul_cancel₀ _ hh.ne'
  simp [bend, h1]

/-- **The code of the plane diagram of a tangle is planar**, whatever the numbers of end points on
the two faces. -/
theorem isPlanar_of_presents {a b k l : ℕ} {P : RawPD a b} {o : P.Orientation} {T : TangleB k l}
    (hP : P.Presents o T) : P.IsPlanar := by
  have hh := T.height_pos
  have hc : 0 < Real.pi / T.height := div_pos Real.pi_pos hh
  have hexp : ∀ x ∈ Ioo 0 T.width, Real.exp (-(Real.pi / T.height * x)) < 1 := fun x hx =>
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hc hx.1))
  have heven : ∃ n, a + b = 2 * n := by
    have h1 := (card_ends_eq_length_words T).1
    have h2 := (card_ends_eq_length_words T).2
    have h3 := T.length_topWord_add_length_botWord
    have h4 := hP.card_ends
    exact ⟨k, by omega⟩
  obtain ⟨n, hn⟩ := heven
  have hopen : ∀ p ∈ Ioo 0 T.width ×ˢ Ioo 0 T.height,
      bend T.height p ∈ Ioo 0 4 ×ˢ Ioo 0 2 := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have h1 := Real.exp_pos (-(Real.pi / T.height * x))
    have h2 := hexp x hx
    have h3 := Real.neg_one_le_cos (Real.pi / T.height * z)
    have h4 := Real.cos_le_one (Real.pi / T.height * z)
    have h5 := Real.sin_le_one (Real.pi / T.height * z)
    have h6 : 0 < Real.sin (Real.pi / T.height * z) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hc hz.1)
        ((mul_lt_mul_of_pos_left hz.2 hc).trans_eq (div_mul_cancel₀ _ hh.ne'))
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [bend] <;> nlinarith
  have hend : ∀ x ∈ Ioo 0 T.width, ∀ z, z = 0 ∨ z = T.height →
      (bend T.height (x, z)).1 ∈ Ioo 0 4 ∧
        ((bend T.height (x, z)).2 = 0 ∨ (bend T.height (x, z)).2 = 2) := by
    intro x hx z hz
    have h1 := Real.exp_pos (-(Real.pi / T.height * x))
    have h2 := hexp x hx
    rcases hz with rfl | rfl
    · rw [bend_bot]
      exact ⟨⟨by linarith, by linarith⟩, Or.inl rfl⟩
    · rw [bend_top hh]
      exact ⟨⟨by linarith, by linarith⟩, Or.inl rfl⟩
  have hbent := hP.of_bend hn (bend T.height) (contDiff_bend _) (injOn_bend hh _)
    (fun p _ => det2_fderiv_bend hh p) (fun x _ => by rw [bend_bot])
    (fun x _ => by rw [bend_top hh])
    (fun x _ x' _ hxx => by
      simp only [bend_bot]
      have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hxx hc))
      linarith)
    (fun x _ x' _ hxx => by
      simp only [bend_top hh]
      have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hxx hc))
      linarith)
    (fun x _ x' _ => by
      rw [bend_bot, bend_top hh]
      have h1 := Real.exp_pos (-(Real.pi / T.height * x))
      have h2 := Real.exp_pos (-(Real.pi / T.height * x'))
      show 2 - _ < 2 + _
      linarith)
    (T' := T.planarImage (bend T.height) 4 2 (by norm_num) (by norm_num) (contDiff_bend _)
      (injOn_bend hh _) (fun p _ => (det2_fderiv_bend hh p).ne') hopen hend)
    (fun _ _ => rfl) fun _ _ => rfl
  exact P.isPlanar_of_reindex _ (RawPD.boundaryPos_bendEquiv hn)
    (RawPD.Presents.isPlanar (m := 0) hbent)

end Checks.PlanarTangleCode
