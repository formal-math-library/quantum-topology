import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Dichotomy

namespace SmillieAffine

open Set

/-- The imaginary part of a quotient `a / b` is the cross product `cross b a` over `|b|²`. -/
theorem im_div_eq_cross (a b : ℂ) : (a / b).im = cross b a / Complex.normSq b := by
  rw [Complex.div_im, cross]
  ring

/-- A positive cross product `cross b a` puts `a / b` in the open upper half plane. -/
theorem im_div_pos_of_cross {a b : ℂ} (h : 0 < cross b a) : 0 < (a / b).im := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp [cross] at h
  rw [im_div_eq_cross]
  exact div_pos h (Complex.normSq_pos.2 hb)

/-- A quotient in the open upper half plane has a non-zero denominator. -/
theorem den_ne_zero_of_im_pos {a b : ℂ} (h : 0 < (a / b).im) : b ≠ 0 := by
  rintro rfl
  simp at h

/-- A number in the open upper half plane is not zero. -/
theorem ne_zero_of_im_pos {w : ℂ} (h : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  simp at h

/-- In the open upper half plane the argument lies strictly between `0` and `π`. -/
theorem arg_mem_Ioo_of_im_pos {w : ℂ} (h : 0 < w.im) : Complex.arg w ∈ Ioo 0 Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  intro e
  have := (Complex.arg_eq_zero_iff.1 e.symm).2
  linarith

/-- The reading in `(0, 2π]` fixes a number of that interval. -/
theorem toIocMod_two_pi_of_mem {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 2 * Real.pi) :
    toIocMod Real.two_pi_pos 0 x = x := by
  rw [toIocMod_eq_iff]
  exact ⟨⟨h0, by simpa using h1⟩, 0, by simp⟩

/-- The argument of a number in the open upper half plane, read in `(0, 2π]`, is itself. -/
theorem toIocMod_arg_of_im_pos {w : ℂ} (h : 0 < w.im) :
    toIocMod Real.two_pi_pos 0 (Complex.arg w) = Complex.arg w := by
  obtain ⟨h0, h1⟩ := arg_mem_Ioo_of_im_pos h
  exact toIocMod_two_pi_of_mem h0 (by linarith [Real.pi_pos])

/-- For two factors in the open upper half plane, the argument of the product read in `(0, 2π]`
is the sum of their arguments. -/
theorem toIocMod_arg_mul {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    toIocMod Real.two_pi_pos 0 (Complex.arg (x * y)) = Complex.arg x + Complex.arg y := by
  obtain ⟨a0, a1⟩ := arg_mem_Ioo_of_im_pos hx
  obtain ⟨b0, b1⟩ := arg_mem_Ioo_of_im_pos hy
  have e := Complex.arg_mul_coe_angle (ne_zero_of_im_pos hx) (ne_zero_of_im_pos hy)
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  rw [toIocMod_eq_iff]
  refine ⟨⟨by linarith, by linarith⟩, k, ?_⟩
  rw [zsmul_eq_mul]
  linear_combination hk

/-- Three numbers in the open upper half plane with product `-1` have arguments summing to `π`:
the corners of a counterclockwise triangle. -/
theorem arg_add_arg_add_arg {x y z : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (hz : 0 < z.im)
    (h : x * y * z = -1) : Complex.arg x + Complex.arg y + Complex.arg z = Real.pi := by
  obtain ⟨a0, a1⟩ := arg_mem_Ioo_of_im_pos hx
  obtain ⟨b0, b1⟩ := arg_mem_Ioo_of_im_pos hy
  obtain ⟨c0, c1⟩ := arg_mem_Ioo_of_im_pos hz
  have hx0 := ne_zero_of_im_pos hx
  have hy0 := ne_zero_of_im_pos hy
  have e := Complex.arg_mul_coe_angle (mul_ne_zero hx0 hy0) (ne_zero_of_im_pos hz)
  rw [h, Complex.arg_neg_one, Complex.arg_mul_coe_angle hx0 hy0, ← Real.Angle.coe_add,
    ← Real.Angle.coe_add, eq_comm, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  have hpi := Real.pi_pos
  have lo : (-1 : ℝ) < 2 * k := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hpi.le
    linarith
  have up : (2 : ℝ) * k < 2 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hpi.le
    linarith
  have lo' : (-1 : ℤ) < 2 * k := by exact_mod_cast lo
  have up' : 2 * k < (2 : ℤ) := by exact_mod_cast up
  have k0 : k = 0 := by omega
  rw [k0] at hk
  push_cast at hk
  linarith

variable {v : Fin 4 → ℂ}

/-- The signed area is the sum of the orientations of the triangles `v 0 v 1 v 2` and
`v 0 v 2 v 3`. -/
theorem signedArea_eq_cross_add :
    signedArea v = cross (v 1 - v 0) (v 2 - v 0) + cross (v 2 - v 0) (v 3 - v 0) := by
  have f1 : (0 : Fin 4) + 1 = 1 := rfl
  have f2 : (1 : Fin 4) + 1 = 2 := rfl
  have f3 : (2 : Fin 4) + 1 = 3 := rfl
  have f4 : (3 : Fin 4) + 1 = 0 := rfl
  simp only [signedArea, Fin.sum_univ_four, cross, Complex.sub_re, Complex.sub_im, f1, f2, f3,
    f4]
  ring

/-- The interior angle at `v 0`, spelled out. -/
theorem angleAt_zero :
    angleAt v 0 = toIocMod Real.two_pi_pos 0 (Complex.arg ((v 3 - v 0) / (v 1 - v 0))) := rfl

/-- The interior angle at `v 1`, spelled out. -/
theorem angleAt_one :
    angleAt v 1 = toIocMod Real.two_pi_pos 0 (Complex.arg ((v 0 - v 1) / (v 2 - v 1))) := rfl

/-- The interior angle at `v 2`, spelled out. -/
theorem angleAt_two :
    angleAt v 2 = toIocMod Real.two_pi_pos 0 (Complex.arg ((v 1 - v 2) / (v 3 - v 2))) := rfl

/-- The interior angle at `v 3`, spelled out. -/
theorem angleAt_three :
    angleAt v 3 = toIocMod Real.two_pi_pos 0 (Complex.arg ((v 2 - v 3) / (v 0 - v 3))) := rfl

/-- (G5b) when the diagonal `[v 0, v 2]` separates and the signed area is positive: the angle
sums of the two counterclockwise triangles add up. -/
theorem angleSum_of_diagSep (h : DiagSep v 0) (ha : 0 < signedArea v) : AngleSum v := by
  have hA' : cross (v 2 - v 0) (v 1 - v 0) = -cross (v 1 - v 0) (v 2 - v 0) := by
    simp only [cross]
    ring
  have hAB : 0 < cross (v 1 - v 0) (v 2 - v 0) * cross (v 2 - v 0) (v 3 - v 0) := by
    have h' : cross (v 2 - v 0) (v 1 - v 0) * cross (v 2 - v 0) (v 3 - v 0) < 0 := h
    rw [hA'] at h'
    linarith
  rw [signedArea_eq_cross_add] at ha
  have hA : 0 < cross (v 1 - v 0) (v 2 - v 0) := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have hB : 0 < cross (v 2 - v 0) (v 3 - v 0) := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have c1 : cross (v 2 - v 1) (v 0 - v 1) = cross (v 1 - v 0) (v 2 - v 0) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  have c21 : cross (v 0 - v 2) (v 1 - v 2) = cross (v 1 - v 0) (v 2 - v 0) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  have c23 : cross (v 3 - v 2) (v 0 - v 2) = cross (v 2 - v 0) (v 3 - v 0) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  have c3 : cross (v 0 - v 3) (v 2 - v 3) = cross (v 2 - v 0) (v 3 - v 0) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  have p01 := im_div_pos_of_cross hA
  have p03 := im_div_pos_of_cross hB
  have p1 := im_div_pos_of_cross (c1 ▸ hA)
  have p21 := im_div_pos_of_cross (c21 ▸ hA)
  have p23 := im_div_pos_of_cross (c23 ▸ hB)
  have p3 := im_div_pos_of_cross (c3 ▸ hB)
  have n10 := sub_ne_zero.1 (den_ne_zero_of_im_pos p01)
  have n20 := sub_ne_zero.1 (den_ne_zero_of_im_pos p03)
  have n12 := sub_ne_zero.1 (den_ne_zero_of_im_pos p1)
  have n32 := sub_ne_zero.1 (den_ne_zero_of_im_pos p23)
  have n03 := sub_ne_zero.1 (den_ne_zero_of_im_pos p3)
  have n02 : v 0 - v 2 ≠ 0 := sub_ne_zero.2 (fun e => n20 e.symm)
  have e0 : (v 3 - v 0) / (v 1 - v 0) =
      (v 2 - v 0) / (v 1 - v 0) * ((v 3 - v 0) / (v 2 - v 0)) := by
    have := sub_ne_zero.2 n10
    have := sub_ne_zero.2 n20
    field_simp
  have e2 : (v 1 - v 2) / (v 3 - v 2) =
      (v 1 - v 2) / (v 0 - v 2) * ((v 0 - v 2) / (v 3 - v 2)) := by
    have := sub_ne_zero.2 n32
    field_simp
  have t1 : (v 2 - v 0) / (v 1 - v 0) * ((v 0 - v 1) / (v 2 - v 1)) * ((v 1 - v 2) / (v 0 - v 2))
      = -1 := by
    have := sub_ne_zero.2 n10
    have := sub_ne_zero.2 n12
    field_simp
    ring
  have t2 : (v 3 - v 0) / (v 2 - v 0) * ((v 0 - v 2) / (v 3 - v 2)) * ((v 2 - v 3) / (v 0 - v 3))
      = -1 := by
    have := sub_ne_zero.2 n20
    have := sub_ne_zero.2 n32
    have := sub_ne_zero.2 n03
    field_simp
    ring
  have s1 := arg_add_arg_add_arg p01 p1 p21 t1
  have s2 := arg_add_arg_add_arg p03 p23 p3 t2
  show ∑ k : Fin 4, angleAt v k = 2 * Real.pi
  rw [Fin.sum_univ_four, angleAt_zero, angleAt_one, angleAt_two, angleAt_three, e0, e2,
    toIocMod_arg_mul p01 p03, toIocMod_arg_mul p21 p23, toIocMod_arg_of_im_pos p1,
    toIocMod_arg_of_im_pos p3]
  linarith

/-- Started at `v 1`, the diagonal `[v 1, v 3]` is the first diagonal. -/
theorem diagSep_rot (h : DiagSep v 1) : DiagSep (rot v) 0 := h

/-- Starting the vertex list at `v 1` keeps the signed area. -/
theorem signedArea_rot : signedArea (rot v) = signedArea v := by
  simp only [signedArea, rot, Fin.sum_univ_four]
  have e1 : (0 : Fin 4) + 1 + 1 = 2 := rfl
  have e2 : (1 : Fin 4) + 1 + 1 = 3 := rfl
  have e3 : (2 : Fin 4) + 1 + 1 = 0 := rfl
  have e4 : (3 : Fin 4) + 1 + 1 = 1 := rfl
  have f1 : (0 : Fin 4) + 1 = 1 := rfl
  have f2 : (1 : Fin 4) + 1 = 2 := rfl
  have f3 : (2 : Fin 4) + 1 = 3 := rfl
  have f4 : (3 : Fin 4) + 1 = 0 := rfl
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  ring

/-- The angle of the rotated list at `k` is the angle of `v` at `k + 1`. -/
theorem angleAt_rot (k : Fin 4) : angleAt (rot v) k = angleAt v (k + 1) := by
  simp only [angleAt, rot, sub_add_cancel, add_sub_cancel_right]

/-- (G5b) for the rotated list gives (G5b) for `v`. -/
theorem angleSum_of_rot (h : AngleSum (rot v)) : AngleSum v := by
  have e : ∑ k : Fin 4, angleAt (rot v) k = ∑ k : Fin 4, angleAt v k := by
    simp only [angleAt_rot]
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin 4)) _ _ (fun _ => rfl)
  show ∑ k : Fin 4, angleAt v k = 2 * Real.pi
  rw [← e]
  exact h

/-- (G5b) The interior angles of a simple counterclockwise quadrilateral sum to `2π`. -/
theorem angleSum (hv : IsSimpleQuadrilateral v) (ha : 0 < signedArea v) : AngleSum v := by
  rcases dichotomy hv with h | h
  · exact angleSum_of_diagSep h ha
  · have ha' : 0 < signedArea (rot v) := by
      rw [signedArea_rot]
      exact ha
    exact angleSum_of_rot (angleSum_of_diagSep (diagSep_rot h) ha')

end SmillieAffine
