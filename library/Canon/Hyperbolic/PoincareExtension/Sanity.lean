import Canon.Hyperbolic.PoincareExtension
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for the Poincaré extension of Möbius transformations
-/

namespace Hyperbolic.PoincareExtensionSanity

open ComplexConjugate UpperHalfSpace

/-- The matrix `!![a, b; c, d]` of determinant one as an element of `SL(2, ℂ)`. -/
noncomputable def sl2 (a b c d : ℂ) (h : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![a, b; c, d], (Matrix.det_fin_two_of a b c d).trans h⟩

/-- The Poincaré extension of the identity matrix is the identity. -/
theorem poincareExtension_one (p : UpperHalfSpace) : poincareExtension 1 p = p :=
  UpperHalfSpace.ext (HalfSpaceAux.mob_one p.z p.t).1 (HalfSpaceAux.mob_one p.z p.t).2

/-- The Poincaré extension of a product of matrices is the composite of the Poincaré
extensions. -/
theorem poincareExtension_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    poincareExtension (g * h) p = poincareExtension g (poincareExtension h p) :=
  UpperHalfSpace.ext (HalfSpaceAux.mob_mul g h p.z p.t_pos).1
    (HalfSpaceAux.mob_mul g h p.z p.t_pos).2

/-- The Poincaré extension preserves the hyperbolic distance. -/
theorem hyperbolicDist_poincareExtension (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p q : UpperHalfSpace) :
    hyperbolicDist (poincareExtension g p) (poincareExtension g q) = hyperbolicDist p q :=
  HalfSpaceAux.mob_dist (HalfSpaceAux.det_entries g) p.z q.z p.t_pos q.t_pos

/-- On the boundary plane the Poincaré extension is the Möbius transformation
`w ↦ (a w + b) / (c w + d)`: the image of a point of the upper half-space tends to
`((a w + b) / (c w + d), 0)` as the point tends to `(w, 0)`, if `c w + d ≠ 0`. -/
theorem poincareExtension_boundary (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ)
    (h : g 1 0 * w + g 1 1 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : UpperHalfSpace, dist ((p.z, p.t) : ℂ × ℝ) (w, 0) < δ →
      dist (((poincareExtension g p).z, (poincareExtension g p).t) : ℂ × ℝ)
        ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1), 0) < ε := by
  set F : ℂ × ℝ → ℂ × ℝ := fun q =>
    (((g 0 0 * q.1 + g 0 1) * conj (g 1 0 * q.1 + g 1 1) + g 0 0 * conj (g 1 0) * (q.2 : ℂ) ^ 2) /
        ((Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2 : ℝ) : ℂ),
      q.2 / (Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2)) with hF
  have hN : Complex.normSq (g 1 0 * w + g 1 1) ≠ 0 := fun h0 => h (Complex.normSq_eq_zero.mp h0)
  have hden : ContinuousAt (fun q : ℂ × ℝ =>
      Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2) (w, 0) :=
    Continuous.continuousAt (by fun_prop)
  have hcont : ContinuousAt F (w, 0) := by
    refine ContinuousAt.prodMk (ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Complex.continuous_ofReal.continuousAt.comp hden) ?_)
      (ContinuousAt.div (Continuous.continuousAt (by fun_prop)) hden ?_)
    · simpa using hN
    · simpa using hN
  have hval : F (w, 0) = ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1), 0) := by
    refine Prod.ext ?_ (by simp [hF])
    have hc : conj (g 1 0 * w + g 1 1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr h
    simp only [hF, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    rw [Complex.normSq_eq_conj_mul_self, mul_comm (conj (g 1 0 * w + g 1 1)),
      mul_div_mul_right _ _ hc]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have := hδ' hp
  rwa [hval] at this

/-- The Poincaré extension of `z ↦ z + b` is the horizontal translation `(z, t) ↦ (z + b, t)`. -/
theorem poincareExtension_translation (b : ℂ) (p : UpperHalfSpace) :
    poincareExtension (sl2 1 b 0 1 (by ring)) p = mk (p.z + b) p.t p.t_pos :=
  UpperHalfSpace.ext (by simp [poincareExtension, sl2]) (by simp [poincareExtension, sl2])

/-- The Poincaré extension of `z ↦ a² z` is `(z, t) ↦ (a² z, |a|² t)`: a rotation about the
vertical line over `0` composed with a homothety. -/
theorem poincareExtension_diagonal {a : ℂ} (ha : a ≠ 0) (p : UpperHalfSpace) :
    poincareExtension (sl2 a 0 0 a⁻¹ (by field_simp; ring)) p =
      mk (a ^ 2 * p.z) (Complex.normSq a * p.t) (mul_pos (Complex.normSq_pos.mpr ha) p.t_pos) := by
  have hn : Complex.normSq a ≠ 0 := (Complex.normSq_pos.mpr ha).ne'
  have hc : conj a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [poincareExtension, sl2, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero, zero_add, map_zero, mul_zero, map_inv₀, Complex.ofReal_inv, mk_z]
    rw [Complex.normSq_eq_conj_mul_self]
    field_simp
  · simp only [poincareExtension, sl2, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero, zero_add, map_zero, mk_t]
    rw [Complex.normSq_inv]
    field_simp

/-- The Poincaré extension of the elliptic matrix `!![exp (i θ), 0; 0, exp (-i θ)]` is the
rotation about the vertical line over `0` by the angle `2 θ`, which fixes this line pointwise. -/
theorem poincareExtension_rotation (θ : ℝ) (p : UpperHalfSpace) :
    poincareExtension (sl2 (Complex.exp (θ * Complex.I)) 0 0 (Complex.exp (θ * Complex.I))⁻¹
      (by field_simp [Complex.exp_ne_zero]; ring)) p =
      mk (Complex.exp (2 * θ * Complex.I) * p.z) p.t p.t_pos := by
  rw [poincareExtension_diagonal (Complex.exp_ne_zero _)]
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [mk_z]
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  · simp only [mk_t]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp

/-- The Poincaré extension of `z ↦ -1 / z` is the inversion in the unit sphere composed with the
reflection `z ↦ -conj z`. -/
theorem poincareExtension_inversion (p : UpperHalfSpace) :
    poincareExtension (sl2 0 (-1) 1 0 (by ring)) p =
      mk (-conj p.z / ((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ))
        (p.t / (Complex.normSq p.z + p.t ^ 2))
        (div_pos p.t_pos (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
          (pow_pos p.t_pos 2))) :=
  UpperHalfSpace.ext (by simp [poincareExtension, sl2]) (by simp [poincareExtension, sl2])

/-- The matrix `!![1, 1; 1, 2]` sends the point `(0, 2)` to `(3 / 4, 1 / 4)`. -/
theorem poincareExtension_value :
    poincareExtension (sl2 1 1 1 2 (by norm_num)) (mk 0 2 two_pos) =
      mk (3 / 4) (1 / 4) (by norm_num) := by
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [poincareExtension, sl2, mk_z, mk_t, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_ofNat, map_one, map_zero, map_add, map_mul]
    norm_num
  · simp only [poincareExtension, sl2, mk_z, mk_t, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_ofNat, map_one, map_zero, map_add, map_mul]
    norm_num

/-- The matrix `!![1, 0; i, 1]` sends the point `(0, 1)` to `(-i / 2, 1 / 2)`. -/
theorem poincareExtension_value_I :
    poincareExtension (sl2 1 0 Complex.I 1 (by ring)) (mk 0 1 one_pos) =
      mk (-Complex.I / 2) (1 / 2) (by norm_num) := by
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [poincareExtension, sl2, mk_z, mk_t, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_one, map_zero, Complex.conj_I, map_add, map_mul]
    norm_num
  · simp only [poincareExtension, sl2, mk_z, mk_t, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_one, map_zero, Complex.conj_I, map_add, map_mul]
    norm_num

/-- The Poincaré extension carries geodesics to geodesics: the matrix `!![1, -1 / 2; 1, 1 / 2]`,
whose Möbius transformation sends `0` and `∞` to `-1` and `1`, sends the vertical line over `0`
onto the unit semicircle over the real axis, the point of height `exp s / 2` to
`(tanh s, 1 / cosh s)`. -/
theorem poincareExtension_vertical_line (s : ℝ) :
    poincareExtension (sl2 1 (-1 / 2) 1 (1 / 2) (by norm_num))
        (mk 0 (Real.exp s / 2) (half_pos (Real.exp_pos s))) =
      mk (Real.tanh s) (1 / Real.cosh s) (one_div_pos.mpr (Real.cosh_pos s)) := by
  have hx := Real.exp_pos s
  have hN : Complex.normSq (1 * (0 : ℂ) + 1 / 2) + Complex.normSq 1 * (Real.exp s / 2) ^ 2 =
      (1 + Real.exp s ^ 2) / 4 := by
    rw [mul_zero, zero_add, Complex.normSq_one, one_mul, Complex.normSq_div, Complex.normSq_one,
      Complex.normSq_ofNat]
    ring
  have hc : Real.cosh s = (1 + Real.exp s ^ 2) / (2 * Real.exp s) := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  have hs : Real.sinh s = (Real.exp s ^ 2 - 1) / (2 * Real.exp s) := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [poincareExtension, sl2, mk_z, mk_t, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hN, Real.tanh_eq_sinh_div_cosh, hs, hc]
    simp only [map_one, map_div₀, map_ofNat, mul_zero, zero_add]
    push_cast
    have h1 : (1 : ℂ) + (Real.exp s : ℂ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 + Real.exp s ^ 2 := by positivity
      exact_mod_cast this.ne'
    have h2 : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp
    ring
  · simp only [poincareExtension, sl2, mk_z, mk_t, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [hN, hc]
    field_simp
    norm_num

/-- A matrix and its negative have the same Poincaré extension, so that the extension depends
only on the class of the matrix in `PSL(2, ℂ)`. -/
theorem poincareExtension_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    poincareExtension (-g) p = poincareExtension g p := by
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [poincareExtension, mk_z, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      neg_mul, map_neg, map_add, Complex.normSq_neg, ← neg_add, neg_neg, mul_neg]
  · simp only [poincareExtension, mk_t, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
      neg_mul, ← neg_add, Complex.normSq_neg]

/-- The Poincaré extensions act transitively on hyperbolic 3-space. -/
theorem exists_poincareExtension_eq (p q : UpperHalfSpace) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, poincareExtension g p = q := by
  have hr : 0 < √(q.t / p.t) := Real.sqrt_pos.mpr (div_pos q.t_pos p.t_pos)
  have hsq : √(q.t / p.t) ^ 2 = q.t / p.t := Real.sq_sqrt (div_pos q.t_pos p.t_pos).le
  have hr' : ((√(q.t / p.t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine ⟨sl2 1 (q.z - (√(q.t / p.t) : ℝ) ^ 2 * p.z) 0 1 (by ring) *
    sl2 (√(q.t / p.t) : ℝ) 0 0 ((√(q.t / p.t) : ℝ) : ℂ)⁻¹ (by field_simp; ring), ?_⟩
  rw [poincareExtension_mul, poincareExtension_diagonal hr', poincareExtension_translation]
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [mk_z]
    ring
  · simp only [mk_t, Complex.normSq_ofReal, ← pow_two, hsq]
    field_simp [p.t_pos.ne']

/-- A matrix whose Poincaré extension preserves the heights of the points `(0, 1)` and `(0, 2)`
is upper triangular with diagonal entries of absolute value one, and its Poincaré extension is
`(z, t) ↦ ((a z + b) conj d, t)`. -/
theorem poincareExtension_of_heights (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (h1 : (poincareExtension g (mk 0 1 one_pos)).t = 1)
    (h2 : (poincareExtension g (mk 0 2 two_pos)).t = 2) :
    g 1 0 = 0 ∧ g 0 0 * g 1 1 = 1 ∧ g 1 1 * conj (g 1 1) = 1 ∧
      ∀ p : UpperHalfSpace, (poincareExtension g p).z = (g 0 0 * p.z + g 0 1) * conj (g 1 1) := by
  have hx := Complex.normSq_nonneg (g 1 1)
  have hy := Complex.normSq_nonneg (g 1 0)
  have e1 : (1 : ℝ) / (Complex.normSq (g 1 1) + Complex.normSq (g 1 0)) = 1 := by
    simpa [poincareExtension] using h1
  have e2 : (2 : ℝ) / (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * 2 ^ 2) = 2 := by
    simpa [poincareExtension] using h2
  have k1 : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) = 1 := by
    have hne : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) ≠ 0 := by
      intro h0
      rw [h0] at e1
      norm_num at e1
    rw [div_eq_iff hne] at e1
    linarith
  have k2 : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * 2 ^ 2 = 1 := by
    have hne : Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * 2 ^ 2 ≠ 0 := by
      intro h0
      rw [h0] at e2
      norm_num at e2
    rw [div_eq_iff hne] at e2
    linarith
  have hc : g 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have hd : Complex.normSq (g 1 1) = 1 := by
    rw [hc, map_zero] at k1
    linarith
  have hdet := HalfSpaceAux.det_entries g
  rw [hc, mul_zero, sub_zero] at hdet
  refine ⟨hc, hdet, ?_, fun p => ?_⟩
  · rw [Complex.mul_conj, hd, Complex.ofReal_one]
  · simp [poincareExtension, hc, hd]

/-- Only the matrices `1` and `-1` have the identity as their Poincaré extension. -/
theorem poincareExtension_eq_self_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (∀ p : UpperHalfSpace, poincareExtension g p = p) ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hp
    obtain ⟨hc, hdet, hd, hz⟩ := poincareExtension_of_heights g
      (congrArg UpperHalfSpace.t (hp (mk 0 1 one_pos)))
      (congrArg UpperHalfSpace.t (hp (mk 0 2 two_pos)))
    have hd0 : conj (g 1 1) ≠ 0 := fun h0 => by simp [h0] at hd
    have hb : g 0 1 = 0 := by
      have := (hz (mk 0 1 one_pos)).symm.trans (congrArg UpperHalfSpace.z (hp (mk 0 1 one_pos)))
      simpa [hd0] using this
    have ha : g 0 0 * conj (g 1 1) = 1 := by
      have := (hz (mk 1 1 one_pos)).symm.trans (congrArg UpperHalfSpace.z (hp (mk 1 1 one_pos)))
      simpa [hb] using this
    have hda : conj (g 1 1) = g 0 0 := by
      calc conj (g 1 1) = g 0 0 * g 1 1 * conj (g 1 1) := by rw [hdet, one_mul]
        _ = g 0 0 * (g 1 1 * conj (g 1 1)) := by ring
        _ = g 0 0 := by rw [hd, mul_one]
    rw [hda] at ha
    have hdd : g 1 1 = g 0 0 := by
      calc g 1 1 = g 0 0 * g 0 0 * g 1 1 := by rw [ha, one_mul]
        _ = g 0 0 * (g 0 0 * g 1 1) := by ring
        _ = g 0 0 := by rw [hdet, mul_one]
    rcases mul_self_eq_one_iff.mp ha with h1 | h1
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hb, hdd, h1]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hb, hdd, h1]
  · rintro (rfl | rfl) p
    · exact poincareExtension_one p
    · rw [poincareExtension_neg, poincareExtension_one]

/-- On the vertical half-plane over the real axis the Poincaré extension of a real matrix is
Mathlib's action of `SL(2, ℝ)` on the upper half-plane `ℍ` by Möbius transformations, where the
point `x + i t` of `ℍ` corresponds to `(x, t)`. -/
theorem poincareExtension_upperHalfPlane (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (w : UpperHalfPlane) :
    poincareExtension (g.map (algebraMap ℝ ℂ)) (UpperHalfSpace.mk (w.re : ℂ) w.im w.im_pos) =
      UpperHalfSpace.mk ((g • w).re : ℂ) (g • w).im (g • w).im_pos := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hN : 0 < (g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0) ^ 2 * w.im ^ 2 := by
    by_contra h
    have h1 : (g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0) ^ 2 * w.im ^ 2 = 0 :=
      le_antisymm (not_lt.1 h) (by positivity)
    have h2 : g 1 0 * w.im = 0 := by
      have : (g 1 0 * w.im) ^ 2 = 0 := by nlinarith [sq_nonneg (g 1 0 * w.re + g 1 1)]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have h3 : g 1 0 = 0 := (mul_eq_zero.1 h2).resolve_right w.im_pos.ne'
    have h4 : g 1 1 = 0 := by
      have : (g 1 0 * w.re + g 1 1) ^ 2 = 0 := by nlinarith [sq_nonneg (g 1 0 * w.im)]
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      simpa [h3] using this
    rw [h3, h4] at hdet
    simp at hdet
  have hco : ((g • w : UpperHalfPlane) : ℂ) =
      ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)) :=
    UpperHalfPlane.coe_specialLinearGroup_apply g w
  have hw : (w : ℂ) = ⟨w.re, w.im⟩ := rfl
  have hnum : ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) = ⟨g 0 0 * w.re + g 0 1, g 0 0 * w.im⟩ := by
    apply Complex.ext <;> simp [hw]
  have hden : ((g 1 0 : ℂ) * w + (g 1 1 : ℂ)) = ⟨g 1 0 * w.re + g 1 1, g 1 0 * w.im⟩ := by
    apply Complex.ext <;> simp [hw]
  have hns : Complex.normSq (⟨g 1 0 * w.re + g 1 1, g 1 0 * w.im⟩ : ℂ) =
      (g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0) ^ 2 * w.im ^ 2 := by
    rw [Complex.normSq_mk]; ring
  have hre : (g • w).re = ((g 0 0 * w.re + g 0 1) * (g 1 0 * w.re + g 1 1) +
      g 0 0 * g 1 0 * w.im ^ 2) / ((g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0) ^ 2 * w.im ^ 2) := by
    have : (g • w).re = ((g • w : UpperHalfPlane) : ℂ).re := rfl
    rw [this, hco, hnum, hden, Complex.div_re, hns]
    field_simp
  have him : (g • w).im = w.im / ((g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0) ^ 2 * w.im ^ 2) := by
    have : (g • w).im = ((g • w : UpperHalfPlane) : ℂ).im := rfl
    rw [this, hco, hnum, hden, Complex.div_im, hns, ← sub_div, div_left_inj' hN.ne']
    linear_combination (w.im) * hdet
  have hNeq : Complex.normSq ((g.map (algebraMap ℝ ℂ)) 1 0 *
      (UpperHalfSpace.mk (w.re : ℂ) w.im w.im_pos).z + (g.map (algebraMap ℝ ℂ)) 1 1) +
      Complex.normSq ((g.map (algebraMap ℝ ℂ)) 1 0) *
        (UpperHalfSpace.mk (w.re : ℂ) w.im w.im_pos).t ^ 2 =
      (g 1 0 * w.re + g 1 1) ^ 2 + (g 1 0) ^ 2 * w.im ^ 2 := by
    simp [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, Complex.normSq_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    ring
  refine UpperHalfSpace.ext ?_ ?_
  · rw [poincareExtension, UpperHalfSpace.mk_z, hNeq]
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, hre]
    simp [Matrix.SpecialLinearGroup.map_apply_coe]
  · rw [poincareExtension, UpperHalfSpace.mk_t, hNeq]
    simp only [UpperHalfSpace.mk_t, him]

end Hyperbolic.PoincareExtensionSanity
