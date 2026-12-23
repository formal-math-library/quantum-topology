/-
Tests for complex lengths of isometries of hyperbolic 3-space.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# Tests for complex lengths

* The map `axial u` is the Möbius transformation `z ↦ exp u * z`: an isometry that translates the
  vertical axis by `re u` and rotates about it by `im u`, additive in `u`.
* `HasAxisLengths`: the diagonal Möbius transformations as the example; invariance under
  conjugation; the complex lengths are determined up to multiples of `2 π i` and up to the common
  sign given by the direction of the axis; they are additive on products; two isometries with
  complex lengths commute, and the real parts are translation distances; a parabolic translation
  has no complex length.
* `HasFixedPointLogs`: affine maps as the example; translations have logarithms zero, and
  nothing else; isometries with complex lengths have them as logarithms, and conversely for
  commuting isometries of which the first is not parabolic.
-/

namespace Hyperbolic

open Complex

namespace UpperHalfSpace

/-- The complex coordinate of `axial u p`. -/
theorem axial_z (u : ℂ) (p : UpperHalfSpace) : (axial u p).z = exp u * p.z :=
  rfl

/-- The height of `axial u p`. -/
theorem axial_t (u : ℂ) (p : UpperHalfSpace) : (axial u p).t = Real.exp u.re * p.t :=
  rfl

/-- The complex coordinate of a shifted point. -/
theorem shift_z (w : ℂ) (p : UpperHalfSpace) : (shift w p).z = p.z + w :=
  rfl

/-- The height of a shifted point. -/
theorem shift_t (w : ℂ) (p : UpperHalfSpace) : (shift w p).t = p.t :=
  rfl

/-- The map `axial u` followed by the shift by `c` is the Möbius transformation
`z ↦ exp u * z + c`, an orientation-preserving isometry. -/
theorem shift_axial_eq_smul (u c : ℂ) (p : UpperHalfSpace) :
    shift c (axial u p) = affineMatrix u c • p :=
  ext (by rw [shift_z, axial_z, affineMatrix_smul_z]) (by rw [shift_t, axial_t, affineMatrix_smul_t])

/-- The map `axial u` is the Möbius transformation `z ↦ exp u * z`. -/
theorem axial_eq_smul (u : ℂ) (p : UpperHalfSpace) : axial u p = affineMatrix u 0 • p :=
  ext (by rw [axial_z, affineMatrix_smul_z, add_zero]) (by rw [axial_t, affineMatrix_smul_t])

/-- The map `axial u` preserves the hyperbolic distance. -/
theorem dist_axial (u : ℂ) (p q : UpperHalfSpace) : dist (axial u p) (axial u q) = dist p q := by
  rw [axial_eq_smul, axial_eq_smul, dist_smul]

/-- Complex lengths add under composition. -/
theorem axial_add (u v : ℂ) (p : UpperHalfSpace) : axial (u + v) p = axial u (axial v p) :=
  ext (by rw [axial_z, axial_z, axial_z, Complex.exp_add, mul_assoc])
    (by rw [axial_t, axial_t, axial_t, Complex.add_re, Real.exp_add, mul_assoc])

/-- The map of complex length zero is the identity. -/
theorem axial_zero (p : UpperHalfSpace) : axial 0 p = p :=
  ext (by rw [axial_z, Complex.exp_zero, one_mul])
    (by rw [axial_t, Complex.zero_re, Real.exp_zero, one_mul])

/-- The map `axial u` moves each point of the vertical axis through `0` along this axis, by the
hyperbolic distance `|re u|`. -/
theorem dist_axial_self (u : ℂ) {t : ℝ} (ht : 0 < t) :
    dist (mk 0 t ht) (axial u (mk 0 t ht)) = |u.re| := by
  have h : axial u (mk 0 t ht) = mk 0 (Real.exp u.re * t) (mul_pos (Real.exp_pos _) ht) :=
    ext (by rw [axial_z, mk_z, mk_z, mul_zero]) rfl
  rw [h, dist_mk_mk_of_z_eq 0 ht, mul_div_assoc, div_self ht.ne', mul_one, Real.log_exp]

/-- For a purely imaginary complex length `θ i`, the map `axial` is the rotation by the angle `θ`
about the vertical axis. -/
theorem axial_ofReal_mul_I (θ : ℝ) (p : UpperHalfSpace) :
    axial (θ * I) p = mk ((Real.cos θ + Real.sin θ * I) * p.z) p.t p.t_pos := by
  refine ext ?_ ?_
  · rw [axial_z, mk_z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [axial_t, mk_t]
    simp

/-- The rotation by a full turn is the identity: complex lengths matter only up to multiples of
`2 π i`. -/
theorem axial_add_two_pi_I (u : ℂ) (p : UpperHalfSpace) :
    axial (u + 2 * Real.pi * I) p = axial u p :=
  ext (by rw [axial_z, axial_z, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
    (by rw [axial_t, axial_t]; simp)

end UpperHalfSpace

open UpperHalfSpace

/-! ### Complex lengths along a common axis -/

/-- The Möbius transformations `z ↦ exp u * z` and `z ↦ exp v * z` preserve the vertical geodesic
from `0` to `∞` and have complex lengths `u` and `v` along it. -/
theorem hasAxisLengths_moebius_affineMatrix (u v : ℂ) :
    HasAxisLengths (moebius (affineMatrix u 0)) (moebius (affineMatrix v 0)) u v :=
  ⟨1, fun p => by
    simp only [one_smul, axial_eq_smul]
    exact ⟨rfl, rfl⟩⟩

/-- Complex lengths are invariant under conjugation by a Möbius transformation. -/
theorem HasAxisLengths.conj {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    HasAxisLengths (moebius g * h₁ * (moebius g)⁻¹) (moebius g * h₂ * (moebius g)⁻¹) u v := by
  obtain ⟨g₀, hg₀⟩ := h
  refine ⟨g * g₀, fun p => ?_⟩
  have e : (moebius g)⁻¹ ((g * g₀) • p) = g₀ • p := by
    rw [mul_smul]
    exact IsometryEquiv.inv_apply_self (moebius g) (g₀ • p)
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
    IsometryEquiv.mul_apply, e, (hg₀ p).1, (hg₀ p).2, mul_smul, mul_smul]
  exact ⟨rfl, rfl⟩

/-- Reversing the direction of the common axis changes the signs of both complex lengths. -/
theorem HasAxisLengths.neg {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : HasAxisLengths h₁ h₂ (-u) (-v) := by
  obtain ⟨g, hg⟩ := h
  have key : ∀ (w : ℂ) (p : UpperHalfSpace),
      axial w (inversionMatrix • p) = inversionMatrix • axial (-w) p := by
    intro w p
    rw [axial_eq_smul, axial_eq_smul, ← mul_smul, ← mul_smul, inversionMatrix_mul_affineMatrix,
      neg_neg]
  refine ⟨g * inversionMatrix, fun p => ?_⟩
  rw [mul_smul, (hg _).1, (hg _).2, key, key, mul_smul, mul_smul]
  exact ⟨rfl, rfl⟩

/-- The rotation angle of a complex length is determined only up to multiples of `2 π`. -/
theorem HasAxisLengths.add_two_pi_I {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : HasAxisLengths h₁ h₂ (u + 2 * Real.pi * I) v := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun p => by rw [axial_add_two_pi_I]; exact hg p⟩

/-- The complex lengths of two isometries along a common axis are determined by the isometries up
to multiples of `2 π i` and up to a common sign. -/
theorem HasAxisLengths.exp_eq_or {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v u' v' : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) (h' : HasAxisLengths h₁ h₂ u' v') :
    (exp u' = exp u ∧ exp v' = exp v) ∨ (exp u' = exp (-u) ∧ exp v' = exp (-v)) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  have e : ∀ p : UpperHalfSpace, g • (g⁻¹ * g') • p = g' • p := by
    intro p
    rw [← mul_smul, mul_inv_cancel_left]
  refine exp_eq_of_affineMatrix_conj (g⁻¹ * g') u 0 u' 0 v 0 v' 0 (fun p => ?_) (fun p => ?_)
  · have h1 := (hg ((g⁻¹ * g') • p)).1
    rw [e, (hg' p).1, ← e (axial u' p)] at h1
    rw [mul_smul (affineMatrix u 0), mul_smul (g⁻¹ * g') (affineMatrix u' 0), ← axial_eq_smul,
      ← axial_eq_smul]
    exact (MulAction.injective g h1).symm
  · have h1 := (hg ((g⁻¹ * g') • p)).2
    rw [e, (hg' p).2, ← e (axial v' p)] at h1
    rw [mul_smul (affineMatrix v 0), mul_smul (g⁻¹ * g') (affineMatrix v' 0), ← axial_eq_smul,
      ← axial_eq_smul]
    exact (MulAction.injective g h1).symm

/-- Complex lengths along a common axis add under composition. -/
theorem HasAxisLengths.mul_left {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : HasAxisLengths (h₁ * h₂) h₂ (u + v) v := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun p => ⟨by rw [IsometryEquiv.mul_apply, (hg p).2, (hg _).1, axial_add], (hg p).2⟩⟩

/-- The order of the two isometries does not matter. -/
theorem HasAxisLengths.symm {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : HasAxisLengths h₂ h₁ v u := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun p => ⟨(hg p).2, (hg p).1⟩⟩

/-- Two isometries with complex lengths along a common axis commute. -/
theorem HasAxisLengths.commute {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : h₁ * h₂ = h₂ * h₁ := by
  obtain ⟨g, hg⟩ := h
  refine IsometryEquiv.ext fun q => ?_
  have hq : q = g • g⁻¹ • q := by rw [← mul_smul, mul_inv_cancel, one_smul]
  rw [hq, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, (hg _).2, (hg _).1, (hg _).1,
    (hg _).2, ← axial_add, ← axial_add, add_comm]

/-- The real parts of the complex lengths are translation distances: some point, on the common
axis, is moved by `h₁` by the distance `|re u|` and by `h₂` by the distance `|re v|`. -/
theorem HasAxisLengths.exists_dist_eq {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : ∃ p, dist p (h₁ p) = |u.re| ∧ dist p (h₂ p) = |v.re| := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g • mk 0 1 one_pos, ?_, ?_⟩
  · rw [(hg _).1, dist_smul, dist_axial_self]
  · rw [(hg _).2, dist_smul, dist_axial_self]

/-- An isometry with a complex length preserves orientation. -/
theorem HasAxisLengths.mem_orientationPreserving {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {u v : ℂ} (h : HasAxisLengths h₁ h₂ u v) : h₁ ∈ orientationPreserving := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g * affineMatrix u 0 * g⁻¹, IsometryEquiv.ext fun q => ?_⟩
  have hq : q = g • g⁻¹ • q := by rw [← mul_smul, mul_inv_cancel, one_smul]
  conv_rhs => rw [hq, (hg _).1, axial_eq_smul]
  show (g * affineMatrix u 0 * g⁻¹) • q = _
  rw [mul_smul, mul_smul]

/-- The identity has complex length `u` exactly when `u` is a multiple of `2 π i`. -/
theorem hasAxisLengths_one_one_iff (u v : ℂ) :
    HasAxisLengths 1 1 u v ↔ exp u = 1 ∧ exp v = 1 := by
  constructor
  · intro h
    have h0 : HasAxisLengths 1 1 0 0 := by
      have := hasAxisLengths_moebius_affineMatrix 0 0
      rwa [affineMatrix_zero_zero, map_one] at this
    rcases h0.exp_eq_or h with h1 | h1
    · simpa using h1
    · simpa using h1
  · rintro ⟨hu, hv⟩
    refine ⟨1, fun p => ⟨?_, ?_⟩⟩
    · rw [one_smul, one_smul]
      exact ext (by rw [axial_z, hu, one_mul]; rfl)
        (by rw [axial_t, ← Complex.norm_exp, hu, norm_one, one_mul]; rfl)
    · rw [one_smul, one_smul]
      exact ext (by rw [axial_z, hv, one_mul]; rfl)
        (by rw [axial_t, ← Complex.norm_exp, hv, norm_one, one_mul]; rfl)

/-- A parabolic isometry has no axis: the translation `(z, t) ↦ (z + 1, t)` has no complex
length, whatever the second isometry. -/
theorem not_hasAxisLengths_translation (h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) :
    ¬ HasAxisLengths (translation 1) h₂ u v := by
  rintro ⟨g, hg⟩
  set q := g • mk 0 1 one_pos with hq
  have h1 : translation 1 q = g • mk 0 (Real.exp u.re) (Real.exp_pos _) := by
    rw [hq, (hg _).1]
    congr 1
    exact ext (by rw [axial_z, mk_z, mk_z, mul_zero]) (by rw [axial_t, mk_t, mk_t, mul_one])
  have h2 : translation 1 (translation 1 q) =
      g • mk 0 (Real.exp (2 * u.re)) (Real.exp_pos _) := by
    rw [h1, (hg _).1]
    congr 1
    exact ext (by rw [axial_z, mk_z, mk_z, mul_zero])
      (by rw [axial_t, mk_t, mk_t, ← Real.exp_add, two_mul])
  have d1 : dist q (translation 1 q) = |u.re| := by
    rw [h1, hq, dist_smul, dist_mk_mk_of_z_eq 0 one_pos, div_one, Real.log_exp]
  have d2 : dist q (translation 1 (translation 1 q)) = 2 * |u.re| := by
    rw [h2, hq, dist_smul, dist_mk_mk_of_z_eq 0 one_pos, div_one, Real.log_exp, abs_mul,
      abs_of_pos two_pos]
  have c1 := cosh_dist q (translation 1 q)
  have c2 := cosh_dist q (translation 1 (translation 1 q))
  rw [d1] at c1
  rw [d2, Real.cosh_two_mul, Real.sinh_sq] at c2
  simp only [translation_apply_z, translation_apply_t] at c1 c2
  have n1 : normSq (q.z - (q.z + 1)) = 1 := by
    rw [sub_add_cancel_left, normSq_neg, normSq_one]
  have n2 : normSq (q.z - (q.z + 1 + 1)) = 4 := by
    have : q.z - (q.z + 1 + 1) = -((2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, normSq_neg, normSq_ofReal]
    norm_num
  rw [n1, sub_self] at c1
  rw [n2, sub_self, c1] at c2
  have ht := q.t_pos
  field_simp at c2
  nlinarith [sq_nonneg q.t, sq_nonneg (q.t ^ 2)]

/-! ### Logarithms of derivatives at a common fixed point -/

/-- The Möbius transformations `z ↦ exp u * z + c₁` and `z ↦ exp v * z + c₂` fix the point `∞`,
where the logarithms of their derivatives are `u` and `v`. -/
theorem hasFixedPointLogs_moebius_affineMatrix (u c₁ v c₂ : ℂ) :
    HasFixedPointLogs (moebius (affineMatrix u c₁)) (moebius (affineMatrix v c₂)) u v :=
  ⟨1, c₁, c₂, fun p => by
    simp only [one_smul, shift_axial_eq_smul]
    exact ⟨rfl, rfl⟩⟩

/-- Two translations, parabolic isometries with the common fixed point `∞`, have logarithms of
derivatives `0` and `0`. -/
theorem hasFixedPointLogs_translation (a b : ℂ) :
    HasFixedPointLogs (translation a) (translation b) 0 0 :=
  ⟨1, a, b, fun p => by
    simp only [one_smul, axial_zero]
    exact ⟨rfl, rfl⟩⟩

/-- The logarithms of the derivatives of two isometries at a common fixed point are determined by
the isometries up to multiples of `2 π i` and, when there is a second common fixed point, up to a
common sign. -/
theorem HasFixedPointLogs.exp_eq_or {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v u' v' : ℂ}
    (h : HasFixedPointLogs h₁ h₂ u v) (h' : HasFixedPointLogs h₁ h₂ u' v') :
    (exp u' = exp u ∧ exp v' = exp v) ∨ (exp u' = exp (-u) ∧ exp v' = exp (-v)) := by
  obtain ⟨g, c₁, c₂, hg⟩ := h
  obtain ⟨g', c₁', c₂', hg'⟩ := h'
  have e : ∀ p : UpperHalfSpace, g • (g⁻¹ * g') • p = g' • p := by
    intro p
    rw [← mul_smul, mul_inv_cancel_left]
  refine exp_eq_of_affineMatrix_conj (g⁻¹ * g') u c₁ u' c₁' v c₂ v' c₂' (fun p => ?_)
    (fun p => ?_)
  · have h1 := (hg ((g⁻¹ * g') • p)).1
    rw [e, (hg' p).1, ← e (shift c₁' (axial u' p))] at h1
    rw [mul_smul (affineMatrix u c₁), mul_smul (g⁻¹ * g') (affineMatrix u' c₁'),
      ← shift_axial_eq_smul, ← shift_axial_eq_smul]
    exact (MulAction.injective g h1).symm
  · have h1 := (hg ((g⁻¹ * g') • p)).2
    rw [e, (hg' p).2, ← e (shift c₂' (axial v' p))] at h1
    rw [mul_smul (affineMatrix v c₂), mul_smul (g⁻¹ * g') (affineMatrix v' c₂'),
      ← shift_axial_eq_smul, ← shift_axial_eq_smul]
    exact (MulAction.injective g h1).symm

/-- Parabolic isometries have derivative `1` at their fixed point: the only logarithms of the
derivatives of two translations are the multiples of `2 π i`. -/
theorem exp_eq_one_of_hasFixedPointLogs_translation {a b u v : ℂ}
    (h : HasFixedPointLogs (translation a) (translation b) u v) : exp u = 1 ∧ exp v = 1 := by
  rcases (hasFixedPointLogs_translation a b).exp_eq_or h with h1 | h1
  · simpa using h1
  · simpa using h1

/-- Complex lengths along a common axis are logarithms of derivatives at an end of the axis. -/
theorem HasAxisLengths.hasFixedPointLogs {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) : HasFixedPointLogs h₁ h₂ u v := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, 0, 0, fun p => ?_⟩
  have e : ∀ q : UpperHalfSpace, shift 0 q = q := fun q =>
    ext (by rw [shift_z, add_zero]) rfl
  rw [e, e]
  exact hg p

/-- Passing to the other common fixed point changes the signs of the logarithms: the relation
holds for `(-u, -v)` whenever the two isometries have a common axis. -/
theorem HasAxisLengths.hasFixedPointLogs_neg {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {u v : ℂ} (h : HasAxisLengths h₁ h₂ u v) : HasFixedPointLogs h₁ h₂ (-u) (-v) :=
  h.neg.hasFixedPointLogs

/-- Two commuting isometries with a common fixed point at infinity, of which the first has a
derivative other than `1` there, preserve a common geodesic, and the logarithms of their
derivatives are their complex lengths along it. -/
theorem HasFixedPointLogs.hasAxisLengths {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasFixedPointLogs h₁ h₂ u v) (hc : h₁ * h₂ = h₂ * h₁) (hu : exp u ≠ 1) :
    HasAxisLengths h₁ h₂ u v := by
  obtain ⟨g, c₁, c₂, hg⟩ := h
  have hg1 : ∀ p, h₁ (g • p) = g • affineMatrix u c₁ • p := fun p => by
    rw [(hg p).1, shift_axial_eq_smul]
  have hg2 : ∀ p, h₂ (g • p) = g • affineMatrix v c₂ • p := fun p => by
    rw [(hg p).2, shift_axial_eq_smul]
  have hne : exp u - 1 ≠ 0 := sub_ne_zero.2 hu
  have hcomm : (exp u - 1) * c₂ = (exp v - 1) * c₁ := by
    have e1 := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f (g • mk 0 1 one_pos)) hc
    simp only [IsometryEquiv.mul_apply] at e1
    rw [hg2, hg1, hg1, hg2] at e1
    have e2 := MulAction.injective g e1
    rw [← mul_smul, ← mul_smul, affineMatrix_mul, affineMatrix_mul] at e2
    have e2 := congrArg UpperHalfSpace.z e2
    rw [affineMatrix_smul_z, affineMatrix_smul_z, mk_z, mul_zero, mul_zero, zero_add, zero_add]
      at e2
    linear_combination e2
  set z₀ : ℂ := c₁ / (1 - exp u) with hz₀
  have hne' : 1 - exp u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have hz1 : exp u * z₀ + c₁ = z₀ := by
    rw [hz₀]
    field_simp
    ring
  have hz2 : exp v * z₀ + c₂ = z₀ := by
    have : c₂ = (exp v - 1) * c₁ / (exp u - 1) := by
      rw [eq_div_iff hne]
      linear_combination hcomm
    rw [this, hz₀]
    have h3 : exp u - 1 = -(1 - exp u) := by ring
    rw [h3]
    field_simp
    ring
  refine ⟨g * affineMatrix 0 z₀, fun p => ⟨?_, ?_⟩⟩
  · rw [mul_smul, hg1, axial_eq_smul, mul_smul, ← mul_smul (affineMatrix u c₁),
      ← mul_smul (affineMatrix 0 z₀), affineMatrix_mul, affineMatrix_mul, hz1, Complex.exp_zero,
      one_mul, zero_add, zero_add, add_zero]
  · rw [mul_smul, hg2, axial_eq_smul, mul_smul, ← mul_smul (affineMatrix v c₂),
      ← mul_smul (affineMatrix 0 z₀), affineMatrix_mul, affineMatrix_mul, hz2, Complex.exp_zero,
      one_mul, zero_add, zero_add, add_zero]

end Hyperbolic
