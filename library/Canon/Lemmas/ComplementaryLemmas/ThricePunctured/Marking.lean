/-
The thrice-punctured sphere as a quotient of the hyperbolic plane.
-/
import Canon.Lemmas.ComplementaryLemmas.ThricePunctured.Group
import Canon.Topology.Surface.MarkedSurface.Triangulation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The thrice-punctured sphere as a quotient of the hyperbolic plane

The ideal square with the corners `∞, -1, 0, 1` is glued to a sphere with three punctures: a point on
the boundary becomes the same as its mirror image. This gives a homeomorphism from the quotient of
the hyperbolic plane by the level two group onto the unit sphere without the points `(1, 0, 0)`,
`(-1, 0, 0)` and `(0, -1, 0)`.
-/

noncomputable section

open Set Topology Real Matrix Hyperboloid
open scoped Manifold

namespace ComplementaryLemmas.ThricePunctured

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The unit sphere of `ℝ³`. -/
abbrev Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem mem_sphere_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The point `(a, b, c)` of the sphere. -/
def point (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : Sphere :=
  ⟨WithLp.toLp 2 ![a, b, c], (mem_sphere_iff _).2 h⟩

theorem eq_point_iff {p : Sphere} {a b c : ℝ} {h : a ^ 2 + b ^ 2 + c ^ 2 = 1} :
    p = point a b c h ↔ p.1 0 = a ∧ p.1 1 = b ∧ p.1 2 = c := by
  rw [Subtype.ext_iff, PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

/-- The sphere with the punctures `(1, 0, 0)`, `(-1, 0, 0)` and `(0, -1, 0)`. -/
def pants : PuncturedSurface (𝓡 2) Sphere where
  punctures := {point 1 0 0 (by norm_num), point (-1) 0 0 (by norm_num),
    point 0 (-1) 0 (by norm_num)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp only [finrank_euclideanSpace, Fintype.card_fin]
  compactSpace := inferInstance
  t2Space := inferInstance

theorem mem_carrier {p : Sphere} : p ∈ pants.carrier ↔
    p.1 0 ^ 2 ≠ 1 ∧ ¬ (p.1 0 = 0 ∧ p.1 1 = -1) := by
  have hp := (mem_sphere_iff p.1).1 p.2
  simp only [PuncturedSurface.carrier, pants, Finset.coe_insert, Finset.coe_singleton,
    mem_compl_iff, mem_insert_iff, mem_singleton_iff, eq_point_iff, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun h => h3 ⟨h.1, h.2, by nlinarith⟩⟩
    have e1 : p.1 1 = 0 := by nlinarith
    have e2 : p.1 2 = 0 := by nlinarith
    rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h) with h' | h'
    · exact h1 ⟨h', e1, e2⟩
    · exact h2 ⟨h', e1, e2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by rw [h.1]; norm_num), fun h => h1 (by rw [h.1]; norm_num),
      fun h => h2 ⟨h.1, h.2.1⟩⟩

/-- The ideal square with the corners `∞, -1, 0, 1`. -/
def square : Set (upperSheet 2) :=
  {ξ | |ξ.1 2| ≤ ξ.1 0 - ξ.1 1 ∧ |ξ.1 2| ≤ ξ.1 0 + ξ.1 1}

/-- The coordinate of a point of the hyperbolic plane along the axis from `0` to `∞`. -/
def along (ξ : upperSheet 2) : ℝ := ξ.1 1 / ξ.1 0

/-- The angle of a point of the square around the axis, once the square is glued to a sphere. -/
def angle (ξ : upperSheet 2) : ℝ := π * (ξ.1 2 / (ξ.1 0 - |ξ.1 1|))

theorem abs_lt_of_mem {ξ : Fin 3 → ℝ} (h : ξ ∈ upperSheet 2) : |ξ 1| < ξ 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [minkowskiForm_three] at h1
  rw [← abs_of_pos h2, ← sq_lt_sq]
  nlinarith [sq_nonneg (ξ 2)]

theorem along_sq_lt (ξ : upperSheet 2) : along ξ ^ 2 < 1 := by
  rw [along, div_pow, div_lt_one (by have := ξ.2.2; positivity), sq_lt_sq, abs_of_pos ξ.2.2]
  exact abs_lt_of_mem ξ.2

theorem mem_square_iff (ξ : upperSheet 2) : ξ ∈ square ↔ |ξ.1 2| ≤ ξ.1 0 - |ξ.1 1| := by
  rw [square, mem_ofPred_eq]
  rcases abs_cases (ξ.1 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
    constructor <;> intro H <;> first | (constructor <;> linarith [H]) | (linarith [H.1, H.2])

theorem abs_angle_le {ξ : upperSheet 2} (h : ξ ∈ square) : |angle ξ| ≤ π := by
  have h0 := sub_pos.2 (abs_lt_of_mem ξ.2)
  rw [angle, abs_mul, abs_of_pos pi_pos, abs_div, abs_of_pos h0]
  exact mul_le_of_le_one_right pi_pos.le ((div_le_one h0).2 ((mem_square_iff ξ).1 h))

/-- The point of the sphere that the point `ξ` of the square becomes. -/
def fold (ξ : upperSheet 2) : Sphere :=
  point (along ξ) (√(1 - along ξ ^ 2) * cos (angle ξ)) (√(1 - along ξ ^ 2) * sin (angle ξ)) (by
    have h := along_sq_lt ξ
    rw [mul_pow, mul_pow, sq_sqrt (by linarith)]
    linear_combination (1 - along ξ ^ 2) * sin_sq_add_cos_sq (angle ξ))

theorem fold_mem {ξ : upperSheet 2} (h : ξ ∈ square) : fold ξ ∈ pants.carrier := by
  rw [mem_carrier]
  refine ⟨(along_sq_lt ξ).ne, fun ⟨h1, h2⟩ => ?_⟩
  have h1 : along ξ = 0 := h1
  have h2 : √(1 - along ξ ^ 2) * cos (angle ξ) = -1 := h2
  have e1 : ξ.1 1 = 0 := (div_eq_zero_iff.1 h1).resolve_right ξ.2.2.ne'
  rw [h1, zero_pow two_ne_zero, sub_zero, sqrt_one, one_mul] at h2
  have h3 : |angle ξ| = π := by
    refine le_antisymm (abs_angle_le h) ?_
    rw [← Real.cos_abs] at h2
    rw [← Real.arccos_cos (abs_nonneg _) (abs_angle_le h), h2, Real.arccos_neg_one]
  rw [angle, e1, abs_zero, sub_zero, abs_mul, abs_of_pos pi_pos, mul_eq_left₀ pi_pos.ne', abs_div,
    abs_of_pos ξ.2.2, div_eq_one_iff_eq ξ.2.2.ne'] at h3
  have h4 := ξ.2.1
  have h5 := sq_abs (ξ.1 2)
  rw [minkowskiForm_three, e1] at h4
  rw [h3] at h5
  linarith [pow_two (ξ.1 0), pow_two (ξ.1 2)]

theorem continuous_along : Continuous along := by
  have h : ∀ i, Continuous fun ξ : upperSheet 2 => ξ.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact (h 1).div (h 0) fun ξ => ξ.2.2.ne'

theorem continuous_angle : Continuous angle := by
  have h : ∀ i, Continuous fun ξ : upperSheet 2 => ξ.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact continuous_const.mul ((h 2).div ((h 0).sub (h 1).abs) fun ξ =>
    (sub_pos.2 (abs_lt_of_mem ξ.2)).ne')

theorem continuous_fold : Continuous fold := by
  have h1 := continuous_along
  have h2 := continuous_angle
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact h1
  · exact (continuous_const.sub (h1.pow 2)).sqrt.mul (continuous_cos.comp h2)
  · exact (continuous_const.sub (h1.pow 2)).sqrt.mul (continuous_sin.comp h2)

/-- A point of the hyperbolic plane is determined by its two coordinates. -/
theorem ext_of_along_angle {ξ η : upperSheet 2} (h1 : along ξ = along η)
    (h2 : angle ξ = angle η) : ξ = η := by
  have hξ := ξ.2.2
  have hη := η.2.2
  have e1 : ξ.1 1 = along ξ * ξ.1 0 := (div_mul_cancel₀ _ hξ.ne').symm
  have e2 : η.1 1 = along ξ * η.1 0 := by rw [h1]; exact (div_mul_cancel₀ _ hη.ne').symm
  have h3 : ξ.1 2 / (ξ.1 0 - |ξ.1 1|) = η.1 2 / (η.1 0 - |η.1 1|) :=
    mul_left_cancel₀ pi_pos.ne' h2
  have e3 : ξ.1 2 * η.1 0 = η.1 2 * ξ.1 0 := by
    have k1 := sub_pos.2 (abs_lt_of_mem ξ.2)
    have k2 := sub_pos.2 (abs_lt_of_mem η.2)
    rw [div_eq_div_iff k1.ne' k2.ne', e1, e2, abs_mul, abs_mul, abs_of_pos hξ, abs_of_pos hη] at h3
    have k3 : 0 < 1 - |along ξ| := by
      rw [sub_pos, ← abs_one, ← sq_lt_sq, one_pow]; exact along_sq_lt ξ
    refine mul_left_cancel₀ k3.ne' ?_
    linear_combination h3
  have f1 := ξ.2.1
  have f2 := η.2.1
  rw [minkowskiForm_three] at f1 f2
  have e0 : ξ.1 0 ^ 2 = η.1 0 ^ 2 := by
    have : ξ.1 0 ^ 2 * (-(η.1 0 * η.1 0) + η.1 1 * η.1 1 + η.1 2 * η.1 2) =
        η.1 0 ^ 2 * (-(ξ.1 0 * ξ.1 0) + ξ.1 1 * ξ.1 1 + ξ.1 2 * ξ.1 2) := by
      rw [e1, e2]
      linear_combination (-(ξ.1 2 * η.1 0) - η.1 2 * ξ.1 0) * e3
    rw [f1, f2] at this
    linarith
  have e0' : ξ.1 0 = η.1 0 := (pow_left_inj₀ hξ.le hη.le two_ne_zero).1 e0
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact e0'
  · exact e1.trans ((congrArg (along ξ * ·) e0').trans e2.symm)
  · exact mul_right_cancel₀ hη.ne' (e3.trans (congrArg (η.1 2 * ·) e0'))

/-- The mirror image in the axis. -/
def mirror (ξ : upperSheet 2) : upperSheet 2 :=
  ⟨![ξ.1 0, ξ.1 1, -ξ.1 2], by
    have h := ξ.2
    refine ⟨?_, h.2⟩
    have h1 := h.1
    rw [minkowskiForm_three] at h1 ⊢
    simpa using h1⟩

/-- Two points of the square become the same point of the sphere exactly when they are equal or are
mirror images of each other on the boundary. -/
theorem fold_eq_fold_iff {ξ η : upperSheet 2} (hξ : ξ ∈ square) (hη : η ∈ square) :
    fold ξ = fold η ↔ ξ = η ∨ |angle ξ| = π ∧ η = mirror ξ := by
  have hm : ∀ ζ : upperSheet 2, along (mirror ζ) = along ζ ∧ angle (mirror ζ) = -angle ζ :=
    fun ζ => ⟨rfl, by
      show π * (-ζ.1 2 / (ζ.1 0 - |ζ.1 1|)) = -(π * (ζ.1 2 / (ζ.1 0 - |ζ.1 1|)))
      rw [neg_div, mul_neg]⟩
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ := eq_point_iff.1 h
    have h0 : along ξ = along η := h0
    have h1 : √(1 - along ξ ^ 2) * cos (angle ξ) = √(1 - along η ^ 2) * cos (angle η) := h1
    have h2 : √(1 - along ξ ^ 2) * sin (angle ξ) = √(1 - along η ^ 2) * sin (angle η) := h2
    have hs : √(1 - along η ^ 2) ≠ 0 := (sqrt_pos.2 (sub_pos.2 (along_sq_lt η))).ne'
    rw [h0] at h1 h2
    have h1 := mul_left_cancel₀ hs h1
    have h2 := mul_left_cancel₀ hs h2
    have aξ := abs_angle_le hξ
    have aη := abs_angle_le hη
    have h3 : |angle ξ| = |angle η| := by
      rw [← Real.cos_abs, ← Real.cos_abs (angle η)] at h1
      exact injOn_cos ⟨abs_nonneg _, aξ⟩ ⟨abs_nonneg _, aη⟩ h1
    rcases abs_eq_abs.1 h3 with h4 | h4
    · exact Or.inl (ext_of_along_angle h0 h4)
    · have h5 : sin (angle η) = 0 := by
        rw [h4, sin_neg] at h2
        linarith
      rcases eq_or_ne (angle η) 0 with h6 | h6
      · exact Or.inl (ext_of_along_angle h0 (by rw [h4, h6, neg_zero]))
      · have h7 : |angle η| = π := by
          obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h5
          have hn0 : n ≠ 0 := by rintro rfl; exact h6 (by rw [← hn]; simp)
          refine le_antisymm aη ?_
          rw [← hn, abs_mul, abs_of_pos pi_pos]
          exact le_mul_of_one_le_left pi_pos.le (by exact_mod_cast Int.one_le_abs hn0)
        refine Or.inr ⟨h3.trans h7, ext_of_along_angle (h0.symm.trans (hm ξ).1.symm) ?_⟩
        rw [(hm ξ).2, h4, neg_neg]
  · rintro (rfl | ⟨h, rfl⟩)
    · rfl
    · have h0 : sin (angle ξ) = 0 := by
        rcases abs_eq (pi_pos.le) |>.1 h with h | h <;> rw [h] <;> simp
      refine eq_point_iff.2 ⟨rfl, ?_, ?_⟩
      · show √(1 - along ξ ^ 2) * cos (angle ξ) =
          √(1 - along (mirror ξ) ^ 2) * cos (angle (mirror ξ))
        rw [(hm ξ).1, (hm ξ).2, cos_neg]
      · show √(1 - along ξ ^ 2) * sin (angle ξ) =
          √(1 - along (mirror ξ) ^ 2) * sin (angle (mirror ξ))
        rw [(hm ξ).1, (hm ξ).2, sin_neg, h0, neg_zero]

/-- The point of the hyperbolic plane over the point `(x, y)` of the unit disc. -/
def lift (x y : ℝ) (h : x ^ 2 + y ^ 2 < 1) : upperSheet 2 :=
  ⟨(√(1 - x ^ 2 - y ^ 2))⁻¹ • ![1, x, y], by
    have h0 : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
    refine ⟨?_, by simpa using h0⟩
    rw [minkowskiForm_three]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_two, tail_cons,
      head_cons, mul_one]
    have h1 : (√(1 - x ^ 2 - y ^ 2))⁻¹ ^ 2 * (1 - x ^ 2 - y ^ 2) = 1 := by
      rw [inv_pow, sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    linear_combination -h1⟩

theorem along_lift (x y : ℝ) (h) : along (lift x y h) = x := by
  have h0 : (√(1 - x ^ 2 - y ^ 2))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 (by linarith)).ne'
  show (√(1 - x ^ 2 - y ^ 2))⁻¹ * x / ((√(1 - x ^ 2 - y ^ 2))⁻¹ * 1) = x
  rw [mul_one, mul_div_cancel_left₀ _ h0]

theorem angle_lift (x y : ℝ) (h) : angle (lift x y h) = π * (y / (1 - |x|)) := by
  have h0 : 0 < (√(1 - x ^ 2 - y ^ 2))⁻¹ := inv_pos.2 (sqrt_pos.2 (by linarith))
  show π * ((√(1 - x ^ 2 - y ^ 2))⁻¹ * y /
    ((√(1 - x ^ 2 - y ^ 2))⁻¹ * 1 - |(√(1 - x ^ 2 - y ^ 2))⁻¹ * x|)) = _
  rw [abs_mul, abs_of_pos h0, ← mul_sub, mul_div_mul_left _ _ h0.ne']

theorem lift_mem_square_iff {x y : ℝ} {h} : lift x y h ∈ square ↔ |y| ≤ 1 - |x| := by
  have h0 : 0 < (√(1 - x ^ 2 - y ^ 2))⁻¹ := inv_pos.2 (sqrt_pos.2 (by linarith))
  rw [mem_square_iff]
  show |(√(1 - x ^ 2 - y ^ 2))⁻¹ * y| ≤
    (√(1 - x ^ 2 - y ^ 2))⁻¹ * 1 - |(√(1 - x ^ 2 - y ^ 2))⁻¹ * x| ↔ _
  rw [abs_mul, abs_mul, abs_of_pos h0, ← mul_sub, mul_le_mul_iff_right₀ h0]

/-- Every point of the sphere besides the punctures comes from the square. -/
theorem exists_fold_eq {p : Sphere} (hp : p ∈ pants.carrier) :
    ∃ ξ ∈ square, fold ξ = p := by
  obtain ⟨h1, h2⟩ := mem_carrier.1 hp
  have hs := (mem_sphere_iff p.1).1 p.2
  have ha : p.1 0 ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]) h1
  have ha' : |p.1 0| < 1 := (sq_lt_one_iff_abs_lt_one _).1 ha
  set r := √(1 - p.1 0 ^ 2) with hr
  have hr0 : 0 < r := sqrt_pos.2 (sub_pos.2 ha)
  have hr2 : r ^ 2 = 1 - p.1 0 ^ 2 := sq_sqrt (sub_pos.2 ha).le
  set z : ℂ := ⟨p.1 1, p.1 2⟩ with hz
  have hzn : ‖z‖ = r := by
    rw [hr, Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hzn]; exact hr0.ne')
  set θ := z.arg with hθ
  have hθ' : |θ| ≤ π := Complex.abs_arg_le_pi z
  set y := θ / π * (1 - |p.1 0|) with hy
  have hy' : |y| ≤ 1 - |p.1 0| := by
    rw [hy, abs_mul, abs_of_pos (sub_pos.2 ha'), abs_div, abs_of_pos pi_pos]
    exact mul_le_of_le_one_left (sub_pos.2 ha').le ((div_le_one pi_pos).2 hθ')
  have hd : p.1 0 ^ 2 + y ^ 2 < 1 := by
    rw [← sq_abs, ← sq_abs y]
    rcases eq_or_ne (p.1 0) 0 with h0 | h0
    · have : |θ| ≠ π := fun h => h2 ⟨h0, by
        have e1 := Complex.cos_arg hz0
        rw [← hθ, ← Real.cos_abs, h, Real.cos_pi, hzn, eq_div_iff hr0.ne', hr, h0] at e1
        simpa using e1.symm⟩
      have h3 : |y| < 1 := by
        rw [hy, h0, abs_zero, sub_zero, mul_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos]
        exact lt_of_le_of_ne hθ' this
      rw [h0, abs_zero]
      nlinarith [abs_nonneg y]
    · have := abs_pos.2 h0
      nlinarith [abs_nonneg y]
  refine ⟨lift (p.1 0) y hd, lift_mem_square_iff.2 hy', (eq_point_iff.2 ?_).symm⟩
  have e : angle (lift (p.1 0) y hd) = θ := by
    rw [angle_lift, hy, mul_div_cancel_right₀ _ (sub_pos.2 ha').ne', mul_div_cancel₀ _ pi_pos.ne']
  rw [e, along_lift, ← hr, hθ, Complex.cos_arg hz0, Complex.sin_arg, hzn,
    mul_div_cancel₀ _ hr0.ne', mul_div_cancel₀ _ hr0.ne']
  exact ⟨rfl, rfl, rfl⟩

/-- The square becomes the sphere without its punctures. -/
def foldSquare (ξ : square) : pants.carrier := ⟨fold ξ.1, fold_mem ξ.2⟩

theorem surjective_foldSquare : Function.Surjective foldSquare := fun p => by
  obtain ⟨ξ, hξ, h⟩ := exists_fold_eq p.2
  exact ⟨⟨ξ, hξ⟩, Subtype.ext h⟩

theorem isClosed_square : IsClosed square := by
  have h : ∀ i, Continuous fun ξ : upperSheet 2 => ξ.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  exact (isClosed_le (h 2).abs ((h 0).sub (h 1))).inter (isClosed_le (h 2).abs ((h 0).add (h 1)))

/-- The points of the hyperbolic plane at a bounded height form a compact set. -/
theorem isCompact_height_le (M : ℝ) : IsCompact {ξ : upperSheet 2 | ξ.1 0 ≤ M} := by
  rw [IsInducing.subtypeVal.isCompact_iff]
  have h : Subtype.val '' {ξ : upperSheet 2 | ξ.1 0 ≤ M} =
      {x : Fin 3 → ℝ | minkowskiForm x x = -1 ∧ 0 ≤ x 0 ∧ x 0 ≤ M} := by
    ext x
    constructor
    · rintro ⟨ξ, h, rfl⟩
      exact ⟨ξ.2.1, ξ.2.2.le, h⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨x, h1, h2.lt_of_ne fun h => ?_⟩, h3, rfl⟩
      rw [minkowskiForm_three, ← h] at h1
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [h]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [minkowskiForm_three]
    exact (isClosed_eq (f := fun x : Fin 3 → ℝ => -(x 0 * x 0) + x 1 * x 1 + x 2 * x 2)
      (by fun_prop) continuous_const).inter ((isClosed_le continuous_const
      (continuous_apply (0 : Fin 3))).inter (isClosed_le (continuous_apply 0) continuous_const))
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨|M|, fun x ⟨h1, h2, h3⟩ => ?_⟩
    rw [minkowskiForm_three] at h1
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    have h4 : x 0 ≤ |M| := h3.trans (le_abs_self M)
    intro i
    rw [Real.norm_eq_abs]
    refine le_trans (abs_le_of_sq_le_sq ?_ h2) h4
    fin_cases i
    · exact le_rfl
    · show x 1 ^ 2 ≤ x 0 ^ 2
      nlinarith [sq_nonneg (x 2)]
    · show x 2 ^ 2 ≤ x 0 ^ 2
      nlinarith [sq_nonneg (x 1)]

/-- The height of a point of the square in terms of its image on the sphere. -/
def depth (p : pants.carrier) : ℝ :=
  1 - p.1.1 0 ^ 2 - (arccos (p.1.1 1 / √(1 - p.1.1 0 ^ 2)) / π * (1 - |p.1.1 0|)) ^ 2

theorem continuous_depth : Continuous depth := by
  have h : ∀ i, Continuous fun p : pants.carrier => p.1.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_subtype_val)
  have h0 : ∀ p : pants.carrier, √(1 - p.1.1 0 ^ 2) ≠ 0 := fun p => by
    have hs := (mem_sphere_iff p.1.1).1 p.1.2
    refine (sqrt_pos.2 (sub_pos.2 (lt_of_le_of_ne ?_ (mem_carrier.1 p.2).1))).ne'
    nlinarith [sq_nonneg (p.1.1 1), sq_nonneg (p.1.1 2)]
  exact (continuous_const.sub ((h 0).pow 2)).sub ((((continuous_arccos.comp ((h 1).div
    (continuous_const.sub ((h 0).pow 2)).sqrt h0)).div_const π).mul
    (continuous_const.sub (h 0).abs)).pow 2)

theorem depth_foldSquare (ξ : square) : depth (foldSquare ξ) * ξ.1.1 0 ^ 2 = 1 := by
  have hξ := ξ.1.2.2
  have hs : 0 < √(1 - along ξ.1 ^ 2) := sqrt_pos.2 (sub_pos.2 (along_sq_lt ξ.1))
  show (1 - along ξ.1 ^ 2 - (arccos (√(1 - along ξ.1 ^ 2) * cos (angle ξ.1) /
    √(1 - along ξ.1 ^ 2)) / π * (1 - |along ξ.1|)) ^ 2) * ξ.1.1 0 ^ 2 = 1
  rw [mul_div_cancel_left₀ _ hs.ne', ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) (abs_angle_le ξ.2)]
  have h1 : |angle ξ.1| / π * (1 - |along ξ.1|) = |ξ.1.1 2| / ξ.1.1 0 := by
    have k := sub_pos.2 (abs_lt_of_mem ξ.1.2)
    rw [angle, along, abs_mul, abs_of_pos pi_pos, mul_div_cancel_left₀ _ pi_pos.ne', abs_div,
      abs_div, abs_of_pos k, abs_of_pos hξ]
    field_simp
  have h2 := ξ.1.2.1
  rw [minkowskiForm_three] at h2
  rw [h1, div_pow, sq_abs, along, div_pow]
  field_simp
  linarith

theorem isClosedMap_foldSquare : IsClosedMap foldSquare := by
  have hc : Continuous foldSquare :=
    (continuous_fold.comp continuous_subtype_val).subtype_mk _
  refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [preimage_empty]
    exact isCompact_empty
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne continuous_depth.continuousOn
  obtain ⟨η, rfl⟩ := surjective_foldSquare p
  have hη := depth_foldSquare η
  have h0 : 0 < depth (foldSquare η) :=
    (pos_iff_pos_of_mul_pos (by rw [hη]; exact one_pos)).2 (pow_pos η.1.2.2 2)
  refine ((isClosed_square.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_height_le (η.1.1 0))).of_isClosed_subset (hK.isClosed.preimage hc) fun ξ hξ => ?_)
  show ξ.1.1 0 ≤ η.1.1 0
  refine (pow_le_pow_iff_left₀ ξ.1.2.2.le η.1.2.2.le two_ne_zero).1 ?_
  have h1 : depth (foldSquare η) ≤ depth (foldSquare ξ) := hmin hξ
  refine le_of_mul_le_mul_left ?_ h0
  rw [hη, ← depth_foldSquare ξ]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem isQuotientMap_foldSquare : IsQuotientMap foldSquare :=
  isClosedMap_foldSquare.isQuotientMap
    ((continuous_fold.comp continuous_subtype_val).subtype_mk _) surjective_foldSquare

/-- The points of a quotient of the hyperbolic plane are the orbits. -/
theorem mk_eq_mk_iff {Γ : Subgroup (isometryGroup 2)} {ξ η : upperSheet 2} :
    Quot.mk (fun x y : upperSheet 2 => ∃ γ ∈ Γ, (γ.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1 = y.1) ξ =
      Quot.mk _ η ↔ ∃ γ ∈ Γ, (γ.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ.1 = η.1 := by
  have h : Equivalence fun x y : upperSheet 2 =>
      ∃ γ ∈ Γ, (γ.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1 = y.1 :=
    { refl := fun x => ⟨1, one_mem _, one_mulVec _⟩
      symm := by
        rintro x y ⟨γ, hγ, h⟩
        refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
        rw [← h, mulVec_mulVec, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
        exact one_mulVec _
      trans := by
        rintro x y z ⟨γ, hγ, h⟩ ⟨γ', hγ', h'⟩
        exact ⟨γ' * γ, mul_mem hγ' hγ, by rw [← h', ← h, mulVec_mulVec]; rfl⟩ }
  rw [Quot.eq, h.eqvGen_iff]

/-- The quotient of the hyperbolic plane by the level two group. -/
abbrev Quotient : Type := Quot fun x y : upperSheet 2 => ∃ γ ∈ gamma2,
  (γ.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.1 = y.1

theorem mk_eq_mk_iff_fold {ξ η : upperSheet 2} (hξ : ξ ∈ square) (hη : η ∈ square) :
    (Quot.mk _ ξ : Quotient) = Quot.mk _ η ↔ fold ξ = fold η := by
  have h0 := sub_pos.2 (abs_lt_of_mem ξ.2)
  have hb : |angle ξ| = π ↔ |ξ.1 2| = ξ.1 0 - |ξ.1 1| := by
    rw [angle, abs_mul, abs_of_pos pi_pos, mul_eq_left₀ pi_pos.ne', abs_div, abs_of_pos h0,
      div_eq_one_iff_eq h0.ne']
  rw [fold_eq_fold_iff hξ hη, mk_eq_mk_iff, hb]
  constructor
  · rintro ⟨γ, ⟨k, rfl⟩, h⟩
    rw [isoHom_mulVec] at h
    rcases reduced_pair ((mem_upperSheet_iff _).1 ξ.2) hξ.1 hξ.2 k (by rw [h]; exact hη.1)
      (by rw [h]; exact hη.2) with h1 | ⟨h1, h2⟩
    · exact Or.inl (Subtype.ext (h1.symm.trans h))
    · refine Or.inr ⟨?_, Subtype.ext (h.symm.trans h1)⟩
      have h3 := (mem_square_iff ξ).1 hξ
      rcases abs_cases (ξ.1 1) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] at h3 ⊢ <;>
        rcases h2 with h2 | h2 <;> linarith
  · rintro (rfl | ⟨h, rfl⟩)
    · exact ⟨1, one_mem _, one_mulVec _⟩
    · have key : ∃ k : level2, sphereAction.toHom k ξ.1 = (mirror ξ).1 := by
        rcases abs_cases (ξ.1 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h <;>
          rcases abs_cases (ξ.1 2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h
        · refine ⟨uM, ?_⟩
          rw [uM, apply_mk]
          funext i
          fin_cases i <;> simp [sv, mirror] <;> linarith
        · refine ⟨uP, ?_⟩
          rw [uP, apply_mk]
          funext i
          fin_cases i <;> simp [sv, mirror] <;> linarith
        · refine ⟨lM, ?_⟩
          rw [lM, apply_mk]
          funext i
          fin_cases i <;> simp [sv, mirror] <;> linarith
        · refine ⟨lP, ?_⟩
          rw [lP, apply_mk]
          funext i
          fin_cases i <;> simp [sv, mirror] <;> linarith
      obtain ⟨k, hk⟩ := key
      exact ⟨isoHom k, ⟨k, rfl⟩, by rw [isoHom_mulVec, hk]⟩

/-- The image of a point of the hyperbolic plane under an element of the level two group. -/
def act (k : level2) (ξ : upperSheet 2) : upperSheet 2 :=
  ⟨sphereAction.toHom k ξ.1,
    (mem_upperSheet_iff _).2 (sphereAction.apply_mem k _ ((mem_upperSheet_iff _).1 ξ.2))⟩

theorem mk_act (k : level2) (ξ : upperSheet 2) :
    (Quot.mk _ (act k ξ) : Quotient) = Quot.mk _ ξ :=
  (mk_eq_mk_iff (Γ := gamma2).2 ⟨isoHom k, ⟨k, rfl⟩, isoHom_mulVec k _⟩).symm

theorem continuous_act (k : level2) : Continuous (act k) := by
  refine Continuous.subtype_mk ?_ _
  simp only [← isoHom_mulVec]
  exact Continuous.matrix_mulVec continuous_const continuous_subtype_val

/-- The images of the square under the group are locally finite. -/
theorem locallyFinite_act : LocallyFinite fun k : level2 => act k ⁻¹' square := by
  intro ξ
  have h : Continuous fun η : upperSheet 2 => η.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  refine ⟨{η | η.1 0 < ξ.1 0 + 1}, (isOpen_lt h continuous_const).mem_nhds
    (show ξ.1 0 < ξ.1 0 + 1 from lt_add_one _), ?_⟩
  refine (finite_of_bound (2 * (ξ.1 0 + 1))).subset ?_
  rintro k ⟨η, h1, h2⟩
  have h2 : η.1 0 < ξ.1 0 + 1 := h2
  have h3 := rows_ge k⁻¹ h1.1 h1.2
  have h4 : sphereAction.toHom k⁻¹ (act k η).1 = η.1 := inv_toHom_apply k η.1
  rw [h4] at h3
  refine abs_ent_le k ((mem_upperSheet_iff _).1 η.2) h2.le ?_
  rw [← sphereAction_apply]
  have h5 : (act k η).1 0 = sphereAction.toHom k η.1 0 := rfl
  linarith [h3.1, h3.2]

/-- The square maps onto the quotient of the hyperbolic plane, which has the quotient topology. -/
theorem isQuotientMap_mk : IsQuotientMap fun ξ : square => (Quot.mk _ ξ.1 : Quotient) := by
  have hc : Continuous fun ξ : square => (Quot.mk _ ξ.1 : Quotient) :=
    continuous_quot_mk.comp continuous_subtype_val
  refine isQuotientMap_iff_isClosed.2 ⟨fun p => ?_, fun A => ⟨fun h => h.preimage hc, fun h => ?_⟩⟩
  · obtain ⟨ξ, rfl⟩ := Quot.exists_rep p
    obtain ⟨k, h1, h2⟩ := exists_reduced ((mem_upperSheet_iff _).1 ξ.2)
    exact ⟨⟨act k ξ, h1, h2⟩, mk_act k ξ⟩
  · have h1 : IsClosed (square ∩ Quot.mk _ ⁻¹' A) := by
      have := isClosed_square.isClosedEmbedding_subtypeVal.isClosedMap _ h
      rwa [← Subtype.image_preimage_coe]
    have h2 : Quot.mk _ ⁻¹' A = ⋃ k, act k ⁻¹' (square ∩ Quot.mk _ ⁻¹' A) := by
      ext ξ
      rw [mem_iUnion]
      constructor
      · intro hξ
        obtain ⟨k, h3⟩ := exists_reduced ((mem_upperSheet_iff _).1 ξ.2)
        exact ⟨k, h3, by rw [mem_preimage, mk_act]; exact hξ⟩
      · rintro ⟨k, -, hk⟩
        rwa [mem_preimage, mk_act] at hk
    rw [← isQuotientMap_quot_mk.isClosed_preimage, h2]
    exact (locallyFinite_act.subset fun k => preimage_mono inter_subset_left).isClosed_iUnion
      fun k => h1.preimage (continuous_act k)

/-- `foldSquare` as a continuous map. -/
def foldMap : C(square, pants.carrier) := ⟨foldSquare, isQuotientMap_foldSquare.continuous⟩

/-- The map from the square to the quotient of the hyperbolic plane. -/
def orbitMap : C(square, Quotient) := ⟨fun ξ => Quot.mk _ ξ.1, isQuotientMap_mk.continuous⟩

theorem orbitMap_eq_iff {ξ η : square} : orbitMap ξ = orbitMap η ↔ foldMap ξ = foldMap η :=
  (mk_eq_mk_iff_fold ξ.2 η.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The map from the thrice-punctured sphere to the quotient of the hyperbolic plane. -/
def toQuotient : C(pants.carrier, Quotient) :=
  IsQuotientMap.lift (f := foldMap) isQuotientMap_foldSquare orbitMap
    fun _ _ h => orbitMap_eq_iff.2 h

/-- The map from the quotient of the hyperbolic plane to the thrice-punctured sphere. -/
def ofQuotient : C(Quotient, pants.carrier) :=
  IsQuotientMap.lift (f := orbitMap) isQuotientMap_mk foldMap
    fun _ _ h => orbitMap_eq_iff.1 h

theorem toQuotient_foldSquare (ξ : square) : toQuotient (foldSquare ξ) = Quot.mk _ ξ.1 :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := foldMap) isQuotientMap_foldSquare orbitMap
    fun _ _ h => orbitMap_eq_iff.2 h) ξ

theorem ofQuotient_mk (ξ : square) : ofQuotient (Quot.mk _ ξ.1) = foldSquare ξ :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp (f := orbitMap) isQuotientMap_mk foldMap
    fun _ _ h => orbitMap_eq_iff.1 h) ξ

/-- The thrice-punctured sphere is the quotient of the hyperbolic plane by the level two group. -/
def marking : pants.carrier ≃ₜ Quotient where
  toFun := toQuotient
  invFun := ofQuotient
  left_inv p := by
    obtain ⟨ξ, rfl⟩ := surjective_foldSquare p
    rw [toQuotient_foldSquare, ofQuotient_mk]
  right_inv p := by
    obtain ⟨ξ, rfl⟩ := isQuotientMap_mk.surjective p
    rw [ofQuotient_mk, toQuotient_foldSquare]

theorem marking_foldSquare (ξ : square) : marking (foldSquare ξ) = Quot.mk _ ξ.1 :=
  toQuotient_foldSquare ξ

end ComplementaryLemmas.ThricePunctured
