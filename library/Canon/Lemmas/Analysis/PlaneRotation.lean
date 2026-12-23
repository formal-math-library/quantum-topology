/-
Rotations in a plane of a real inner product space, and smooth paths of rotations.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Plane rotations in an inner product space

For an orthonormal pair `a`, `b` in a real inner product space, `planeRotation a b φ` rotates the
plane spanned by `a` and `b` by the angle `φ` and fixes its orthogonal complement.  These maps are
linear isometries, compose by adding angles and depend smoothly on the angle.

The main result, `exists_rotation_path`, joins the identity to a rotation carrying a given unit
vector `p` to a given unit vector `N` (not antipodal to `p`) by a smooth path of linear isometries
that moves `N` by at most `‖p - N‖`.  It is the tool for putting links in a sphere in general
position with respect to a point.
-/

open Set
open scoped InnerProductSpace ContDiff

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rotation by the angle `φ` in the plane spanned by an orthonormal pair `a`, `b`, turning `a`
towards `b`, and the identity on the orthogonal complement of that plane. (For a pair that is not
orthonormal the formula still defines a continuous linear map, of no geometric meaning.) -/
noncomputable def planeRotation (a b : E) (φ : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E
    + (Real.cos φ - 1) • ((innerSL ℝ a).smulRight a + (innerSL ℝ b).smulRight b)
    + Real.sin φ • ((innerSL ℝ a).smulRight b - (innerSL ℝ b).smulRight a)

/-- The plane rotation in coordinates: the components of `x` along `a` and `b` are rotated, the
rest of `x` is kept. -/
theorem planeRotation_apply (a b : E) (φ : ℝ) (x : E) :
    planeRotation a b φ x = x + (Real.cos φ - 1) • (⟪a, x⟫_ℝ • a + ⟪b, x⟫_ℝ • b)
      + Real.sin φ • (⟪a, x⟫_ℝ • b - ⟪b, x⟫_ℝ • a) := by
  simp [planeRotation]

/-- The rotation by the angle zero is the identity. -/
@[simp] theorem planeRotation_zero (a b : E) : planeRotation a b 0 = ContinuousLinearMap.id ℝ E := by
  ext x
  simp [planeRotation_apply]

variable {a b : E}

/-- A plane rotation turns the first vector of the pair towards the second. -/
theorem planeRotation_left (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ) :
    planeRotation a b φ a = Real.cos φ • a + Real.sin φ • b := by
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, hab]
  rw [planeRotation_apply, haa, hba]
  module

/-- A plane rotation turns the second vector of the pair away from the first. -/
theorem planeRotation_right (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ) :
    planeRotation a b φ b = -Real.sin φ • a + Real.cos φ • b := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  rw [planeRotation_apply, hbb, hab]
  module

/-- Rotations in a fixed plane compose by adding their angles. -/
theorem planeRotation_comp (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ ψ : ℝ) (x : E) :
    planeRotation a b φ (planeRotation a b ψ x) = planeRotation a b (φ + ψ) x := by
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, hab]
  simp only [planeRotation_apply, inner_add_right, inner_sub_right, inner_smul_right, haa, hbb,
    hab, hba, Real.cos_add, Real.sin_add]
  match_scalars <;> ring

/-- A plane rotation preserves inner products. -/
theorem inner_planeRotation (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ) (x y : E) :
    ⟪planeRotation a b φ x, planeRotation a b φ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, hab]
  have hxa : ⟪x, a⟫_ℝ = ⟪a, x⟫_ℝ := real_inner_comm _ _
  have hxb : ⟪x, b⟫_ℝ = ⟪b, x⟫_ℝ := real_inner_comm _ _
  simp only [planeRotation_apply, inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
    inner_sub_right, inner_smul_right, haa, hbb, hab, hba, hxa, hxb, conj_trivial]
  have h := Real.cos_sq_add_sin_sq φ
  linear_combination (⟪a, x⟫_ℝ * ⟪a, y⟫_ℝ + ⟪b, x⟫_ℝ * ⟪b, y⟫_ℝ) * h

/-- A plane rotation preserves norms. -/
theorem norm_planeRotation (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ) (x : E) :
    ‖planeRotation a b φ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_planeRotation ha hb hab]

/-- A plane rotation depends smoothly on the angle and the point jointly. -/
theorem contDiff_planeRotation (a b : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : ℝ × E => planeRotation a b q.1 q.2 := by
  simp only [planeRotation_apply]
  have ha : ContDiff ℝ n fun q : ℝ × E => ⟪a, q.2⟫_ℝ := contDiff_const.inner ℝ contDiff_snd
  have hb : ContDiff ℝ n fun q : ℝ × E => ⟪b, q.2⟫_ℝ := contDiff_const.inner ℝ contDiff_snd
  have hc : ContDiff ℝ n fun q : ℝ × E => Real.cos q.1 := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ n fun q : ℝ × E => Real.sin q.1 := Real.contDiff_sin.comp contDiff_fst
  exact (contDiff_snd.add ((hc.sub contDiff_const).smul
    ((ha.smul contDiff_const).add (hb.smul contDiff_const)))).add
    (hs.smul ((ha.smul contDiff_const).sub (hb.smul contDiff_const)))

/-- The rotation by `φ` in the plane of an orthonormal pair, as a linear isometric equivalence;
its inverse is the rotation by `-φ`. -/
noncomputable def planeRotationEquiv (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0)
    (φ : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun := planeRotation a b φ
  invFun := planeRotation a b (-φ)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by rw [planeRotation_comp ha hb hab, neg_add_cancel, planeRotation_zero]; rfl
  right_inv x := by rw [planeRotation_comp ha hb hab, add_neg_cancel, planeRotation_zero]; rfl
  norm_map' := norm_planeRotation ha hb hab φ

/-- The underlying map of the isometric equivalence is the plane rotation. -/
@[simp] theorem planeRotationEquiv_apply (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ)
    (x : E) : planeRotationEquiv a b ha hb hab φ x = planeRotation a b φ x :=
  rfl

/-- The inverse of the rotation by `φ` is the rotation by `-φ`. -/
@[simp] theorem planeRotationEquiv_symm_apply (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (φ : ℝ)
    (x : E) : (planeRotationEquiv a b ha hb hab φ).symm x = planeRotation a b (-φ) x :=
  rfl

/-- Two unit vectors `N`, `p` that are neither equal nor antipodal span a plane: `p` is
`cos θ • N + sin θ • b` for a unit vector `b` orthogonal to `N` and an angle `θ` in `[0, π]`. -/
theorem exists_angle_of_unit {N p : E} (hN : ‖N‖ = 1) (hp : ‖p‖ = 1) (hpN : p ≠ -N)
    (hpN' : p ≠ N) :
    ∃ b : E, ∃ θ : ℝ, ‖b‖ = 1 ∧ ⟪N, b⟫_ℝ = 0 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
      p = Real.cos θ • N + Real.sin θ • b := by
  -- `c` is the cosine of the angle between `p` and `N`, `v` the part of `p` orthogonal to `N`
  have hNN : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpNc : ⟪p, N⟫_ℝ = ⟪N, p⟫_ℝ := real_inner_comm _ _
  have hNv : ⟪N, p - ⟪N, p⟫_ℝ • N⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, hNN, mul_one, sub_self]
  have hvv : ⟪p - ⟪N, p⟫_ℝ • N, p - ⟪N, p⟫_ℝ • N⟫_ℝ = 1 - ⟪N, p⟫_ℝ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hNN, hpp, hpNc,
      conj_trivial]
    ring
  have hc_le : ⟪N, p⟫_ℝ ≤ 1 := by
    have := real_inner_le_norm N p
    rwa [hN, hp, one_mul] at this
  have hc_ge : -1 ≤ ⟪N, p⟫_ℝ := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm N p)
    rwa [hN, hp, one_mul] at this
  have hv0 : p - ⟪N, p⟫_ℝ • N ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hvv
    have hpcN : p = ⟪N, p⟫_ℝ • N := by rwa [sub_eq_zero] at h0
    rcases eq_or_eq_neg_of_sq_eq_sq (⟪N, p⟫_ℝ) 1 (by rw [one_pow]; linarith) with h | h
    · exact hpN' (by rw [hpcN, h, one_smul])
    · exact hpN (by rw [hpcN, h, neg_one_smul])
  have hvpos : 0 < ‖p - ⟪N, p⟫_ℝ • N‖ := norm_pos_iff.2 hv0
  have hvnorm : ‖p - ⟪N, p⟫_ℝ • N‖ = Real.sqrt (1 - ⟪N, p⟫_ℝ ^ 2) := by
    rw [← hvv, real_inner_self_eq_norm_sq, Real.sqrt_sq hvpos.le]
  refine ⟨‖p - ⟪N, p⟫_ℝ • N‖⁻¹ • (p - ⟪N, p⟫_ℝ • N), Real.arccos ⟪N, p⟫_ℝ, ?_, ?_,
    Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  · rw [inner_smul_right, hNv, mul_zero]
  · rw [Real.cos_arccos hc_ge hc_le, Real.sin_arccos, ← hvnorm, smul_smul,
      mul_inv_cancel₀ hvpos.ne', one_smul]
    abel

/-- **A smooth path of rotations carrying one unit vector to another.** For unit vectors `p` and
`N` that are not antipodal there is a family `R s` of linear isometries of the space, smooth in
`(s, x)` together with its inverse family, starting at the identity, with `R 1 p = N`, and such
that for `0 ≤ s ≤ 1` the point `(R s)⁻¹ N` stays within distance `‖p - N‖` of `N`. -/
theorem exists_rotation_path {N p : E} (hN : ‖N‖ = 1) (hp : ‖p‖ = 1) (hpN : p ≠ -N) :
    ∃ R : ℝ → E ≃ₗᵢ[ℝ] E, R 0 = LinearIsometryEquiv.refl ℝ E ∧ R 1 p = N ∧
      (ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2) ∧
      (ContDiff ℝ ∞ fun q : ℝ × E => (R q.1).symm q.2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖(R s).symm N - N‖ ≤ ‖p - N‖ := by
  by_cases hpN' : p = N
  · refine ⟨fun _ => LinearIsometryEquiv.refl ℝ E, rfl, hpN', contDiff_snd, contDiff_snd, ?_⟩
    intro s _
    show ‖N - N‖ ≤ ‖p - N‖
    simp
  obtain ⟨b, θ, hbn, hNb, hθ0, hθπ, hpdecomp⟩ := exists_angle_of_unit hN hp hpN hpN'
  have hNN : ⟪N, N⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN, one_pow]
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hbn, one_pow]
  have hbN : ⟪b, N⟫_ℝ = 0 := by rw [real_inner_comm, hNb]
  refine ⟨fun s => planeRotationEquiv N b hN hbn hNb (-(s * θ)), ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp
  · simp only [planeRotationEquiv_apply, one_mul]
    rw [hpdecomp, map_add, map_smul, map_smul, planeRotation_left hN hNb,
      planeRotation_right hbn hNb, Real.cos_neg, Real.sin_neg, neg_neg]
    have h := Real.cos_sq_add_sin_sq θ
    match_scalars
    · linear_combination h
    · ring
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × E => (-(q.1 * θ), q.2) :=
      ((contDiff_fst.mul contDiff_const).neg).prodMk contDiff_snd
    have h2 := (contDiff_planeRotation N b (n := ∞)).comp h1
    have h3 : (fun q : ℝ × E => planeRotationEquiv N b hN hbn hNb (-(q.1 * θ)) q.2)
        = fun q : ℝ × E => planeRotation N b (-(q.1 * θ)) q.2 := by
      funext q
      rw [planeRotationEquiv_apply]
    rw [h3]
    exact h2
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × E => (q.1 * θ, q.2) :=
      (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
    have h2 := (contDiff_planeRotation N b (n := ∞)).comp h1
    have h3 : (fun q : ℝ × E => (planeRotationEquiv N b hN hbn hNb (-(q.1 * θ))).symm q.2)
        = fun q : ℝ × E => planeRotation N b (q.1 * θ) q.2 := by
      funext q
      rw [planeRotationEquiv_symm_apply, neg_neg]
    rw [h3]
    exact h2
  · intro s hs
    simp only [planeRotationEquiv_symm_apply, neg_neg]
    rw [planeRotation_left hN hNb]
    have hmono : Real.cos θ ≤ Real.cos (s * θ) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hs.1 hθ0) hθπ
      exact mul_le_of_le_one_left hθ0 hs.2
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    have e1 : ⟪Real.cos (s * θ) • N + Real.sin (s * θ) • b - N,
        Real.cos (s * θ) • N + Real.sin (s * θ) • b - N⟫_ℝ = 2 - 2 * Real.cos (s * θ) := by
      simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
        inner_sub_right, inner_smul_right, hNN, hbb, hNb, hbN, conj_trivial]
      have h := Real.cos_sq_add_sin_sq (s * θ)
      linear_combination h
    have e2 : ⟪p - N, p - N⟫_ℝ = 2 - 2 * Real.cos θ := by
      rw [hpdecomp]
      simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_add_right,
        inner_sub_right, inner_smul_right, hNN, hbb, hNb, hbN, conj_trivial]
      have h := Real.cos_sq_add_sin_sq θ
      linear_combination h
    rw [e1, e2]
    linarith

end InnerProductGeometry
