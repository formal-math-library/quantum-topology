import Canon.Geometry.Manifold.Corners.NondegenerateCritical
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.QuadrantCritical
import Canon.Manifold.Morse

/-!
# Tests for non-degenerate critical points on a manifold with corners

The tests run on the quadrant `ℝ^n_+` with its identity chart, for restrictions of functions on
`ℝ^n`, and on quadratic polynomials at the corner, on an edge and in the interior of `ℝ²_+`.
-/

namespace NondegenerateCriticalSanity

open Set Manifold Manifold.QuadrantModel
open scoped Manifold ContDiff

variable {n : ℕ}

/-- On the quadrant `ℝ^n_+` with its identity chart, for the restriction of a function `F` on
`ℝ^n`: the point `p` is a non-degenerate critical point when it is critical and `D²F(p)` is
non-degenerate on the set `K` of the `v` with `DF(p) v = 0` and `v_i = 0` for the `i` with
`p_i = 0` and `∂_i F(p) ≠ 0`. -/
theorem isNondegenerate_comp_val_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Differentiable ℝ F) (p : EuclideanQuadrant n)
    (hF2 : DifferentiableAt ℝ (fderiv ℝ F) p.1) :
    IsNondegenerateCornerCriticalPoint n (fun q : EuclideanQuadrant n => F q.1) p ↔
      IsConeCriticalPoint (modelWithCornersEuclideanQuadrant n)
          (fun q : EuclideanQuadrant n => F q.1) p ∧
        ∀ v : EuclideanSpace ℝ (Fin n),
          (fderiv ℝ F p.1 v = 0 ∧ ∀ i, p.1 i = 0 →
            fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → v i = 0) →
          (∀ w : EuclideanSpace ℝ (Fin n),
            (fderiv ℝ F p.1 w = 0 ∧ ∀ i, p.1 i = 0 →
              fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → w i = 0) →
            fderiv ℝ (fderiv ℝ F) p.1 v w = 0) → v = 0 := by
  have hx : p.1 ∈ range (modelWithCornersEuclideanQuadrant n) := mem_range_self p
  have h1 := fderivWithin_model hF hx
  have h2 := fderivWithin_fderivWithin_model hF hx hF2
  unfold IsNondegenerateCornerCriticalPoint
  refine and_congr Iff.rfl ?_
  simp only [chartedSpaceSelf_atlas, forall_eq, OpenPartialHomeomorph.refl_source, mem_univ,
    forall_true_left]
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, h1, h2,
    mem_ofPred_eq, and_imp]

/-- The quadratic polynomial `a x + b y + c x² + d x y + e y²` on the quadrant `ℝ²_+`. -/
def quadOn (a b c d e : ℝ) (q : EuclideanQuadrant 2) : ℝ :=
  a * q.1 0 + b * q.1 1 + c * q.1 0 ^ 2 + d * (q.1 0 * q.1 1) + e * q.1 1 ^ 2

/-- Non-degeneracy at the corner `0` of `ℝ²_+` of the polynomial `a x + b y + c x² + d x y + e y²`,
in coordinates: `K` is cut out by `v₀ = 0` if `a ≠ 0` and `v₁ = 0` if `b ≠ 0`, and the Hessian is
`(2c v₀ + d v₁) w₀ + (d v₀ + 2e v₁) w₁`. -/
theorem isNondegenerate_quadOn_zero_iff (a b c d e : ℝ) :
    IsNondegenerateCornerCriticalPoint 2 (quadOn a b c d e) 0 ↔
      ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) ∧
        ∀ v : EuclideanSpace ℝ (Fin 2), ((a ≠ 0 → v 0 = 0) ∧ (b ≠ 0 → v 1 = 0)) →
          (∀ w : EuclideanSpace ℝ (Fin 2), ((a ≠ 0 → w 0 = 0) ∧ (b ≠ 0 → w 1 = 0)) →
            (2 * c * v 0 + d * v 1) * w 0 + (d * v 0 + 2 * e * v 1) * w 1 = 0) → v = 0 := by
  have h := isNondegenerate_comp_val_iff (differentiable_quad a b c d e) (0 : EuclideanQuadrant 2)
    (hasFDerivAt_fderiv_quad a b c d e _).differentiableAt
  have h0 : ∀ i : Fin 2, (0 : EuclideanQuadrant 2).1 i = 0 := fun i => rfl
  have hs := fderiv_quad_single a b c d e (0 : EuclideanQuadrant 2).1
  have hK : ∀ v : EuclideanSpace ℝ (Fin 2),
      (fderiv ℝ (quad a b c d e) (0 : EuclideanQuadrant 2).1 v = 0 ∧
        ∀ i, (0 : EuclideanQuadrant 2).1 i = 0 →
          fderiv ℝ (quad a b c d e) (0 : EuclideanQuadrant 2).1 (EuclideanSpace.single i 1) ≠ 0 →
            v i = 0) ↔ ((a ≠ 0 → v 0 = 0) ∧ (b ≠ 0 → v 1 = 0)) := by
    intro v
    simp only [h0, forall_true_left, Fin.forall_fin_two, hs.1, hs.2, mul_zero, add_zero]
    refine and_iff_right_of_imp fun hv => ?_
    rw [clm_apply_eq_sum, Fin.sum_univ_two, hs.1, hs.2]
    simp only [h0, mul_zero, add_zero]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, hv.1, hv.2]
  rw [show quadOn a b c d e = fun q : EuclideanQuadrant 2 => quad a b c d e q.1 from rfl, h,
    isConeCriticalPoint_quad_zero_iff]
  simp only [hK, fderiv_fderiv_quad_apply]

/-- `K_p = ker df_p` when `J` has at most one element (for the restriction of `F` to `ℝ^n_+`):
then the notion agrees with the one that restricts the Hessian to `ker df_p`, the form printed
by Lauda–Pfeiffer. -/
theorem isNondegenerateCorner_iff_isNondegenerateCone_of_subsingleton
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Differentiable ℝ F) (p : EuclideanQuadrant n)
    (hF2 : DifferentiableAt ℝ (fderiv ℝ F) p.1)
    (hJ : {i | p.1 i = 0 ∧ fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0}.Subsingleton) :
    IsNondegenerateCornerCriticalPoint n (fun q : EuclideanQuadrant n => F q.1) p ↔
      HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant n)
        (fun q : EuclideanQuadrant n => F q.1) p := by
  rw [isNondegenerate_comp_val_iff hF p hF2, isNondegenerateCone_comp_val_iff hF p hF2]
  refine and_congr_right fun hc => ?_
  have hint := ((isConeCriticalPoint_comp_val_iff p (hF p.1)).1 hc).1
  have hK : ∀ v : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ F p.1 v = 0 ∧ ∀ i, p.1 i = 0 →
        fderiv ℝ F p.1 (EuclideanSpace.single i 1) ≠ 0 → v i = 0) ↔ fderiv ℝ F p.1 v = 0 := by
    intro v
    refine and_iff_left_of_imp fun hv i hi hne => ?_
    rw [clm_apply_eq_sum, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)] at hv
    · exact (mul_eq_zero.1 hv).resolve_right hne
    · by_cases hj : p.1 j = 0
      · by_cases hjne : fderiv ℝ F p.1 (EuclideanSpace.single j 1) = 0
        · rw [hjne, mul_zero]
        · exact absurd (hJ ⟨hj, hjne⟩ ⟨hi, hne⟩) hji
      · rw [hint j hj, mul_zero]
  simp only [hK]

/-- `K_p = T_p M` when `df_p = 0` (for the restriction of `F` to `ℝ^n_+`): the point is a
non-degenerate critical point exactly when the Hessian `D²F(p)` is a non-degenerate bilinear form
on `ℝ^n`, the usual condition at a critical point in the interior. -/
theorem isNondegenerate_comp_val_iff_of_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Differentiable ℝ F) (p : EuclideanQuadrant n)
    (hF2 : DifferentiableAt ℝ (fderiv ℝ F) p.1) (h0 : fderiv ℝ F p.1 = 0) :
    IsNondegenerateCornerCriticalPoint n (fun q : EuclideanQuadrant n => F q.1) p ↔
      ∀ v : EuclideanSpace ℝ (Fin n),
        (∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ (fderiv ℝ F) p.1 v w = 0) → v = 0 := by
  rw [isNondegenerate_comp_val_iff hF p hF2, isConeCriticalPoint_comp_val_iff p (hF p.1), h0]
  simp

/-- Example, and the departure from `ker df_p`: `x + y` has a non-degenerate critical point at
the corner of `ℝ²_+`. Both boundary partial derivatives are non-zero, so `J = {0, 1}` and
`K = 0`. -/
theorem isNondegenerate_add_corner :
    IsNondegenerateCornerCriticalPoint 2 (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) = quadOn 1 1 0 0 0 := by
    funext q
    simp [quadOn]
  rw [hf, isNondegenerate_quadOn_zero_iff]
  refine ⟨Or.inl ⟨zero_le_one, zero_le_one⟩, fun v hv _ => ?_⟩
  ext i
  fin_cases i
  · exact hv.1 one_ne_zero
  · exact hv.2 one_ne_zero

/-- With the Hessian restricted to all of `ker df_p` (the form printed by Lauda–Pfeiffer,
`HasNondegenerateKernelHessianAt`), `x + y` is degenerate at the corner of `ℝ²_+`: the kernel
is the line `v₀ + v₁ = 0` and the Hessian vanishes. Here `J` has two elements, and the two
notions differ. -/
theorem not_isNondegenerateCone_add_corner :
    ¬HasNondegenerateKernelHessianAt (modelWithCornersEuclideanQuadrant 2)
      (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1) =
      fun q : EuclideanQuadrant 2 => quad 1 1 0 0 0 q.1 := by
    funext q
    simp [quad]
  rw [hf, isNondegenerateCone_comp_val_iff (differentiable_quad 1 1 0 0 0) _
    (hasFDerivAt_fderiv_quad 1 1 0 0 0 _).differentiableAt]
  rintro ⟨-, h⟩
  have hv := h (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)
    (by rw [map_sub, (fderiv_quad_single 1 1 0 0 0 _).1, (fderiv_quad_single 1 1 0 0 0 _).2]
        simp)
    (fun w _ => by rw [fderiv_fderiv_quad_apply]; simp)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
  simp at this

/-- Example: `x² + y²` has a non-degenerate critical point at the corner of `ℝ²_+`
(`df_0 = 0`, `K = T_0`, Hessian `2 v₀ w₀ + 2 v₁ w₁`). -/
theorem isNondegenerate_sq_add_sq_corner :
    IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 + q.1 1 ^ 2) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 + q.1 1 ^ 2) = quadOn 0 0 1 0 1 := by
    funext q
    simp [quadOn]
  rw [hf, isNondegenerate_quadOn_zero_iff]
  refine ⟨Or.inl ⟨le_rfl, le_rfl⟩, fun v _ hw => ?_⟩
  have h0 := hw (EuclideanSpace.single 0 1) (by simp)
  have h1 := hw (EuclideanSpace.single 1 1) (by simp)
  simp at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Non-example: `y²` has a degenerate critical point at the corner of `ℝ²_+`: `df_0 = 0`, so
`J = ∅` and `K = T_0`, on which the Hessian `2 v₁ w₁` has the kernel vector `e₀`. -/
theorem not_isNondegenerate_sq_corner :
    ¬IsNondegenerateCornerCriticalPoint 2 (fun q : EuclideanQuadrant 2 => q.1 1 ^ 2) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 1 ^ 2) = quadOn 0 0 0 0 1 := by
    funext q
    simp [quadOn]
  rw [hf, isNondegenerate_quadOn_zero_iff]
  rintro ⟨-, h⟩
  have hv := h (EuclideanSpace.single 0 1) (by simp) (fun w _ => by simp)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
  simp at this

/-- Example with `J` a single index: `x + y²` has a non-degenerate critical point at the corner
of `ℝ²_+` (`J = {0}`, `K = ker df_0` the `y`-axis, Hessian `2 v₁ w₁` on it). -/
theorem isNondegenerate_add_sq_corner :
    IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 2) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 2) = quadOn 1 0 0 0 1 := by
    funext q
    simp [quadOn]
  rw [hf, isNondegenerate_quadOn_zero_iff]
  refine ⟨Or.inl ⟨zero_le_one, le_rfl⟩, fun v hv hw => ?_⟩
  have h1 := hw (EuclideanSpace.single 1 1) (by simp)
  simp at h1
  ext i
  fin_cases i
  · exact hv.1 one_ne_zero
  · exact h1

/-- Non-example: `x + x y` has a degenerate critical point at the corner of `ℝ²_+`. Here
`K` is the `y`-axis, on which the Hessian `v₀ w₁ + v₁ w₀` vanishes, although `e₁` pairs
non-trivially with `e₀ ∉ K`: the form is restricted to `K × K`. -/
theorem not_isNondegenerate_add_mul_corner :
    ¬IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 0 * q.1 1) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 0 * q.1 1) = quadOn 1 0 0 1 0 := by
    funext q
    simp [quadOn]
  rw [hf, isNondegenerate_quadOn_zero_iff]
  rintro ⟨-, h⟩
  have hv := h (EuclideanSpace.single 1 1) (by simp) (fun w hw => by simp [hw.1 one_ne_zero])
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp at this

/-- Non-example: `x - y` has no critical point at the corner of `ℝ²_+` (`df_0(C_0) = ℝ`), so
the corner is not a non-degenerate critical point, although `K = 0` there. -/
theorem not_isNondegenerate_sub_corner :
    ¬IsNondegenerateCornerCriticalPoint 2 (fun q : EuclideanQuadrant 2 => q.1 0 - q.1 1) 0 := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 - q.1 1) = quadOn 1 (-1) 0 0 0 := by
    funext q
    simp [quadOn]
    ring
  rw [hf, isNondegenerate_quadOn_zero_iff]
  rintro ⟨h | h, -⟩ <;> norm_num at h

/-- `det(Hess|K ⊗ K) ≠ 0` with `K = T_0`: for a polynomial `c x² + d x y + e y²` without linear
part, the corner of `ℝ²_+` is a non-degenerate critical point exactly when the determinant
`(2c)(2e) - d²` of the Hessian matrix is not zero. -/
theorem isNondegenerate_quadOn_zero_iff_det (c d e : ℝ) :
    IsNondegenerateCornerCriticalPoint 2 (quadOn 0 0 c d e) 0 ↔ 2 * c * (2 * e) - d * d ≠ 0 := by
  rw [isNondegenerate_quadOn_zero_iff]
  constructor
  · rintro ⟨-, h⟩ hdet
    by_cases hcd : c = 0 ∧ d = 0
    · have hv := h (EuclideanSpace.single 0 1) (by simp) (fun w _ => by simp [hcd.1, hcd.2])
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
      simp at this
    · have hv := h (d • EuclideanSpace.single 0 1 - (2 * c) • EuclideanSpace.single 1 1)
        (by simp) (fun w _ => by
          simp
          linear_combination (-w 1) * hdet)
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
      simp at h0 h1
      exact hcd ⟨h1, h0⟩
  · refine fun hdet => ⟨Or.inl ⟨le_rfl, le_rfl⟩, fun v _ hw => ?_⟩
    have h0 := hw (EuclideanSpace.single 0 1) (by simp)
    have h1 := hw (EuclideanSpace.single 1 1) (by simp)
    simp at h0 h1
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 (by linear_combination (2 * e) * h0 - d * h1 :
        (2 * c * (2 * e) - d * d) * v 0 = 0)).resolve_left hdet
    · exact (mul_eq_zero.1 (by linear_combination (2 * c) * h1 - d * h0 :
        (2 * c * (2 * e) - d * d) * v 1 = 0)).resolve_left hdet

/-- `det(Hess|K ⊗ K) ≠ 0` with `K` a line: for `a x + c x² + d x y + e y²` with `a > 0` the
corner of `ℝ²_+` is a critical point with `J = {0}`, `K` is the `y`-axis, and the corner is
non-degenerate exactly when the restricted Hessian `2e` is not zero. -/
theorem isNondegenerate_quadOn_zero_iff_of_pos {a : ℝ} (ha : 0 < a) (c d e : ℝ) :
    IsNondegenerateCornerCriticalPoint 2 (quadOn a 0 c d e) 0 ↔ e ≠ 0 := by
  rw [isNondegenerate_quadOn_zero_iff]
  constructor
  · rintro ⟨-, h⟩ he
    have hv := h (EuclideanSpace.single 1 1) (by simp)
      (fun w hw => by simp [hw.1 ha.ne', he])
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
    simp at this
  · refine fun he => ⟨Or.inl ⟨ha.le, le_rfl⟩, fun v hv hw => ?_⟩
    have hv0 : v 0 = 0 := hv.1 ha.ne'
    have h1 := hw (EuclideanSpace.single 1 1) (by simp)
    simp [hv0] at h1
    ext i
    fin_cases i
    · exact hv0
    · exact h1.resolve_left he

/-- The determinant is `1` when `K_p = 0`: with both boundary partial derivatives positive, the
corner of `ℝ²_+` is a non-degenerate critical point of `a x + b y + c x² + d x y + e y²`
whatever the quadratic part. -/
theorem isNondegenerate_quadOn_zero_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d e : ℝ) :
    IsNondegenerateCornerCriticalPoint 2 (quadOn a b c d e) 0 := by
  rw [isNondegenerate_quadOn_zero_iff]
  refine ⟨Or.inl ⟨ha.le, hb.le⟩, fun v hv _ => ?_⟩
  ext i
  fin_cases i
  · exact hv.1 ha.ne'
  · exact hv.2 hb.ne'

/-- The point `(1, 0)` on an edge of `ℝ²_+`. -/
noncomputable def edgePt : EuclideanQuadrant 2 :=
  ⟨EuclideanSpace.single 0 1, fun i => by fin_cases i <;> simp⟩

/-- The interior point `(1, 1)` of `ℝ²_+`. -/
noncomputable def intPt : EuclideanQuadrant 2 :=
  ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, fun i => by fin_cases i <;> simp⟩

/-- Example in the interior: `(x - 1)² + (y - 1)² - 2` has a non-degenerate critical point at
`(1, 1)` (an ordinary Morse critical point: `df = 0` and the Hessian is `2 v₀ w₀ + 2 v₁ w₁`). -/
theorem isNondegenerate_interior :
    IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - 2 * q.1 0 + q.1 1 ^ 2 - 2 * q.1 1) intPt := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - 2 * q.1 0 + q.1 1 ^ 2 - 2 * q.1 1) =
      fun q : EuclideanQuadrant 2 => quad (-2) (-2) 1 0 1 q.1 := by
    funext q
    simp [quad]
    ring
  have h0 : fderiv ℝ (quad (-2) (-2) 1 0 1) intPt.1 = 0 := by
    rw [fderiv_quad]
    simp [intPt]
  rw [hf, isNondegenerate_comp_val_iff_of_fderiv_eq_zero (differentiable_quad _ _ _ _ _) _
    (hasFDerivAt_fderiv_quad _ _ _ _ _ _).differentiableAt h0]
  intro v hw
  have h1 := hw (EuclideanSpace.single 0 1)
  have h2 := hw (EuclideanSpace.single 1 1)
  rw [fderiv_fderiv_quad_apply] at h1 h2
  simp at h1 h2
  ext i
  fin_cases i
  · exact h1
  · exact h2

/-- Non-example in the interior: `(x - 1)² - 1` has a degenerate critical point at `(1, 1)`
(`df = 0`, and the Hessian `2 v₀ w₀` has the kernel vector `e₁`). -/
theorem not_isNondegenerate_interior :
    ¬IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - 2 * q.1 0) intPt := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - 2 * q.1 0) =
      fun q : EuclideanQuadrant 2 => quad (-2) 0 1 0 0 q.1 := by
    funext q
    simp [quad]
    ring
  have h0 : fderiv ℝ (quad (-2) 0 1 0 0) intPt.1 = 0 := by
    rw [fderiv_quad]
    simp [intPt]
  rw [hf, isNondegenerate_comp_val_iff_of_fderiv_eq_zero (differentiable_quad _ _ _ _ _) _
    (hasFDerivAt_fderiv_quad _ _ _ _ _ _).differentiableAt h0]
  intro h
  have hv := h (EuclideanSpace.single 1 1) (fun w => by rw [fderiv_fderiv_quad_apply]; simp)
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp at this

/-- Example on an edge: `(x - 1)² + y - 1` has a non-degenerate critical point at `(1, 0)`.
There `df = dy ≠ 0`, `J = {1}`, `K` is the `x`-axis, and the Hessian on it is `2 v₀ w₀`. -/
theorem isNondegenerate_edge :
    IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - 2 * q.1 0 + q.1 1) edgePt := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 ^ 2 - 2 * q.1 0 + q.1 1) =
      fun q : EuclideanQuadrant 2 => quad (-2) 1 1 0 0 q.1 := by
    funext q
    simp [quad]
    ring
  have hs := fderiv_quad_single (-2) 1 1 0 0 edgePt.1
  have e0 : edgePt.1 0 = 1 := by simp [edgePt]
  have e1 : edgePt.1 1 = 0 := by simp [edgePt]
  rw [e0, e1] at hs
  norm_num at hs
  rw [hf, isNondegenerate_comp_val_iff (differentiable_quad _ _ _ _ _) _
    (hasFDerivAt_fderiv_quad _ _ _ _ _ _).differentiableAt,
    isConeCriticalPoint_comp_val_iff _ (differentiable_quad _ _ _ _ _ _)]
  refine ⟨⟨fun i hi => ?_, Or.inl fun i hi => ?_⟩, fun v hv hw => ?_⟩
  · fin_cases i
    · exact hs.1
    · exact absurd e1 hi
  · fin_cases i
    · exact hs.1.ge
    · exact hs.2.ge.trans' zero_le_one
  · have hv1 : v 1 = 0 := hv.2 1 e1 (by rw [hs.2]; exact one_ne_zero)
    have hmem : fderiv ℝ (quad (-2) 1 1 0 0) edgePt.1 (EuclideanSpace.single 0 1) = 0 ∧
        ∀ i, edgePt.1 i = 0 →
          fderiv ℝ (quad (-2) 1 1 0 0) edgePt.1 (EuclideanSpace.single i 1) ≠ 0 →
            (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) i = 0 := by
      refine ⟨hs.1, fun i hi _ => ?_⟩
      fin_cases i
      · exact absurd (e0.symm.trans hi) one_ne_zero
      · simp
    have h1 := hw _ hmem
    rw [fderiv_fderiv_quad_apply] at h1
    simp at h1
    ext i
    fin_cases i
    · exact h1
    · exact hv1

/-- Non-example on an edge: `x + y²` has no critical point at `(1, 0)` (the interior partial
derivative `∂_x` is `1 ≠ 0`), so the point is not a non-degenerate critical point, although the
Hessian `2 v₁ w₁` is non-degenerate on `ker df`. -/
theorem not_isNondegenerate_edge :
    ¬IsNondegenerateCornerCriticalPoint 2
      (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 2) edgePt := by
  have hf : (fun q : EuclideanQuadrant 2 => q.1 0 + q.1 1 ^ 2) =
      fun q : EuclideanQuadrant 2 => quad 1 0 0 0 1 q.1 := by
    funext q
    simp [quad]
  have hs := fderiv_quad_single 1 0 0 0 1 edgePt.1
  have e0 : edgePt.1 0 = 1 := by simp [edgePt]
  rw [hf, isNondegenerate_comp_val_iff (differentiable_quad _ _ _ _ _) _
    (hasFDerivAt_fderiv_quad _ _ _ _ _ _).differentiableAt,
    isConeCriticalPoint_comp_val_iff _ (differentiable_quad _ _ _ _ _ _)]
  rintro ⟨⟨h, -⟩, -⟩
  have := h 0 (by rw [e0]; exact one_ne_zero)
  rw [hs.1] at this
  norm_num at this

/-- Link with the Morse notion `Manifold.IsNondegenerateCriticalPointB`, which at an interior
point asks `df_p = 0`: a non-degenerate critical point of `f` in the interior at which `f` is
differentiable with `df_p = 0` is a non-degenerate critical point in the Morse sense, the Hessian
being read in the preferred chart.  There `J = ∅` and `K_p = T_p M`. -/
theorem isNondegenerateCriticalPointB_of_mfderiv_eq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (modelWithCornersEuclideanQuadrant n) 2 M]
    {f : M → ℝ} {p : M}
    (hp : (modelWithCornersEuclideanQuadrant n).IsInteriorPoint p)
    (hd : MDifferentiableAt (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) f p)
    (h0 : mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, ℝ) f p = 0)
    (h : IsNondegenerateCornerCriticalPoint n f p) :
    IsNondegenerateCriticalPointB (modelWithCornersEuclideanQuadrant n) f p := by
  refine (isNondegenerateCriticalPoint_iff_of_isInteriorPoint hp).2 ⟨⟨hd, h0⟩, fun u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  have hdg : fderivWithin ℝ (fun y => f ((chartAt (EuclideanQuadrant n) p).symm
      ((modelWithCornersEuclideanQuadrant n).symm y)))
      (range (modelWithCornersEuclideanQuadrant n)) (chartAt (EuclideanQuadrant n) p p).1 = 0 :=
    hd.mfderiv.symm.trans h0
  refine hu (h.2 (chartAt (EuclideanQuadrant n) p) (chart_mem_atlas _ p) (mem_chart_source _ p) u
    ⟨?_, fun i hi => ?_⟩ fun w _ => hcon w)
  · rw [hdg]
    rfl
  · exact absurd (by rw [hdg]; rfl) hi.2

/-- Link with the Morse notion in the interior of the quadrant `ℝ^n_+`: for the restriction of
`F`, the Morse non-degenerate critical points in the interior are the non-degenerate critical
points at which `dF` vanishes.  (At the corner of `ℝ²_+`, `x + y` is non-degenerate here and is
not a Morse critical point.) -/
theorem isNondegenerateCriticalPointB_comp_val_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Differentiable ℝ F) (p : EuclideanQuadrant n)
    (hp : (modelWithCornersEuclideanQuadrant n).IsInteriorPoint p)
    (hF2 : DifferentiableAt ℝ (fderiv ℝ F) p.1) :
    IsNondegenerateCriticalPointB (modelWithCornersEuclideanQuadrant n)
        (fun q : EuclideanQuadrant n => F q.1) p ↔
      fderiv ℝ F p.1 = 0 ∧
        IsNondegenerateCornerCriticalPoint n (fun q : EuclideanQuadrant n => F q.1) p := by
  rw [isNondegenerateCriticalPoint_iff_of_isInteriorPoint hp]
  constructor
  · rintro ⟨⟨-, h0⟩, hH⟩
    have h0' : fderiv ℝ F p.1 = 0 := (mfderiv_comp_val p (hF p.1)).symm.trans h0
    refine ⟨h0', (isNondegenerate_comp_val_iff_of_fderiv_eq_zero hF p hF2 h0').2 fun v hv => ?_⟩
    by_contra hne
    obtain ⟨w, hw⟩ := hH v hne
    have hB : chartHessianB (modelWithCornersEuclideanQuadrant n)
        (fun q : EuclideanQuadrant n => F q.1) p = fderiv ℝ (fderiv ℝ F) p.1 :=
      fderivWithin_fderivWithin_model hF (mem_range_self p) hF2
    rw [hB] at hw
    exact hw (hv w)
  · rintro ⟨h0, h⟩
    exact (isNondegenerateCriticalPoint_iff_of_isInteriorPoint hp).1
      (isNondegenerateCriticalPointB_of_mfderiv_eq_zero hp
        (hasMFDerivAt_comp_val p (hF p.1)).mdifferentiableAt
        ((mfderiv_comp_val p (hF p.1)).trans h0) h)

end NondegenerateCriticalSanity
