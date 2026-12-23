import Canon.Geometry.Hyperbolic.Model
import Canon.Geometry.Hyperbolic.Model.Widening.FurtherChecks
import Canon.Geometry.Hyperbolic.Model.Widening.FurtherChecks2

namespace PoincareBall.Sanity

open scoped RealInnerProductSpace

open PoincareBall

/-- In the plane, the squared distance of two points in coordinates. -/
theorem norm_sub_sq_fin_two (x c : EuclideanSpace ℝ (Fin 2)) :
    ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

/-- In the plane, the squared norm of a point in coordinates. -/
theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

/-- The source's wording for circles: a circle of centre `c` and radius `r > 0` in an affine plane
`A` that meets the unit sphere does so orthogonally (at every common point `p` the normal `p` of
the unit sphere is tangent to the plane and orthogonal to the radius `p - c`) exactly when the
plane passes through the origin and `‖c‖² = 1 + r²`; and then its part inside the open ball is a
hyperbolic line. -/
theorem circle_orthogonal_iff {n : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hA : Module.finrank ℝ A.direction = 2) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ A) {r : ℝ}
    (hr : 0 < r)
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      Metric.sphere 0 1).Nonempty) :
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1,
        p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ A ∧ ‖c‖ ^ 2 = 1 + r ^ 2) ∧
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1,
        p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) →
      IsHyperbolicLine n (poincareBall n ∩ A ∩ Metric.sphere c r)) :=
  PoincareBallOrthogonality.circle_orthogonal_iff A hA hc hr hmeet

/-- The source's wording for the degenerate case: a straight line `A` that meets the unit sphere
does so orthogonally exactly when it passes through the origin; and then its part inside the open
ball is a hyperbolic line. -/
theorem line_orthogonal_iff {n : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hA : Module.finrank ℝ A.direction = 1)
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1).Nonempty) :
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1, p ∈ A.direction) ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ A) ∧
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1, p ∈ A.direction) →
      IsHyperbolicLine n (poincareBall n ∩ A)) :=
  PoincareBallOrthogonality.line_orthogonal_iff A hA hmeet

/-- Every circle of the encoding does meet the unit sphere, so that orthogonality is not vacuous:
a sphere of centre `c` and radius `r > 0` with `‖c‖² = 1 + r²`, in a linear subspace of dimension
at least two containing `c`, has a point on the unit sphere. -/
theorem sphere_inter_unitSphere_nonempty {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : 2 ≤ Module.finrank ℝ V) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ V) {r : ℝ}
    (hr : 0 < r) (hcr : ‖c‖ ^ 2 = 1 + r ^ 2) :
    ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1).Nonempty :=
  PoincareBallOrthogonality.sphere_inter_unitSphere_nonempty V hV hc hr hcr

/-- Example: every diameter of the ball is a hyperbolic line. -/
theorem diameter_isHyperbolicLine (n : ℕ) (e : EuclideanSpace ℝ (Fin n)) (he : e ≠ 0) :
    IsHyperbolicLine n (poincareBall n ∩ (Submodule.span ℝ {e} : Set (EuclideanSpace ℝ (Fin n)))) :=
  Or.inl ⟨Submodule.span ℝ {e}, finrank_span_singleton he, rfl⟩

/-- Example: in the disk, the arc of the circle of centre `(5/4, 0)` and radius `3/4` is a
hyperbolic line; this circle is orthogonal to the unit circle since `(5/4)² = 1 + (3/4)²`. -/
theorem arc_isHyperbolicLine :
    IsHyperbolicLine 2 (poincareBall 2 ∩ Metric.sphere !₂[(5 / 4 : ℝ), 0] (3 / 4)) := by
  refine Or.inr ⟨⊤, !₂[(5 / 4 : ℝ), 0], Submodule.mem_top, 3 / 4, by norm_num, ?_, ?_, ?_⟩
  · rw [finrank_top, finrank_euclideanSpace_fin]
  · rw [norm_sq_fin_two]
    norm_num
  · rw [Submodule.top_coe, Set.inter_univ]

/-- A computed point: the arc of the previous example passes through `(1/2, 0)`. -/
theorem mem_arc :
    !₂[(1 / 2 : ℝ), 0] ∈ poincareBall 2 ∩ Metric.sphere !₂[(5 / 4 : ℝ), 0] (3 / 4) := by
  constructor
  · rw [poincareBall, mem_ball_zero_iff]
    have h : ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [norm_sq_fin_two]
      norm_num
    nlinarith [norm_nonneg (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  · rw [mem_sphere_iff_norm]
    have h : ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[(5 / 4 : ℝ), 0]‖ ^ 2 =
        (3 / 4) ^ 2 := by
      rw [norm_sub_sq_fin_two]
      norm_num
    nlinarith [norm_nonneg ((!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[(5 / 4 : ℝ), 0])]

/-- A hyperbolic line lies in the open ball. -/
theorem subset_ball {n : ℕ} {L : Set (EuclideanSpace ℝ (Fin n))} (h : IsHyperbolicLine n L) :
    L ⊆ poincareBall n := by
  rcases h with ⟨W, -, rfl⟩ | ⟨V, c, -, r, -, -, -, rfl⟩
  · exact Set.inter_subset_left
  · exact fun x hx ↦ hx.1.1

/-- A hyperbolic line passes through the centre of the ball exactly when it is a diameter: the
circles orthogonal to the boundary never pass through the centre. -/
theorem zero_mem_iff {n : ℕ} {L : Set (EuclideanSpace ℝ (Fin n))} (h : IsHyperbolicLine n L) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ L ↔
      ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ W = 1 ∧
        L = poincareBall n ∩ W := by
  constructor
  · intro h0
    rcases h with h | ⟨V, c, -, r, hr, -, hcr, rfl⟩
    · exact h
    · exfalso
      have h1 : ‖(0 : EuclideanSpace ℝ (Fin n)) - c‖ = r := mem_sphere_iff_norm.1 h0.2
      rw [zero_sub, norm_neg] at h1
      rw [h1] at hcr
      linarith
  · rintro ⟨W, -, rfl⟩
    exact ⟨by simp [poincareBall], W.zero_mem⟩

/-- Hyperbolic lines are preserved by the rotations and reflections of the ball about its centre
(the linear isometries). -/
theorem image_linearIsometryEquiv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {L : Set (EuclideanSpace ℝ (Fin n))} (h : IsHyperbolicLine n L) :
    IsHyperbolicLine n (g '' L) := by
  have hball : g '' poincareBall n = poincareBall n := by
    ext x
    simp only [poincareBall, Set.mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [g.norm_map]
    · intro hx
      exact ⟨g.symm x, by rwa [g.symm.norm_map], g.apply_symm_apply x⟩
  rcases h with ⟨W, hW, rfl⟩ | ⟨V, c, hc, r, hr, hV, hcr, rfl⟩
  · refine Or.inl ⟨W.map g.toLinearEquiv.toLinearMap, ?_, ?_⟩
    · rw [← hW]
      exact (g.toLinearEquiv.submoduleMap W).symm.finrank_eq
    · rw [Set.image_inter g.injective, hball]
      rfl
  · refine Or.inr ⟨V.map g.toLinearEquiv.toLinearMap, g c, ⟨c, hc, rfl⟩, r, hr, ?_, ?_, ?_⟩
    · rw [← hV]
      exact (g.toLinearEquiv.submoduleMap V).symm.finrank_eq
    · rw [g.norm_map, hcr]
    · rw [Set.image_inter g.injective, Set.image_inter g.injective, hball]
      congr 1
      ext x
      simp only [Set.mem_image, mem_sphere_iff_norm]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [← map_sub, g.norm_map]
      · intro hx
        refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
        rw [← g.norm_map, map_sub, g.apply_symm_apply]
        exact hx

/-- Something that is not a hyperbolic line: the circle of radius `1/2` about the centre of the
disk. It is a Euclidean circle inside the disk that is not orthogonal to the boundary. -/
theorem concentric_circle_not_isHyperbolicLine :
    ¬ IsHyperbolicLine 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 = (1 / 2) ^ 2 →
      (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    intro a b hab
    rw [mem_sphere_zero_iff_norm]
    have h : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2) ^ 2 := by
      rw [norm_sq_fin_two]
      simpa using hab
    nlinarith [norm_nonneg (!₂[a, b] : EuclideanSpace ℝ (Fin 2))]
  rintro (⟨W, -, hL⟩ | ⟨V, c, -, r, hr, -, hcr, hL⟩)
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [hL]
      exact ⟨by simp [poincareBall], W.zero_mem⟩
    simp at h0
  · have key : ∀ a b : ℝ, a ^ 2 + b ^ 2 = (1 / 2) ^ 2 → (a - c 0) ^ 2 + (b - c 1) ^ 2 = r ^ 2 := by
      intro a b hab
      have h1 := hmem a b hab
      rw [hL] at h1
      have h2 := mem_sphere_iff_norm.1 h1.2
      have h3 := norm_sub_sq_fin_two (!₂[a, b]) c
      rw [h2] at h3
      simpa using h3.symm
    have e1 := key (1 / 2) 0 (by norm_num)
    have e2 := key (-1 / 2) 0 (by norm_num)
    have e3 := key 0 (1 / 2) (by norm_num)
    have hc0 : c 0 = 0 := by nlinarith
    have hc1 : c 1 = 0 := by nlinarith
    have hcn := norm_sq_fin_two c
    rw [hc0, hc1] at hcn e1
    nlinarith

/-- Something that is not a hyperbolic line: the chord `x₀ = 1/2` of the disk. It is a straight
segment that does not pass through the centre. -/
theorem chord_not_isHyperbolicLine :
    ¬ IsHyperbolicLine 2 (poincareBall 2 ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2}) := by
  have hmem : ∀ b : ℝ, b ^ 2 < 3 / 4 → (!₂[1 / 2, b] : EuclideanSpace ℝ (Fin 2)) ∈
      poincareBall 2 ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2} := by
    intro b hb
    refine ⟨?_, by simp⟩
    rw [poincareBall, mem_ball_zero_iff]
    have h : ‖(!₂[1 / 2, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (1 / 2) ^ 2 + b ^ 2 := by
      rw [norm_sq_fin_two]
      simp
    nlinarith [norm_nonneg (!₂[1 / 2, b] : EuclideanSpace ℝ (Fin 2))]
  rintro (⟨W, -, hL⟩ | ⟨V, c, -, r, hr, -, hcr, hL⟩)
  · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        poincareBall 2 ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2} := by
      rw [hL]
      exact ⟨by simp [poincareBall], W.zero_mem⟩
    have := h0.2
    simp at this
  · have key : ∀ b : ℝ, b ^ 2 < 3 / 4 → (1 / 2 - c 0) ^ 2 + (b - c 1) ^ 2 = r ^ 2 := by
      intro b hb
      have h1 := hmem b hb
      rw [hL] at h1
      have h2 := mem_sphere_iff_norm.1 h1.2
      have h3 := norm_sub_sq_fin_two (!₂[1 / 2, b]) c
      rw [h2] at h3
      simpa using h3.symm
    have e1 := key 0 (by norm_num)
    have e2 := key (1 / 2) (by norm_num)
    have e3 := key (-1 / 2) (by norm_num)
    nlinarith

end PoincareBall.Sanity

namespace SpaceForm.Sanity

open SpaceForm

/-- The value of the form: `κ x₀² + x₁² + ⋯ + xₙ²`, the special coordinate being `x₀`. -/
theorem metricForm_apply (κ : SignType) (n : ℕ) (x : Fin (n + 1) → ℝ) :
    metricForm κ n x = (κ : ℝ) * x 0 ^ 2 + ∑ i : Fin n, x i.succ ^ 2 := by
  rw [metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, sq]

/-- Hyperbolic case: the indefinite form `dx₁² + ⋯ + dxₙ² - dx_{n+1}²` of the source, its last
coordinate being `x₀` here. -/
theorem metricForm_neg_one_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    metricForm (-1) n x = ∑ i : Fin n, x i.succ ^ 2 - x 0 ^ 2 := by
  rw [metricForm_apply]
  simp
  ring

/-- Elliptic case: the Euclidean form of `ℝ^{n+1}`, whose restriction to the unit sphere is the
round metric. -/
theorem metricForm_one_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    metricForm 1 n x = ∑ i : Fin (n + 1), x i ^ 2 := by
  rw [metricForm_apply, Fin.sum_univ_succ]
  simp

/-- Euclidean case: the sum of the squares of the coordinates other than `x₀`. -/
theorem metricForm_zero_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    metricForm 0 n x = ∑ i : Fin n, x i.succ ^ 2 := by
  rw [metricForm_apply]
  simp

/-- The polar form of the hyperbolic form: twice the Lorentzian pairing. -/
theorem polar_metricForm_neg_one (n : ℕ) (x v : Fin (n + 1) → ℝ) :
    QuadraticMap.polar (metricForm (-1) n) x v =
      2 * (∑ i : Fin n, x i.succ * v i.succ - x 0 * v 0) := by
  have h : ∑ i : Fin n, (x + v) i.succ ^ 2 =
      ∑ i : Fin n, x i.succ ^ 2 + ∑ i : Fin n, v i.succ ^ 2 +
        2 * ∑ i : Fin n, x i.succ * v i.succ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  rw [QuadraticMap.polar, metricForm_neg_one_apply, metricForm_neg_one_apply,
    metricForm_neg_one_apply, h, Pi.add_apply]
  ring

/-- The hyperboloid of the source is a level set of the hyperbolic form: the model space of sign
`-1` is the sheet `x₀ > 0` of `{x | metricForm (-1) n x = -1}`. -/
theorem mem_quadricSheet_neg_one_iff (n : ℕ) (x : Fin (n + 1) → ℝ) :
    x ∈ quadricSheet (-1) n ↔ metricForm (-1) n x = -1 ∧ 0 < x 0 := by
  rw [metricForm_neg_one_apply]
  have hne : (-1 : SignType) ≠ 1 := by decide
  simp only [quadricSheet, Set.mem_ofPred_eq, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨by linarith, h0 hne⟩
  · rintro ⟨h, h0⟩
    exact ⟨by linarith, fun _ => h0⟩

/-- The unit sphere is the level set `1` of the elliptic form. -/
theorem mem_quadricSheet_one_iff (n : ℕ) (x : Fin (n + 1) → ℝ) :
    x ∈ quadricSheet 1 n ↔ metricForm 1 n x = 1 := by
  rw [metricForm_one_apply, Fin.sum_univ_succ]
  simp [quadricSheet]

/-- The hyperbolic form is indefinite on `ℝ^{n+1}`: it is `-1` on the axis vector `e₀`. -/
theorem metricForm_neg_one_single_zero (n : ℕ) :
    metricForm (-1) n (Pi.single 0 1) = -1 := by
  rw [metricForm_neg_one_apply]
  simp [Fin.succ_ne_zero]

/-- The hyperbolic form is `1` on every other coordinate vector. -/
theorem metricForm_neg_one_single_succ (n : ℕ) (i : Fin n) :
    metricForm (-1) n (Pi.single i.succ 1) = 1 := by
  rw [metricForm_neg_one_apply]
  simp [Pi.single_apply, Fin.succ_ne_zero]

/-- The source's claim that the restriction of the form to the hyperboloid is positive definite:
on a nonzero vector `v` tangent to the model space at a point `x` (orthogonal to `x` for the
polar form) the hyperbolic form is positive, although the form itself is indefinite. -/
theorem metricForm_neg_one_pos_of_tangent (n : ℕ) (x v : Fin (n + 1) → ℝ)
    (hx : x ∈ quadricSheet (-1) n) (hv : QuadraticMap.polar (metricForm (-1) n) x v = 0)
    (hv0 : v ≠ 0) : 0 < metricForm (-1) n v := by
  rw [mem_quadricSheet_neg_one_iff, metricForm_neg_one_apply] at hx
  rw [polar_metricForm_neg_one] at hv
  rw [metricForm_neg_one_apply]
  obtain ⟨hx, hx0⟩ := hx
  have hcs : (∑ i : Fin n, x i.succ * v i.succ) ^ 2 ≤
      (∑ i : Fin n, x i.succ ^ 2) * ∑ i : Fin n, v i.succ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hxv : ∑ i : Fin n, x i.succ * v i.succ = x 0 * v 0 := by linarith
  have hS : 0 ≤ ∑ i : Fin n, v i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  by_contra hle
  rw [not_lt] at hle
  have hX : ∑ i : Fin n, x i.succ ^ 2 = x 0 ^ 2 - 1 := by linarith
  rw [hxv, hX] at hcs
  have hX1 : 0 ≤ x 0 ^ 2 - 1 := by
    rw [← hX]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : v 0 ^ 2 ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hle hX1]
  have hv00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
  have hS0 : ∑ i : Fin n, v i.succ ^ 2 = 0 := by nlinarith [sq_nonneg (v 0)]
  apply hv0
  funext j
  refine Fin.cases hv00 (fun i => ?_) j
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i.succ)).1 hS0 i
    (Finset.mem_univ i)
  simpa using this

/-- The elliptic form is positive on every nonzero vector of `ℝ^{n+1}`. -/
theorem metricForm_one_pos (n : ℕ) (v : Fin (n + 1) → ℝ) (hv0 : v ≠ 0) :
    0 < metricForm 1 n v := by
  rw [metricForm_one_apply]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩

/-- The Euclidean form is degenerate on `ℝ^{n+1}`: it vanishes on the axis vector `e₀`, the
direction transverse to the hyperplane `x₀ = 1`. -/
theorem metricForm_zero_single_zero (n : ℕ) : metricForm 0 n (Pi.single 0 1) = 0 := by
  rw [metricForm_zero_apply]
  simp [Fin.succ_ne_zero]

/-- On a nonzero vector tangent to the hyperplane `x₀ = 1` (one with `v 0 = 0`) the Euclidean
form is positive: it is the flat metric there. -/
theorem metricForm_zero_pos_of_tangent (n : ℕ) (v : Fin (n + 1) → ℝ) (hv : v 0 = 0)
    (hv0 : v ≠ 0) : 0 < metricForm 0 n v := by
  rw [metricForm_zero_apply]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  obtain ⟨i, rfl⟩ : ∃ i : Fin n, j = i.succ := by
    refine Fin.cases (fun h => absurd hv h) (fun i _ => ⟨i, rfl⟩) j hj
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hj⟩

end SpaceForm.Sanity
