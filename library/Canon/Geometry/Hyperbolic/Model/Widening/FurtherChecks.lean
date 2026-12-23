import Canon.Geometry.Hyperbolic.Model

namespace PoincareBallOrthogonality

open scoped RealInnerProductSpace

open PoincareBall

variable {n : ℕ}

/-- At a point `p` of the unit sphere at distance `r` from `c`, the normal `p` of the unit sphere is
orthogonal to the radius `p - c` of the sphere about `c` exactly when `‖c‖² = 1 + r²`.
Catalogue: qt-def-poincar-disk-model. -/
theorem inner_sub_eq_zero_iff {p c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hp : ‖p‖ = 1)
    (hpc : ‖p - c‖ = r) : ⟪p, p - c⟫ = 0 ↔ ‖c‖ ^ 2 = 1 + r ^ 2 := by
  have h := norm_sub_sq_real p c
  rw [hpc, hp] at h
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hp]
  constructor <;> intro h' <;> linarith

/-- A Euclidean sphere of centre `c` and radius `r` in an affine subspace `A` (for a `k`-sphere:
its affine span, of dimension `k + 1`) that meets the unit sphere meets it orthogonally, the normal
`p` of the unit sphere lying in the sphere's tangent space at every common point `p`, if and only
if `0 ∈ A` and `‖c‖² = 1 + r²`.
Catalogue: qt-def-poincar-disk-model. -/
theorem sphere_orthogonal_iff (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      Metric.sphere 0 1).Nonempty) :
    (∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1,
        p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ A ∧ ‖c‖ ^ 2 = 1 + r ^ 2 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hmeet
    obtain ⟨hpA, hpi⟩ := h p hp
    refine ⟨?_, ?_⟩
    · simpa using AffineSubspace.vadd_mem_of_mem_direction (A.direction.neg_mem hpA) hp.1.1
    · exact (inner_sub_eq_zero_iff (mem_sphere_zero_iff_norm.1 hp.2)
        (mem_sphere_iff_norm.1 hp.1.2)).1 hpi
  · rintro ⟨h0, hcr⟩ p hp
    refine ⟨?_, (inner_sub_eq_zero_iff (mem_sphere_zero_iff_norm.1 hp.2)
      (mem_sphere_iff_norm.1 hp.1.2)).2 hcr⟩
    simpa using AffineSubspace.vsub_mem_direction hp.1.1 h0

/-- An affine flat `A` (for a `k`-flat: of dimension `k`) that meets the unit sphere meets it
orthogonally, the normal `p` of the unit sphere lying in the direction of `A` at every common
point `p`, if and only if it passes through `0`.
Catalogue: qt-def-poincar-disk-model. -/
theorem flat_orthogonal_iff (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1).Nonempty) :
    (∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1, p ∈ A.direction) ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ A := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hmeet
    simpa using AffineSubspace.vadd_mem_of_mem_direction (A.direction.neg_mem (h p hp)) hp.1
  · intro h0 p hp
    simpa using AffineSubspace.vsub_mem_direction hp.1 h0

/-- An affine subspace through `0` is, as a set, its own direction, a linear subspace.
Catalogue: qt-def-poincar-disk-model. -/
theorem coe_direction_eq_of_zero_mem {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) :
    (A.direction : Set (EuclideanSpace ℝ (Fin n))) = A := by
  ext x
  constructor
  · intro hx
    simpa using AffineSubspace.vadd_mem_of_mem_direction hx h0
  · intro hx
    simpa using AffineSubspace.vsub_mem_direction hx h0

/-- A `k`-sphere of centre `c ∈ A` and radius `r`, with `(k + 1)`-dimensional affine span `A`, that
meets the unit sphere orthogonally has a linear span: `A` is a linear subspace `V` of dimension
`k + 1` containing its centre, and `‖c‖² = 1 + r²`.
Catalogue: qt-def-poincar-disk-model. -/
theorem exists_submodule_of_sphere_orthogonal {k : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (hA : Module.finrank ℝ A.direction = k + 1)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ A) {r : ℝ}
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      Metric.sphere 0 1).Nonempty)
    (horth : ∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1,
        p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      (V : Set (EuclideanSpace ℝ (Fin n))) = A ∧ Module.finrank ℝ V = k + 1 ∧ c ∈ V ∧
        ‖c‖ ^ 2 = 1 + r ^ 2 := by
  obtain ⟨h0, hcr⟩ := (sphere_orthogonal_iff A hmeet).1 horth
  have hV := coe_direction_eq_of_zero_mem h0
  refine ⟨A.direction, hV, hA, ?_, hcr⟩
  rw [← SetLike.mem_coe, hV]
  exact hc

/-- The trace on the open ball `Dⁿ` of a `k`-sphere of centre `c ∈ A` and radius `r > 0`, with
`(k + 1)`-dimensional affine span `A`, that meets the unit sphere orthogonally is a hyperbolic
`k`-plane: orthogonality yields the encoding of `PoincareBall.IsHyperbolicSubspace`.
Catalogue: qt-def-poincar-disk-model. -/
theorem isHyperbolicSubspace_of_sphere_orthogonal {k : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (hA : Module.finrank ℝ A.direction = k + 1)
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ A) {r : ℝ} (hr : 0 < r)
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      Metric.sphere 0 1).Nonempty)
    (horth : ∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1,
        p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) :
    IsHyperbolicSubspace n k (poincareBall n ∩ A ∩ Metric.sphere c r) := by
  obtain ⟨V, hV, hVk, hcV, hcr⟩ := exists_submodule_of_sphere_orthogonal A hA hc hmeet horth
  exact Or.inr ⟨V, c, hcV, r, hr, hVk, hcr, by rw [hV]⟩

/-- Conversely, the sphere of the encoding of `PoincareBall.IsHyperbolicSubspace`, of centre `c` in
a linear subspace `V` with `‖c‖² = 1 + r²`, meets the unit sphere orthogonally at every common
point.
Catalogue: qt-def-poincar-disk-model. -/
theorem sphere_orthogonal_of_encoding (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hcr : ‖c‖ ^ 2 = 1 + r ^ 2) :
    ∀ p ∈ (V : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩ Metric.sphere 0 1,
      p ∈ V ∧ ⟪p, p - c⟫ = 0 := fun _ hp =>
  ⟨hp.1.1, (inner_sub_eq_zero_iff (mem_sphere_zero_iff_norm.1 hp.2)
    (mem_sphere_iff_norm.1 hp.1.2)).2 hcr⟩

/-- The trace on the open ball `Dⁿ` of a `k`-dimensional affine flat that meets the unit sphere
orthogonally is a hyperbolic `k`-plane, the trace of a linear `k`-subspace.
Catalogue: qt-def-poincar-disk-model. -/
theorem isHyperbolicSubspace_of_flat_orthogonal {k : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (hA : Module.finrank ℝ A.direction = k)
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1).Nonempty)
    (horth : ∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1, p ∈ A.direction) :
    IsHyperbolicSubspace n k (poincareBall n ∩ A) := by
  have hV := coe_direction_eq_of_zero_mem ((flat_orthogonal_iff A hmeet).1 horth)
  exact Or.inl ⟨A.direction, hA, by rw [hV]⟩

/-- The case `k = 1`: a circle of centre `c ∈ A` and radius `r > 0` in an affine plane `A` that
meets the unit sphere meets it orthogonally if and only if `0 ∈ A` and `‖c‖² = 1 + r²`; and then
its arc within the open ball `Dⁿ` is a hyperbolic line.
Catalogue: qt-def-poincar-disk-model. -/
theorem circle_orthogonal_iff (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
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
  ⟨sphere_orthogonal_iff A hmeet,
    fun horth => isHyperbolicSubspace_of_sphere_orthogonal A hA hc hr hmeet horth⟩

/-- The case `k = 1` for a straight line: an affine line `A` that meets the unit sphere meets it
orthogonally if and only if it passes through `0`; and then its part within the open ball `Dⁿ`
is a hyperbolic line, a diameter.
Catalogue: qt-def-poincar-disk-model. -/
theorem line_orthogonal_iff (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hA : Module.finrank ℝ A.direction = 1)
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1).Nonempty) :
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1, p ∈ A.direction) ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ A) ∧
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1, p ∈ A.direction) →
      IsHyperbolicLine n (poincareBall n ∩ A)) :=
  ⟨flat_orthogonal_iff A hmeet,
    fun horth => isHyperbolicSubspace_of_flat_orthogonal A hA hmeet horth⟩

end PoincareBallOrthogonality
