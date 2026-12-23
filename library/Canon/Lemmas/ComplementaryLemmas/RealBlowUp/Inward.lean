/-
The derivative of polar coordinates on inward vectors.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.NormalRay

/-!
# Inward vectors in polar coordinates

At a point `(y, 0, u)` of the polar coordinates around `Y × 0`, the derivative of the blow-down map
`(y, r, u) ↦ (y, r u)` sends the tangent vectors that point into the manifold, modulo the tangent
vectors of `Y`, to the multiples `≥ 0` of `u`, and not all of them to zero.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}

/-- The derivative of the blow-down map at `(y, 0, u)` followed by the projection to the normal
space of the zero section is the component along the half line times the class of `u`. -/
theorem mkQ_mfderiv_polar {b : Y × EuclideanHalfSpace 1 × 𝕊 k} (hb : halfLineCoord b.2.1 = 0)
    (v : F × 𝔼 1 × 𝔼 k) :
    (zeroTangent K (k + 1) b.1).mkQ
        (mfderiv (polarModel K k) (normalModel K (k + 1)) polar b v : F × 𝔼 (k + 1)) =
      v.2.1 0 • normalEquiv K b.1 (b.2.2 : 𝔼 (k + 1)) := by
  rw [mfderiv_polar_apply K hb, ← map_smul]
  refine (Submodule.Quotient.eq _).2 ((mem_zeroTangent_iff K
    (v := (v.1, v.2.1 0 • (b.2.2 : 𝔼 (k + 1))) - (0, v.2.1 0 • (b.2.2 : 𝔼 (k + 1))))).2 ?_)
  exact sub_self _

/-- A tangent vector at a point of radius zero that points into the model has a component `≥ 0`
along the half line. -/
theorem nonneg_of_inward {b : Y × EuclideanHalfSpace 1 × 𝕊 k} (hb : halfLineCoord b.2.1 = 0)
    {v : F × 𝔼 1 × 𝔼 k} (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (polarModel K k) b b + t • v ∈ range (polarModel K k)) : 0 ≤ v.2.1 0 := by
  obtain ⟨t, ⟨x, hx⟩, ht⟩ := (hv.and self_mem_nhdsWithin).exists
  have h1 : (x.2.1.1 : 𝔼 1) = b.2.1.1 + t • v.2.1 := congrArg (fun z => z.2.1) hx
  have h2 : x.2.1.1 0 = t * v.2.1 0 := by
    rw [h1]
    show b.2.1.1 0 + t * v.2.1 0 = _
    rw [show b.2.1.1 0 = 0 from hb, zero_add]
  exact (mul_nonneg_iff_of_pos_left ht).1 (h2 ▸ x.2.1.2)

/-- The tangent vector along the half line points into the model. -/
theorem inward_halfLine (b : Y × EuclideanHalfSpace 1 × 𝕊 k) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    extChartAt (polarModel K k) b b + t • ((0, EuclideanSpace.single 0 1, 0) : F × 𝔼 1 × 𝔼 k) ∈
      range (polarModel K k) := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨(chartAt G b.1 b.1, halfLineMk (halfLineCoord b.2.1 + t), chartAt (𝔼 k) b.2.2 b.2.2), ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show _ = _ + t • (0 : F)
    rw [smul_zero, add_zero]
    rfl
  · show (halfLineMk (halfLineCoord b.2.1 + t)).1 = b.2.1.1 + t • EuclideanSpace.single 0 1
    ext i
    rw [Subsingleton.elim i 0]
    show halfLineCoord (halfLineMk (halfLineCoord b.2.1 + t)) = _
    rw [halfLineCoord_mk_of_nonneg (add_nonneg (halfLineCoord_nonneg _) (le_of_lt ht))]
    simp [halfLineCoord]
  · show _ = _ + t • (0 : 𝔼 k)
    rw [smul_zero, add_zero]
    rfl

/-- The derivative of the blow-down map sends inward vectors at `(y, 0, u)` into the ray of `u`, up
to vectors tangent to the zero section. -/
theorem sameRay_mfderiv_polar {b : Y × EuclideanHalfSpace 1 × 𝕊 k} (hb : halfLineCoord b.2.1 = 0)
    {v : F × 𝔼 1 × 𝔼 k} (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt (polarModel K k) b b + t • v ∈ range (polarModel K k)) :
    SameRay ℝ ((zeroTangent K (k + 1) b.1).mkQ
      (mfderiv (polarModel K k) (normalModel K (k + 1)) polar b v : F × 𝔼 (k + 1)))
      (normalRay K b.1 b.2.2).someVector := by
  rw [mkQ_mfderiv_polar K hb]
  exact SameRay.nonneg_smul_left ((ray_eq_iff _ (Module.Ray.someVector_ne_zero _)).1
    (Module.Ray.someVector_ray _).symm) (nonneg_of_inward K hb hv)

/-- The derivative of the blow-down map does not send the vector along the half line to a vector
tangent to the zero section. -/
theorem mfderiv_polar_halfLine_ne_zero {b : Y × EuclideanHalfSpace 1 × 𝕊 k}
    (hb : halfLineCoord b.2.1 = 0) : (zeroTangent K (k + 1) b.1).mkQ
      (mfderiv (polarModel K k) (normalModel K (k + 1)) polar b
        ((0, EuclideanSpace.single 0 1, 0) : F × 𝔼 1 × 𝔼 k) : F × 𝔼 (k + 1)) ≠ 0 := by
  rw [mkQ_mfderiv_polar K hb]
  have h : (EuclideanSpace.single 0 1 : 𝔼 1) 0 = 1 := by simp
  rw [h, one_smul]
  exact (normalEquiv K b.1).map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere b.2.2)

end ComplementaryLemmas.RealBlowUp
