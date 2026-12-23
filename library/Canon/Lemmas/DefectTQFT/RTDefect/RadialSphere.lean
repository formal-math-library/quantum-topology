/-
Radial triangulations of the round 3-sphere.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.DefectTQFT.RTDefect.RadialAffine

/-!
# Radial triangulations of the round 3-sphere

A complex with vertices in `ℝ⁴` whose cones from the origin fill the space without overlap, and
whose simplices are independent, triangulates the round 3-sphere by radial projection, of class
`C¹`; a tetrahedron is positive when its vectors have positive determinant.

## Main definitions

* `DefectTQFT.RTDefect.RadialSphere.IsRadial v K`: these conditions.
* `DefectTQFT.RTDefect.RadialSphere.IsRadial.triangulation`: the triangulation.
-/

open scoped Manifold ContDiff
open Manifold Module Metric AbstractSimplicialComplex

noncomputable section

namespace DefectTQFT.RTDefect.RadialSphere

variable {m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin 4)) (K : AbstractSimplicialComplex (Fin m))

/-- The point with given barycentric coordinates. -/
def point : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ∑ j, (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (v j)

/-- Its value. -/
theorem point_apply (y : Fin m → ℝ) : point v y = ∑ j, y j • v j := by
  simp [point]

/-- The cones from the origin over the simplices are simplicial and meet every ray once. -/
structure IsRadial : Prop where
  /-- The vertices of a simplex are independent. -/
  kernel : ∀ s ∈ K.faces, ∀ w : Fin m → ℝ, (∀ i, i ∉ s → w i = 0) → point v w = 0 → w = 0
  /-- Two points on one ray are one. -/
  injective : ∀ y ∈ K.stdRealization, ∀ z ∈ K.stdRealization, ∀ c : ℝ, 0 < c →
    point v y = point v (c • z) → y = c • z
  /-- Every ray has a point. -/
  surjective : ∀ u : EuclideanSpace ℝ (Fin 4), u ≠ 0 →
    ∃ y ∈ K.stdRealization, ∃ c : ℝ, 0 < c ∧ c • point v y = u

/-- The radial projection, extended to all coordinates. -/
def radialMap (y : Fin m → ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  SphereCone.radial ⟨EuclideanSpace.single 0 1, by simp⟩ (point v y)

/-- Its value. -/
theorem coe_radialMap {y : Fin m → ℝ} (h : point v y ≠ 0) :
    (radialMap v y : EuclideanSpace ℝ (Fin 4)) = ‖point v y‖⁻¹ • point v y :=
  SphereCone.coe_radial _ h

/-- It is smooth where the point is not the origin. -/
theorem contMDiffOn_radialMap :
    ContMDiffOn 𝓘(ℝ, Fin m → ℝ) (𝓡 3) ∞ (radialMap v) {y | point v y ≠ 0} := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  exact (SphereCone.contMDiffOn_radial (n := 3) _).comp (point v).contMDiff.contMDiffOn
    fun y hy => hy

variable {v K} (h : IsRadial v K)

include h

/-- No point of the realisation goes to the origin. -/
theorem IsRadial.point_ne_zero {y : Fin m → ℝ} (hy : y ∈ K.stdRealization) : point v y ≠ 0 :=
  fun h0 => by
    obtain ⟨s, hs, hy1, hy2⟩ := Set.mem_iUnion₂.1 hy
    have := hy1.2
    simp [h.kernel s hs y hy2 h0] at this

/-- The radial projection is a homeomorphism onto the sphere. -/
theorem IsRadial.exists_homeomorph : ∃ e : K.stdRealization ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ y, e y = radialMap v y := by
  have hc : Continuous fun y : K.stdRealization => radialMap v y :=
    (contMDiffOn_radialMap v).continuousOn.comp_continuous continuous_subtype_val
      fun y => h.point_ne_zero y.2
  have : CompactSpace K.stdRealization := isCompact_iff_compactSpace.1
    ((Set.toFinite _).isCompact_biUnion fun s _ => isCompact_closedFace s)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨?_, ?_⟩) hc, fun _ => rfl⟩
  · intro y y' he
    have h1 : (radialMap v y.1 : EuclideanSpace ℝ (Fin 4)) = radialMap v y'.1 :=
      congrArg Subtype.val he
    rw [coe_radialMap v (h.point_ne_zero y.2), coe_radialMap v (h.point_ne_zero y'.2)] at h1
    set c : ℝ := ‖point v y.1‖ * ‖point v y'.1‖⁻¹
    have hc0 : 0 < c := mul_pos (norm_pos_iff.2 (h.point_ne_zero y.2))
      (inv_pos.2 (norm_pos_iff.2 (h.point_ne_zero y'.2)))
    have h2 : point v y.1 = point v (c • y'.1) := by
      have h3 := congrArg (fun z => ‖point v y.1‖ • z) h1
      simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h.point_ne_zero y.2)),
        one_smul] at h3
      rw [map_smul]
      exact h3
    have hall := h.injective _ y.2 _ y'.2 c hc0 h2
    obtain ⟨-, -, hy1, -⟩ := Set.mem_iUnion₂.1 y.2
    obtain ⟨-, -, hy1', -⟩ := Set.mem_iUnion₂.1 y'.2
    have hs : ∑ j, y.1 j = c * ∑ j, y'.1 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => congrFun hall j
    rw [hy1.2, hy1'.2, mul_one] at hs
    exact Subtype.ext (by rw [hall, ← hs, one_smul])
  · intro u
    have hun : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    obtain ⟨y, hy, c, hc0, hcu⟩ := h.surjective u.1 fun h0 => by simp [h0] at hun
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    show (radialMap v y : EuclideanSpace ℝ (Fin 4)) = u.1
    rw [coe_radialMap v (h.point_ne_zero hy), ← hcu]
    have hn : c * ‖point v y‖ = 1 := by
      rw [← hun, ← hcu, norm_smul, Real.norm_of_nonneg hc0.le]
    exact congrArg (· • point v y) (eq_inv_of_mul_eq_one_left hn).symm

/-- The triangulation of the round sphere. -/
def IsRadial.roundTriangulation : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  .ofHomeomorph K h.exists_homeomorph.choose

/-- Its map. -/
theorem IsRadial.toHomeomorph_roundTriangulation (y : K.stdRealization) :
    h.roundTriangulation.toHomeomorph y = radialMap v y :=
  h.exists_homeomorph.choose_spec y

/-- It is of class `C¹`. -/
theorem IsRadial.isOfClass_roundTriangulation : h.roundTriangulation.IsOfClass (𝓡 3) 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  refine ⟨le_rfl, fun (s : Finset (Fin m)) hs => ⟨radialMap v,
    fun y _ => (h.toHomeomorph_roundTriangulation y).symm,
    ((contMDiffOn_radialMap v).of_le (by simp)).mono fun w hw =>
      h.point_ne_zero (closedFace_subset_realization _ hs hw),
    fun (y : Fin m → ℝ) hy L hL (t : Fin m → ℝ) ht hsum hLt => ?_⟩⟩
  have hy0 : point v y ≠ 0 := h.point_ne_zero (closedFace_subset_realization _ hs hy)
  have hd := (differentiableAt_norm_inv_smul (point v) hy0).hasFDerivAt
  have hgf : ∀ w ∈ closedFace s, (radialMap v w : EuclideanSpace ℝ (Fin 4)) =
      ‖point v w‖⁻¹ • point v w := fun w hw =>
    coe_radialMap v (h.point_ne_zero (closedFace_subset_realization _ hs hw))
  obtain ⟨ν, hν⟩ := exists_eq_smul_add_of_hasFDerivAt_norm_inv_smul (point v) hy0 hd t
  have e := mvfderiv_coe_sphere_apply_of_sum_eq_zero (n := 3) hL hgf hd.hasFDerivWithinAt hy ht hsum
  replace hν : point v t = ν • point v y := by
    rw [hLt, map_zero] at e
    exact hν.trans ((congrArg (fun z => ν • point v y + ‖point v y‖ • z) e.symm).trans
      (by rw [smul_zero, add_zero]))
  rw [← map_smul, ← sub_eq_zero, ← map_sub] at hν
  have hz : ∀ i, i ∉ s → (t - ν • y) i = 0 := fun i hi => by
    show t i - ν * y i = 0
    rw [ht i hi, hy.2 i hi, mul_zero, sub_zero]
  have h0 : t - ν • y = 0 := h.kernel s hs _ hz hν
  have h2 : ∑ j, (t - ν • y) j = -ν := by
    show ∑ j, (t j - ν * y j) = -ν
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ j : Fin m, t j = 0 from hsum,
      show ∑ j : Fin m, y j = 1 from hy.1.2, mul_one, zero_sub]
  have hν0 : ν = 0 := by rw [h0] at h2; simp at h2; linarith
  rw [hν0, zero_smul, sub_zero] at h0
  exact h0

/-- The triangulation, on the sphere charted over the half-space. -/
def IsRadial.triangulation :
    TriangulationB (OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  h.roundTriangulation.mapHomeomorph (ModelChange.homeomorph _ _ _)

/-- It is of class `C¹`. -/
theorem IsRadial.isOfClass_triangulation : h.triangulation.IsOfClass (𝓡∂ 3) 1 :=
  h.isOfClass_roundTriangulation.map_diffeomorph
    (OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)

/-- An ordered tetrahedron with positive determinant is positive for the orientation of the
sphere. -/
theorem IsRadial.isPositiveOrdering {s : Fin 4 → Fin m} (hs : Function.Injective s)
    (hf : Finset.univ.image s ∈ K.faces)
    (hd : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (v ∘ s)) :
    h.triangulation.IsPositiveOrdering
      (OverHalfSpace.orientation 3 (sphereOrientation 3)) s := by
  have hmem : ∀ t : TriangulationB.openSimplex 3,
      (stdSimplex.map s (TriangulationB.barycentric t) : Fin m → ℝ) ∈ K.stdRealization :=
    fun t => map_mem_realization _ s hf (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) _
  have hp : ∀ t : TriangulationB.openSimplex 3,
      point v (stdSimplex.map s (TriangulationB.barycentric t)) =
        (v ∘ s) 0 + ∑ i, t.1 i • ((v ∘ s) i.succ - (v ∘ s) 0) := fun t =>
    (point_apply v _).trans (sum_map_barycentric_smul v s t)
  set c : TriangulationB.openSimplex 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun t => radialMap v (stdSimplex.map s (TriangulationB.barycentric t))
  have h0 : ∀ t : TriangulationB.openSimplex 3,
      (v ∘ s) 0 + ∑ i, t.1 i • ((v ∘ s) i.succ - (v ∘ s) 0) ≠ 0 := fun t => by
    rw [← hp t]; exact h.point_ne_zero (hmem t)
  have hc : ∀ t : TriangulationB.openSimplex 3, (c t : EuclideanSpace ℝ (Fin 4)) = _ := fun t => by
    rw [show c t = _ from rfl, coe_radialMap v (h.point_ne_zero (hmem t)), hp t]
  refine ⟨hs, hf, fun t => ModelChange.equiv _ _ _ (c t), fun t => ?_, ?_⟩
  · exact congrArg (ModelChange.homeomorph _ _ _)
      (h.toHomeomorph_roundTriangulation ⟨_, hmem t⟩).symm
  · exact (ModelChange.preserves_equiv_comp_iff _ _
      ((contMDiff_of_radial (v ∘ s) h0 hc).mdifferentiable one_ne_zero)).2 fun t =>
        (preservesAt_of_radial_iff (v ∘ s) h0 hc t).2 hd

end DefectTQFT.RTDefect.RadialSphere

end
