/-
Polar coordinates around the zero section of a trivial bundle: the model of a real blow-up.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.RadialCollar
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Ray

/-!
# The model of a real blow-up

For a manifold `Y`, the product of `Y` with the half line and the unit sphere of `ℝᵏ⁺¹` is a
manifold with boundary, and `(y, r, u) ↦ (y, r u)` maps it smoothly to `Y × ℝᵏ⁺¹`.  Over the
complement of `Y × 0` this map is a diffeomorphism, and the part `r = 0` of the boundary is `Y`
times the unit sphere, the sphere bundle of the normal spaces of `Y × 0`; an inward vector at
`(y, 0, u)` goes to a multiple `≥ 0` of `u`, up to vectors of `Y`.

## Main results

* `ComplementaryLemmas.RealBlowUp.contMDiff_polar`, `ComplementaryLemmas.RealBlowUp.bijOn_polar`,
  `ComplementaryLemmas.RealBlowUp.isLocalDiffeomorphAt_polar`: the blow-down map of the model.
* `ComplementaryLemmas.RealBlowUp.isBoundaryPoint_of_halfLineCoord_eq_zero`,
  `ComplementaryLemmas.RealBlowUp.boundary_polarModel`: its boundary.
* `ComplementaryLemmas.RealBlowUp.mfderiv_polar_apply`: its derivative at a boundary point.
-/

open Set Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}

/-- The Euclidean space of dimension `d`. -/
abbrev 𝔼 (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- The unit sphere of dimension `d`. -/
abbrev 𝕊 (d : ℕ) : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The model with corners of the polar coordinates `Y × [0, ∞) × Sᵏ`. -/
abbrev polarModel (k : ℕ) :
    ModelWithCorners ℝ (F × 𝔼 1 × 𝔼 k) (ModelProd G (ModelProd (EuclideanHalfSpace 1) (𝔼 k))) :=
  K.prod ((𝓡∂ 1).prod (𝓡 k))

/-- The model with corners of the product `Y × ℝᵈ`. -/
abbrev normalModel (d : ℕ) : ModelWithCorners ℝ (F × 𝔼 d) (ModelProd G (𝔼 d)) := K.prod 𝓘(ℝ, 𝔼 d)

/-- The point `(y, r u)` with the polar coordinates `(y, r, u)`. -/
def polar {Y : Type*} (b : Y × EuclideanHalfSpace 1 × 𝕊 k) : Y × 𝔼 (k + 1) :=
  (b.1, halfLineCoord b.2.1 • (b.2.2 : 𝔼 (k + 1)))

/-- Polar coordinates are smooth. -/
theorem contMDiff_polar :
    ContMDiff (polarModel K k) (normalModel K (k + 1)) ∞ (polar (Y := Y) (k := k)) := by
  have : Fact (finrank ℝ (𝔼 (k + 1)) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_fst.prodMk ((contMDiff_halfLineCoord.comp (contMDiff_fst.comp
    contMDiff_snd)).smul ((contMDiff_coe_sphere).comp (contMDiff_snd.comp contMDiff_snd)))

section Inverse

variable {Y : Type*}

/-- The polar coordinates of a point outside `Y × 0`. -/
def polarInv (p : Y × 𝔼 (k + 1)) : Y × EuclideanHalfSpace 1 × 𝕊 k :=
  (p.1, halfLineMk ‖p.2‖, Schoenflies.sphereRetraction k p.2)

/-- The blow-down map sends exactly the points of radius zero into `Y × 0`. -/
theorem polar_snd_eq_zero_iff {b : Y × EuclideanHalfSpace 1 × 𝕊 k} :
    (polar b).2 = 0 ↔ halfLineCoord b.2.1 = 0 := by
  have h : (b.2.2 : 𝔼 (k + 1)) ≠ 0 := ne_zero_of_mem_unit_sphere b.2.2
  exact ⟨fun h0 => (smul_eq_zero.1 h0).resolve_right h, fun h0 => by rw [polar, h0, zero_smul]⟩

/-- The polar coordinates of `polar b` are `b`, outside the boundary. -/
theorem polarInv_polar {b : Y × EuclideanHalfSpace 1 × 𝕊 k} (hb : halfLineCoord b.2.1 ≠ 0) :
    polarInv (polar b) = b := by
  have h0 : 0 < halfLineCoord b.2.1 := lt_of_le_of_ne (halfLineCoord_nonneg _) (Ne.symm hb)
  have hu : ‖(b.2.2 : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 b.2.2.2
  have hn : ‖(polar b).2‖ = halfLineCoord b.2.1 := by
    rw [polar, norm_smul, hu, mul_one, Real.norm_of_nonneg h0.le]
  refine Prod.ext rfl (Prod.ext ?_ (Subtype.ext ?_))
  · show halfLineMk ‖(polar b).2‖ = b.2.1
    rw [hn, halfLineMk_coord]
  · show (Schoenflies.sphereRetraction k (polar b).2 : 𝔼 (k + 1)) = b.2.2
    rw [Schoenflies.coe_sphereRetraction (mt polar_snd_eq_zero_iff.1 hb), hn, polar, smul_smul,
      inv_mul_cancel₀ hb, one_smul]

/-- The point with the polar coordinates of `p` is `p`, outside `Y × 0`. -/
theorem polar_polarInv {p : Y × 𝔼 (k + 1)} (hp : p.2 ≠ 0) : polar (polarInv p) = p := by
  refine Prod.ext rfl ?_
  show halfLineCoord (halfLineMk ‖p.2‖) • (Schoenflies.sphereRetraction k p.2 : 𝔼 (k + 1)) = p.2
  rw [halfLineCoord_mk_of_nonneg (norm_nonneg _), Schoenflies.coe_sphereRetraction hp, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

/-- The radius of a point is its distance from `Y × 0`. -/
theorem halfLineCoord_polarInv {p : Y × 𝔼 (k + 1)} :
    halfLineCoord (polarInv p).2.1 = ‖p.2‖ :=
  halfLineCoord_mk_of_nonneg (norm_nonneg _)

/-- The blow-down map is a bijection over the complement of `Y × 0`. -/
theorem bijOn_polar : BijOn (polar (Y := Y) (k := k)) {b | (polar b).2 ≠ 0} {p | p.2 ≠ 0} := by
  refine ⟨fun _ h => h, fun a ha b hb h => ?_, fun p hp => ⟨polarInv p, ?_, polar_polarInv hp⟩⟩
  · rw [← polarInv_polar (mt polar_snd_eq_zero_iff.2 ha), h,
      polarInv_polar (mt polar_snd_eq_zero_iff.2 hb)]
  · rw [mem_ofPred_eq, polar_polarInv hp]
    exact hp

end Inverse

/-- Polar coordinates are smooth outside `Y × 0`. -/
theorem contMDiffAt_polarInv {p : Y × 𝔼 (k + 1)} (hp : p.2 ≠ 0) :
    ContMDiffAt (normalModel K (k + 1)) (polarModel K k) ∞ (polarInv (Y := Y) (k := k)) p := by
  have h2 : ContMDiffAt (normalModel K (k + 1)) 𝓘(ℝ, 𝔼 (k + 1)) ∞
      (fun q : Y × 𝔼 (k + 1) => q.2) p := contMDiffAt_snd
  refine contMDiffAt_fst.prodMk (ContMDiffAt.prodMk ?_ ?_)
  · refine contMDiffAt_iff_halfLineCoord_comp.2 ?_
    have h1 : ContDiffAt ℝ ∞ (fun q : 𝔼 (k + 1) => ‖q‖) p.2 := contDiffAt_id.norm ℝ hp
    exact (h1.contMDiffAt.comp p h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => halfLineCoord_polarInv)
  · exact (contMDiffAt_sphereRetraction hp).comp p h2

/-- The model as a diffeomorphism between the complements of the boundary and of `Y × 0`. -/
def polarDiffeomorph : PartialDiffeomorph (polarModel K k) (normalModel K (k + 1))
    (Y × EuclideanHalfSpace 1 × 𝕊 k) (Y × 𝔼 (k + 1)) ∞ where
  toFun := polar
  invFun := polarInv
  source := {b | halfLineCoord b.2.1 ≠ 0}
  target := {p | p.2 ≠ 0}
  map_source' _ hb := mt polar_snd_eq_zero_iff.1 hb
  map_target' _ hp := by
    rw [mem_ofPred_eq, halfLineCoord_polarInv]
    exact norm_ne_zero_iff.2 hp
  left_inv' _ hb := polarInv_polar hb
  right_inv' _ hp := polar_polarInv hp
  open_source := isOpen_ne_fun (continuous_halfLineCoord.comp continuous_snd.fst) continuous_const
  open_target := isOpen_ne_fun continuous_snd continuous_const
  contMDiffOn_toFun := (contMDiff_polar K).contMDiffOn
  contMDiffOn_invFun := fun _ hp => (contMDiffAt_polarInv K hp).contMDiffWithinAt

/-- Outside the boundary the blow-down map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_polar {b : Y × EuclideanHalfSpace 1 × 𝕊 k} (hb : (polar b).2 ≠ 0) :
    IsLocalDiffeomorphAt (polarModel K k) (normalModel K (k + 1)) ∞ (polar (Y := Y) (k := k)) b :=
  ⟨polarDiffeomorph K, mt polar_snd_eq_zero_iff.2 hb, fun _ _ => rfl⟩

/-- The boundary of the half line is its end point. -/
theorem isBoundaryPoint_halfLine_iff {r : EuclideanHalfSpace 1} :
    r ∈ (𝓡∂ 1).boundary (EuclideanHalfSpace 1) ↔ halfLineCoord r = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff]
  simp only [extChartAt_self_eq, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- The points of radius zero are boundary points of the model. -/
theorem isBoundaryPoint_of_halfLineCoord_eq_zero {b : Y × EuclideanHalfSpace 1 × 𝕊 k}
    (hb : halfLineCoord b.2.1 = 0) :
    b ∈ (polarModel K k).boundary (Y × EuclideanHalfSpace 1 × 𝕊 k) := by
  rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_of_boundaryless_right]
  exact Or.inl ⟨trivial, isBoundaryPoint_halfLine_iff.2 hb, trivial⟩

/-- If `Y` has no boundary, then the boundary of the model consists of the points of radius
zero. -/
theorem boundary_polarModel [BoundarylessManifold K Y] :
    (polarModel K k).boundary (Y × EuclideanHalfSpace 1 × 𝕊 k) = {b | halfLineCoord b.2.1 = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_left,
    ModelWithCorners.boundary_of_boundaryless_right]
  ext b
  exact ⟨fun h => isBoundaryPoint_halfLine_iff.1 h.2.1,
    fun h => ⟨trivial, isBoundaryPoint_halfLine_iff.2 h, trivial⟩⟩

/-- The derivative of the coordinate of the half line is the coordinate of the line. -/
theorem hasMFDerivAt_coord (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) := by
  have key : ∀ q : EuclideanHalfSpace 1, writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) p halfLineCoord
      ((𝓡∂ 1) q) = (EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ) ((𝓡∂ 1) q) := fun q =>
    congrArg halfLineCoord ((𝓡∂ 1).left_inv q)
  refine ⟨continuous_halfLineCoord.continuousAt, (EuclideanSpace.proj (0 : Fin 1) :
    𝔼 1 →L[ℝ] ℝ).hasFDerivAt.hasFDerivWithinAt.congr ?_ (key p)⟩
  rintro _ ⟨q, rfl⟩
  exact key q

/-- **The derivative of the blow-down map at the boundary.**  At `(y, 0, u)` it sends the tangent
vector with the components `a` along `Y` and `t` along the half line to `(a, t u)`. -/
theorem mfderiv_polar_apply {b : Y × EuclideanHalfSpace 1 × 𝕊 k} (hb : halfLineCoord b.2.1 = 0)
    (v : F × 𝔼 1 × 𝔼 k) :
    (mfderiv (polarModel K k) (normalModel K (k + 1)) polar b v : F × 𝔼 (k + 1)) =
      (v.1, v.2.1 0 • (b.2.2 : 𝔼 (k + 1))) := by
  have : Fact (finrank ℝ (𝔼 (k + 1)) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : HasMFDerivAt (polarModel K k) 𝓘(ℝ, ℝ)
      (fun c : Y × EuclideanHalfSpace 1 × 𝕊 k => halfLineCoord c.2.1) b
      ((EuclideanSpace.proj (0 : Fin 1) : 𝔼 1 →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.fst ℝ (𝔼 1) (𝔼 k)).comp
          (ContinuousLinearMap.snd ℝ F (𝔼 1 × 𝔼 k)))) :=
    (hasMFDerivAt_coord b.2.1).comp b ((hasMFDerivAt_fst b.2).comp b (hasMFDerivAt_snd b))
  have h2 : HasMFDerivAt (polarModel K k) 𝓘(ℝ, 𝔼 (k + 1))
      (fun c : Y × EuclideanHalfSpace 1 × 𝕊 k => (c.2.2 : 𝔼 (k + 1))) b
      ((mfderiv (𝓡 k) 𝓘(ℝ, 𝔼 (k + 1)) (Subtype.val : 𝕊 k → 𝔼 (k + 1)) b.2.2).comp
        ((ContinuousLinearMap.snd ℝ (𝔼 1) (𝔼 k)).comp
          (ContinuousLinearMap.snd ℝ F (𝔼 1 × 𝔼 k)))) :=
    ((contMDiff_coe_sphere (m := ∞) b.2.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp b
      ((hasMFDerivAt_snd b.2).comp b (hasMFDerivAt_snd b))
  have h0 : HasMFDerivAt (polarModel K k) K
      (fun c : Y × EuclideanHalfSpace 1 × 𝕊 k => c.1) b (ContinuousLinearMap.fst ℝ F (𝔼 1 × 𝔼 k)) :=
    hasMFDerivAt_fst b
  have h3 : HasMFDerivAt (polarModel K k) 𝓘(ℝ, 𝔼 (k + 1)) (fun c => (polar c).2) b _ :=
    ⟨h1.1.smul h2.1, h1.2.smul h2.2⟩
  have h4 : (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ)) 0 = 0 := rfl
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv, hb, h4] at h3
  have h5 : HasMFDerivAt (polarModel K k) (normalModel K (k + 1)) polar b _ := h0.prodMk h3
  rw [h5.mfderiv]
  refine Prod.ext rfl ?_
  show (0 : ℝ) • (_ : 𝔼 (k + 1)) + v.2.1 0 • (b.2.2 : 𝔼 (k + 1)) = _
  rw [zero_smul, zero_add]

end ComplementaryLemmas.RealBlowUp
