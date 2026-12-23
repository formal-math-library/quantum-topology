import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Geometry.Manifold.Corners.CriticalPoint.Sanity

open Set
open scoped ContDiff

noncomputable section

namespace CornerProductMapExamples

open CriticalPointSanity

/-- The point `(a, b)` of the quadrant `ℝ^2_+ = [0, ∞)²`, for `a, b ≥ 0`. -/
def quadPt2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : EuclideanQuadrant 2 :=
  ⟨a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1, fun i => by
    fin_cases i <;> simp [ha, hb]⟩

theorem quadPt2_apply_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (quadPt2 a b ha hb).1 0 = a := by
  simp [quadPt2]

theorem quadPt2_apply_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (quadPt2 a b ha hb).1 1 = b := by
  simp [quadPt2]

/-- The product map `(x, y) ↦ x y` of the quadrant `ℝ^2_+` onto the half-line `ℝ^1_+`. -/
def mulMap (x : EuclideanQuadrant 2) : EuclideanQuadrant 1 :=
  quadrantPt (x.1 0 * x.1 1) (mul_nonneg (x.2 0) (x.2 1))

theorem continuous_coord₂ (i : Fin 2) : Continuous fun x : EuclideanQuadrant 2 => x.1 i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

/-- The product map `(x, y) ↦ x y` of `ℝ^2_+` onto `ℝ^1_+` is smooth for the identity atlases: it is
continuous, and its chart representative is the restriction of the polynomial map
`y ↦ (y₁ y₂) e₁` of `ℝ^2` into `ℝ^1`, which is `C^∞` on all of `ℝ^2` (an open set containing the
quadrant, its corner and both edges included).
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_mulMap : (reflAtlas 2).IsSmoothMap (reflAtlas 1) mulMap := by
  refine ⟨Continuous.subtype_mk
    (((continuous_coord₂ 0).mul (continuous_coord₂ 1)).smul continuous_const) _,
    fun φ hφ ψ hψ => ?_⟩
  change φ = OpenPartialHomeomorph.refl _ at hφ
  change ψ = OpenPartialHomeomorph.refl _ at hψ
  subst hφ hψ
  refine ⟨univ, fun y => (y 0 * y 1) • EuclideanSpace.single 0 1, isOpen_univ, subset_univ _,
    ?_, fun y _ => rfl⟩
  exact ContDiff.contDiffOn (by fun_prop)

/-- The product map at `(2, 3)` is `6`. -/
theorem mulMap_quadPt2_two_three :
    (mulMap (quadPt2 2 3 zero_le_two zero_le_three)).1 0 = 6 := by
  rw [mulMap, quadrantPt_apply, quadPt2_apply_zero, quadPt2_apply_one]
  norm_num

/-- The product map is not injective and not constant: the corner `(0, 0)` and the edge point
`(0, 5)` of `ℝ^2_+` both go to `0`, while `(2, 3)` goes to `6 ≠ 0`. -/
theorem mulMap_corner_eq_edge_ne :
    mulMap 0 = mulMap (quadPt2 0 5 le_rfl (by norm_num)) ∧
      mulMap 0 ≠ mulMap (quadPt2 2 3 zero_le_two zero_le_three) := by
  have h0 : (0 : EuclideanQuadrant 2).1 = 0 := rfl
  have hz : (mulMap 0).1 0 = 0 := by
    rw [mulMap, quadrantPt_apply, h0]
    simp
  refine ⟨?_, fun h => ?_⟩
  · rw [eq_quadrantPt (mulMap 0), eq_quadrantPt (mulMap (quadPt2 0 5 le_rfl (by norm_num)))]
    congr 1
    rw [hz, mulMap, quadrantPt_apply, quadPt2_apply_zero]
    simp
  · have h1 := congrArg (fun x : EuclideanQuadrant 1 => x.1 0) h
    simp only [hz, mulMap_quadPt2_two_three] at h1
    norm_num at h1

/-- The map `(x, y) ↦ √(x y)` of `ℝ^2_+` onto `ℝ^1_+`. -/
def sqrtMulMap (x : EuclideanQuadrant 2) : EuclideanQuadrant 1 :=
  quadrantPt √(x.1 0 * x.1 1) (Real.sqrt_nonneg _)

theorem continuous_sqrtMulMap : Continuous sqrtMulMap :=
  Continuous.subtype_mk ((Real.continuous_sqrt.comp
    ((continuous_coord₂ 0).mul (continuous_coord₂ 1))).smul continuous_const) _

/-- The line `t ↦ (t, 1)` of `ℝ^2`, read on `ℝ^1`: it meets the quadrant's edge `{x = 0}` at
`(0, 1)`. -/
def edgeLine (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  z 0 • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

theorem contDiff_edgeLine : ContDiff ℝ ∞ edgeLine := by
  unfold edgeLine
  fun_prop

theorem edgeLine_quadrant (y : EuclideanQuadrant 1) :
    edgeLine y.1 = (quadPt2 (y.1 0) 1 (y.2 0) zero_le_one).1 := by
  simp [edgeLine, quadPt2]

/-- Near miss: the continuous map `(x, y) ↦ √(x y)` of `ℝ^2_+` onto `ℝ^1_+` is not smooth for the
identity atlases. Along the line `y = 1` through the edge point `(0, 1)` a `C^∞` extension would
restrict to a `C^∞` extension of `t ↦ √t` near `0`, which does not exist
(`CriticalPointSanity.not_smooth_extension_sqrt`). Only the chart clause fails.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem not_isSmoothMap_sqrtMulMap : ¬(reflAtlas 2).IsSmoothMap (reflAtlas 1) sqrtMulMap := by
  intro h
  obtain ⟨W, g, hW, hS, hg, hfg⟩ := h.2 _ rfl _ rfl
  have hgL : ContDiffOn ℝ ∞ (fun z => g (edgeLine z) 0) (edgeLine ⁻¹' W) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn
      (hg.comp contDiff_edgeLine.contDiffOn (mapsTo_preimage edgeLine W))
  refine not_smooth_extension_sqrt (W := edgeLine ⁻¹' W)
    (g := fun z => g (edgeLine z) 0 • EuclideanSpace.single 0 1)
    (hW.preimage contDiff_edgeLine.continuous) ?_ (hgL.smul contDiffOn_const) fun y => ?_
  · have hmem := hS ⟨quadPt2 0 1 le_rfl zero_le_one, by simp, rfl⟩
    have h0 : edgeLine 0 = (quadPt2 0 1 le_rfl zero_le_one).1 := by simp [edgeLine, quadPt2]
    show edgeLine 0 ∈ W
    rw [h0]
    exact hmem
  · have h1 : g (edgeLine y.1) 0 = (sqrtMulMap (quadPt2 (y.1 0) 1 (y.2 0) zero_le_one)).1 0 := by
      rw [edgeLine_quadrant y, hfg _ (by simp)]
      rfl
    have h2 : (g (edgeLine y.1) 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
        g (edgeLine y.1) 0 := by simp
    rw [h2, h1, sqrtMulMap, quadrantPt_apply, quadPt2_apply_zero, quadPt2_apply_one, mul_one]

/-- The product and its square root part the chart clause: both are continuous maps of `ℝ^2_+`
onto `ℝ^1_+`; the product is smooth, `(x, y) ↦ √(x y)` is not.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_mulMap_and_not_sqrtMulMap :
    (reflAtlas 2).IsSmoothMap (reflAtlas 1) mulMap ∧ Continuous sqrtMulMap ∧
      ¬(reflAtlas 2).IsSmoothMap (reflAtlas 1) sqrtMulMap :=
  ⟨isSmoothMap_mulMap, continuous_sqrtMulMap, not_isSmoothMap_sqrtMulMap⟩

/-- The square root `x ↦ √x` of `ℝ^1_+` is smooth from the identity atlas to the atlas `{x ↦ x²}`:
the target chart `ψ = (x ↦ x²)` turns the representative `ψ ∘ √ ∘ id` into the identity of
`ℝ^1_+`, the restriction of the identity of `ℝ^1`, `C^∞` everywhere. With
`CriticalPointSanity.not_isSmoothMap_sqrtMap` this shows that the predicate sees the atlases: one
continuous map, smooth for one pair of atlases and not for another.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_sqrtMap_reflAtlas_sqAtlas : (reflAtlas 1).IsSmoothMap sqAtlas sqrtMap := by
  refine ⟨continuous_sqrtMap, fun φ hφ ψ hψ => ?_⟩
  change φ = OpenPartialHomeomorph.refl _ at hφ
  change ψ = sqHomeomorph.toOpenPartialHomeomorph at hψ
  subst hφ hψ
  refine ⟨univ, id, isOpen_univ, subset_univ _, contDiffOn_id, fun y _ => ?_⟩
  change y.1 = (sqHomeomorph (sqHomeomorph.symm y)).1
  rw [sqHomeomorph.apply_symm_apply]

/-- The square map `x ↦ x²` of `ℝ^1_+` is smooth from the atlas `{x ↦ x²}` to the identity atlas:
the source chart `φ = (x ↦ x²)` has inverse `√`, and the representative `x² ∘ √` is the identity of
`ℝ^1_+`, the restriction of the identity of `ℝ^1`.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_sqMap_sqAtlas_reflAtlas : sqAtlas.IsSmoothMap (reflAtlas 1) sqMap := by
  refine ⟨continuous_quadrantPt (continuous_coord₁.pow 2) _, fun φ hφ ψ hψ => ?_⟩
  change φ = sqHomeomorph.toOpenPartialHomeomorph at hφ
  change ψ = OpenPartialHomeomorph.refl _ at hψ
  subst hφ hψ
  refine ⟨univ, id, isOpen_univ, subset_univ _, contDiffOn_id, fun y _ => ?_⟩
  change y.1 = (sqHomeomorph (sqHomeomorph.symm y)).1
  rw [sqHomeomorph.apply_symm_apply]

/-- The square root parts the atlases: it is smooth from the identity atlas to the atlas
`{x ↦ x²}`, and not smooth for the identity atlas on both sides.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_sqrtMap_sqAtlas_and_not_reflAtlas :
    (reflAtlas 1).IsSmoothMap sqAtlas sqrtMap ∧ ¬(reflAtlas 1).IsSmoothMap (reflAtlas 1) sqrtMap :=
  ⟨isSmoothMap_sqrtMap_reflAtlas_sqAtlas, not_isSmoothMap_sqrtMap⟩

end CornerProductMapExamples
