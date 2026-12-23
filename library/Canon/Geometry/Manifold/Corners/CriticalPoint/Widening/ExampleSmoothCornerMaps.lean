import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Geometry.Manifold.Corners.CriticalPoint.Sanity

open Set
open scoped ContDiff

noncomputable section

namespace SmoothCornerMapExamples

open CriticalPointSanity

/-- The square map `x ↦ x²` of the half-line `ℝ^1_+ = [0, ∞)` is smooth for the identity atlas
on both sides: it is continuous, and its chart representative is the restriction of the
polynomial map `y ↦ y₁² e₁` of `ℝ^1`, which is `C^∞` on all of `ℝ^1` (an open set containing
the half-line, boundary point `0` included).
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_sqMap : (reflAtlas 1).IsSmoothMap (reflAtlas 1) sqMap := by
  refine ⟨continuous_quadrantPt (continuous_coord₁.pow 2) _, fun φ hφ ψ hψ => ?_⟩
  change φ = OpenPartialHomeomorph.refl _ at hφ
  change ψ = OpenPartialHomeomorph.refl _ at hψ
  subst hφ hψ
  refine ⟨univ, fun y => (y 0) ^ 2 • EuclideanSpace.single 0 1, isOpen_univ, subset_univ _,
    ?_, fun y _ => rfl⟩
  exact ContDiff.contDiffOn (by fun_prop)

/-- The square map of `ℝ^1_+` is not the identity: it sends the point `2` to the point `4`. -/
theorem sqMap_quadrantPt_two : (sqMap (quadrantPt 2 zero_le_two)).1 0 = 4 := by
  rw [sqMap, quadrantPt_apply, quadrantPt_apply]
  norm_num

/-- The square map of `ℝ^1_+` differs from the identity map. -/
theorem sqMap_ne_id : sqMap ≠ id := fun h => by
  have h2 := sqMap_quadrantPt_two
  rw [h, id, quadrantPt_apply] at h2
  norm_num at h2

/-- The square map `x ↦ x²` of `ℝ^1_+` is smooth also when the source carries the atlas of the
identity charts of all open subsets of `ℝ^1_+` (every chart of the source is tested, not one):
on each chart `U ↪ ℝ^1_+` the representative is again the restriction of `y ↦ y₁² e₁`.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_sqMap_openAtlas : (openAtlas 1).IsSmoothMap (reflAtlas 1) sqMap := by
  refine ⟨continuous_quadrantPt (continuous_coord₁.pow 2) _, fun φ hφ ψ hψ => ?_⟩
  obtain ⟨U, hU, rfl⟩ := hφ
  change ψ = OpenPartialHomeomorph.refl _ at hψ
  subst hψ
  refine ⟨univ, fun y => (y 0) ^ 2 • EuclideanSpace.single 0 1, isOpen_univ, subset_univ _,
    ?_, fun y _ => rfl⟩
  exact ContDiff.contDiffOn (by fun_prop)

/-- The pair `x ↦ x²`, `x ↦ √x` of mutually inverse homeomorphisms of `ℝ^1_+` parts the two
clauses of smoothness: both maps are continuous, the square map is smooth, while the square
root is not (its chart representative has no `C^∞` extension to an open set around `0`).
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_sqMap_and_not_sqrtMap :
    (reflAtlas 1).IsSmoothMap (reflAtlas 1) sqMap ∧ Continuous sqrtMap ∧
      ¬(reflAtlas 1).IsSmoothMap (reflAtlas 1) sqrtMap :=
  ⟨isSmoothMap_sqMap, continuous_sqrtMap, not_isSmoothMap_sqrtMap⟩

/-- The curve `t ↦ (t, t²)` of `ℝ^1_+` into the quadrant `ℝ^2_+ = [0, ∞)²`. -/
def parabolaMap (x : EuclideanQuadrant 1) : EuclideanQuadrant 2 :=
  ⟨x.1 0 • EuclideanSpace.single 0 1 + (x.1 0) ^ 2 • EuclideanSpace.single 1 1, fun i => by
    fin_cases i <;> simp [x.2 0]⟩

/-- The curve `t ↦ (t, t²)` of `ℝ^1_+` into `ℝ^2_+` is smooth for the identity atlases (a map
between quadrants of dimensions `1` and `2`): it is continuous, and its chart representative is
the restriction of the polynomial map `y ↦ (y₁, y₁²)` of `ℝ^1` into `ℝ^2`, `C^∞` on all of `ℝ^1`.
Catalogue: qt-def-smooth-map-between-manifolds-with-corners. -/
theorem isSmoothMap_parabolaMap : (reflAtlas 1).IsSmoothMap (reflAtlas 2) parabolaMap := by
  refine ⟨Continuous.subtype_mk ((continuous_coord₁.smul continuous_const).add
    ((continuous_coord₁.pow 2).smul continuous_const)) _, fun φ hφ ψ hψ => ?_⟩
  change φ = OpenPartialHomeomorph.refl _ at hφ
  change ψ = OpenPartialHomeomorph.refl _ at hψ
  subst hφ hψ
  refine ⟨univ, fun y => y 0 • EuclideanSpace.single 0 1 + (y 0) ^ 2 • EuclideanSpace.single 1 1,
    isOpen_univ, subset_univ _, ?_, fun y _ => rfl⟩
  exact ContDiff.contDiffOn (by fun_prop)

/-- The curve `t ↦ (t, t²)` at `t = 2` is the point `(2, 4)` of `ℝ^2_+`. -/
theorem parabolaMap_quadrantPt_two :
    (parabolaMap (quadrantPt 2 zero_le_two)).1 0 = 2 ∧
      (parabolaMap (quadrantPt 2 zero_le_two)).1 1 = 4 := by
  simp [parabolaMap, quadrantPt_apply]
  norm_num

/-- The curve `t ↦ (t, t²)` sends the boundary point `0` of `ℝ^1_+` to the corner `(0, 0)` of
`ℝ^2_+`, and takes two different values at `0` and `2`. -/
theorem parabolaMap_zero_ne_two :
    parabolaMap 0 = 0 ∧ parabolaMap 0 ≠ parabolaMap (quadrantPt 2 zero_le_two) := by
  have hz1 : (0 : EuclideanQuadrant 1).1 = 0 := rfl
  have hz2 : (0 : EuclideanQuadrant 2).1 = 0 := rfl
  have h0 : parabolaMap 0 = 0 := by
    ext i
    simp [parabolaMap, hz1, hz2]
  refine ⟨h0, fun h => ?_⟩
  have h1 := congrArg (fun x : EuclideanQuadrant 2 => x.1 0) h
  simp only [h0, hz2] at h1
  rw [parabolaMap_quadrantPt_two.1] at h1
  norm_num at h1

end SmoothCornerMapExamples
