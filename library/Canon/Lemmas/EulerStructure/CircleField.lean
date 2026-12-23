/-
The singular vector field of the circle triangulated by the boundary of a triangle.
-/
import Canon.Lemmas.Triangulation.TriangulatedCircle

/-!
# The singular vector field of the triangulated circle

On the circle `ℝ / ℤ` triangulated by the boundary of a triangle, with vertices at the angles
`0`, `1 / 3` and `2 / 3`, the image of the vector field with components
`y i * (∑ j, y j ^ 2 - y i)` of the barycentric coordinates is the field
`t (1 - t) (1 - 2 t) / 3` times the unit field, where `t` is the fractional part of three times
the angle: it vanishes at the vertices and at the midpoints of the edges, and on every edge it
points from the two vertices towards the midpoint.

## Main definitions

* `Manifold.FlatTorus.circleProfile`: the coefficient of this field.
* `Manifold.FlatTorus.circleGap`: the closed arc of angles from `1 / 24` to `1 / 8`, inside the
  first half of the edge from the vertex `0` to the vertex `1`, on which the coefficient is at
  least `1 / 200`.
-/

open Set Topology
open scoped Manifold

namespace Manifold.FlatTorus

/-- The coefficient of the singular vector field of the triangulated circle: at the point of
angle `θ` it is `t (1 - t) (1 - 2 t) / 3` for the fractional part `t` of `3 θ`. -/
noncomputable def circleProfile (q : FlatTorus 1) : ℝ :=
  (fun t : ℝ => t * (1 - t) * (1 - 2 * t) / 3) (Int.fract (3 * lift q 0))

/-- The value of `circleProfile` at the point of angle `θ`. -/
theorem circleProfile_angle (θ : ℝ) :
    circleProfile (angle θ) =
      Int.fract (3 * θ) * (1 - Int.fract (3 * θ)) * (1 - 2 * Int.fract (3 * θ)) / 3 := by
  obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 ((angle_eq_proj_lift (angle θ)).symm.trans rfl)
  have h : 3 * lift (angle θ) 0 = 3 * θ + ((3 * n : ℤ) : ℝ) := by
    push_cast
    linarith
  unfold circleProfile
  simp only [h, Int.fract_add_intCast]

/-- The coefficient `circleProfile` is a continuous function on the circle. -/
theorem continuous_circleProfile : Continuous circleProfile := by
  rw [isQuotientMap_proj.continuous_iff]
  have h1 : Continuous ((fun t : ℝ => t * (1 - t) * (1 - 2 * t) / 3) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have h2 : (circleProfile ∘ proj : EuclideanSpace ℝ (Fin 1) → ℝ) =
      fun x => ((fun t : ℝ => t * (1 - t) * (1 - 2 * t) / 3) ∘ Int.fract) (3 * x 0) := by
    funext x
    rw [Function.comp_apply, ← angle_apply_zero x, circleProfile_angle]
    rfl
  rw [h2]
  exact h1.comp (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 1)).continuous))

/-- The closed arc of the circle of angles from `1 / 24` to `1 / 8`. -/
def circleGap : Set (FlatTorus 1) := angle '' Icc (1 / 24 : ℝ) (1 / 8)

/-- On the arc of angles from `1 / 24` to `1 / 8` the coefficient `circleProfile` is at least
`1 / 200`. -/
theorem le_circleProfile_of_mem_circleGap {q : FlatTorus 1} (hq : q ∈ circleGap) :
    1 / 200 ≤ circleProfile q := by
  obtain ⟨θ, hθ, rfl⟩ := hq
  have hf : Int.fract (3 * θ) = 3 * θ :=
    Int.fract_eq_self.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [circleProfile_angle, hf]
  have h1 : (1 : ℝ) / 8 ≤ 3 * θ := by linarith [hθ.1]
  have h2 : 3 * θ ≤ 3 / 8 := by linarith [hθ.2]
  have h3 : (1 / 8 : ℝ) * (5 / 8) ≤ 3 * θ * (1 - 3 * θ) :=
    mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
  have h4 : (1 / 8 : ℝ) * (5 / 8) * (1 / 4) ≤ 3 * θ * (1 - 3 * θ) * (1 - 2 * (3 * θ)) :=
    mul_le_mul h3 (by linarith) (by norm_num) (le_trans (by norm_num) h3)
  linarith

end Manifold.FlatTorus

namespace AbstractSimplicialComplex

open Manifold.FlatTorus

/-- The coefficient `circleProfile` at the image of a point of the closed edge opposite to the
vertex `j`: it is `t (1 - t) (1 - 2 t) / 3` for the barycentric coordinate `t` at the vertex
`j + 2`. -/
theorem circleProfile_hollowTriangleHomeomorph {s : Finset (Fin 3)} {j : Fin 3} (hj : j ∉ s)
    (y : hollowTriangle.stdRealization) (hy : (y : Fin 3 → ℝ) ∈ closedFace s) :
    circleProfile (hollowTriangleHomeomorph y) =
      (y : Fin 3 → ℝ) (j + 2) * (1 - (y : Fin 3 → ℝ) (j + 2)) *
        (1 - 2 * (y : Fin 3 → ℝ) (j + 2)) / 3 := by
  rw [hollowTriangleHomeomorph_eq hj y hy, circleProfile_angle]
  have h3 : 3 * hollowTriangleEdgeAngle j y =
      (y : Fin 3 → ℝ) (j + 2) + ((((j + 1 : Fin 3) : ℕ) : ℤ) : ℝ) := by
    unfold hollowTriangleEdgeAngle
    push_cast
    ring
  rw [h3, Int.fract_add_intCast]
  have h0 : 0 ≤ (y : Fin 3 → ℝ) (j + 2) := hy.1.1 (j + 2)
  have h1 : (y : Fin 3 → ℝ) (j + 2) ≤ 1 := by
    have h := hy.1.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => hy.1.1 i) (Finset.mem_univ (j + 2))
  rcases h1.lt_or_eq with h1 | h1
  · rw [Int.fract_eq_self.2 ⟨h0, h1⟩]
  · rw [h1]
    norm_num

/-- The vector field with components `y i * (∑ k, y k ^ 2 - y i)` at a point `y` of a closed
simplex is tangent to the simplex. -/
theorem sum_mul_sum_sq_sub_eq_zero {n : ℕ} {y : Fin n → ℝ} (hy : ∑ i, y i = 1) :
    ∑ i, y i * (∑ k, y k ^ 2 - y i) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy, one_mul]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => sq (y i)

/-- On the circle triangulated by the boundary of a triangle, the image of the vector field with
components `y i * (∑ k, y k ^ 2 - y i)` under a derivative of the homeomorphism within a closed
simplex is `circleProfile` times the unit vector. -/
theorem hollowTriangle_hasMFDerivWithinAt_field {s : Finset (Fin 3)}
    (hs : s ∈ hollowTriangle.faces) {g : (Fin 3 → ℝ) → Manifold.FlatTorus 1}
    (hg : ∀ y : hollowTriangle.stdRealization, (y : Fin 3 → ℝ) ∈ closedFace s →
      g y = hollowTriangleHomeomorph y)
    (y : hollowTriangle.stdRealization) (hy : (y : Fin 3 → ℝ) ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (y : Fin 3 → ℝ) →L[ℝ] TangentSpace (𝓡 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) g (closedFace s) y L) :
    L (fun i => (y : Fin 3 → ℝ) i * (∑ k, (y : Fin 3 → ℝ) k ^ 2 - (y : Fin 3 → ℝ) i)) =
      circleProfile (hollowTriangleHomeomorph y) •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨j, hj⟩ := exists_notMem_of_mem_hollowTriangle hs
  rw [hollowTriangle_hasMFDerivWithinAt_apply hj hs hg hy hL
    (fun i hi => by rw [hy.2 i hi, zero_mul]) (sum_mul_sum_sq_sub_eq_zero hy.1.2),
    circleProfile_hollowTriangleHomeomorph hj y hy]
  congr 1
  have h0 : (y : Fin 3 → ℝ) j = 0 := hy.2 j hj
  have hsum : (y : Fin 3 → ℝ) 0 + (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2 = 1 := by
    have h := hy.1.2
    rwa [Fin.sum_univ_three] at h
  rw [Fin.sum_univ_three]
  fin_cases j
  · have e2 : ((0 : Fin 3) + 2 : Fin 3) = 2 := rfl
    simp only [Fin.zero_eta, e2] at h0 ⊢
    have h1 : (y : Fin 3 → ℝ) 1 = 1 - (y : Fin 3 → ℝ) 2 := by linarith
    rw [h0, h1]
    ring
  · have e2 : ((1 : Fin 3) + 2 : Fin 3) = 0 := rfl
    simp only [Fin.mk_one, e2] at h0 ⊢
    have h1 : (y : Fin 3 → ℝ) 2 = 1 - (y : Fin 3 → ℝ) 0 := by linarith
    rw [h0, h1]
    ring
  · have e2 : ((2 : Fin 3) + 2 : Fin 3) = 1 := rfl
    simp only [Fin.reduceFinMk, e2] at h0 ⊢
    have h1 : (y : Fin 3 → ℝ) 0 = 1 - (y : Fin 3 → ℝ) 1 := by linarith
    rw [h0, h1]
    ring

end AbstractSimplicialComplex
