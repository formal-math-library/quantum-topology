/-
The circle `ℝ / ℤ` as a triangulated manifold.
-/
import Canon.Lemmas.EulerStructure.CircleBall
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.Manifold.HomeomorphPullback

/-!
# The circle `ℝ / ℤ` as a triangulated manifold

Mathlib's circle `UnitAddCircle`, the quotient `ℝ / ℤ`, is homeomorphic to the flat torus of
dimension one.  With the charts of the flat torus, the local sections of the projection of the
line, it is a closed manifold of dimension one, and the triangulation of the flat torus by the
boundary of a triangle gives a `C¹` triangulation of it, with the same singular vector field.

## Main definitions

* `UnitAddCircle.toFlatTorus`: the homeomorphism onto the flat torus of dimension one.
* `UnitAddCircle.chartedSpace`, `UnitAddCircle.isManifold`: the manifold structure.  These are
  not instances; they are made local instances where they are used.
* `UnitAddCircle.triangulation`: the triangulation by the boundary of a triangle, with vertices
  at `0`, `1 / 3` and `2 / 3`.
* `UnitAddCircle.ballMap`: an open embedding of the line whose restriction to the open unit ball
  is onto the open arc from `1 / 8` to `25 / 24`.

## Main results

* `UnitAddCircle.triangulation_c1`: the triangulation is of class `C¹` on every closed simplex.
* `UnitAddCircle.triangulation_hasMFDerivWithinAt_field`: its singular vector field.
* `SmoothEulerStructure.isRelativeVectorField_unitAddCircle`: the unit vector field in the
  direction of increasing angles is a relative vector field.
-/

open Set Topology Metric
open scoped Manifold

namespace UnitAddCircle

open Manifold.FlatTorus AbstractSimplicialComplex

/-- The homeomorphism from the circle `ℝ / ℤ` onto the flat torus of dimension one. -/
noncomputable def toFlatTorus : UnitAddCircle ≃ₜ Manifold.FlatTorus 1 where
  toFun x := fun _ => x
  invFun q := q 0
  left_inv _ := rfl
  right_inv q := funext fun i => by rw [Subsingleton.elim i 0]
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

/-- The homeomorphism onto the flat torus sends the class of `t` to the point of angle `t`. -/
theorem toFlatTorus_coe (t : ℝ) : toFlatTorus (t : UnitAddCircle) = angle t := rfl

/-- The charts of the circle `ℝ / ℤ`: the local sections of the projection of the line, pulled
back from the flat torus of dimension one.  Not an instance. -/
@[reducible] noncomputable def chartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle :=
  toFlatTorus.chartedSpacePullback

attribute [local instance] chartedSpace

/-- With the local sections of the projection of the line as charts, the circle `ℝ / ℤ` is a
manifold. -/
theorem isManifold (n : WithTop ℕ∞) : IsManifold (𝓡 1) n UnitAddCircle :=
  toFlatTorus.isManifold_pullback (𝓡 1) n

attribute [local instance] isManifold

/-- The circle `ℝ / ℤ` triangulated by the boundary of a triangle, with vertices at `0`, `1 / 3`
and `2 / 3`, each edge running linearly over a third of the circle. -/
noncomputable abbrev triangulation : TriangulationB UnitAddCircle :=
  TriangulationB.ofHomeomorph hollowTriangle (hollowTriangleHomeomorph.trans toFlatTorus.symm)

/-- The triangulation of the circle `ℝ / ℤ` by the boundary of a triangle is of class `C¹` on
every closed simplex, with injective differential there. -/
theorem triangulation_c1 {s : Finset (Fin 3)} (hs : s ∈ hollowTriangle.faces) :
    ∃ g : (Fin 3 → ℝ) → UnitAddCircle,
      (∀ y : hollowTriangle.stdRealization, (y : Fin 3 → ℝ) ∈ closedFace s →
        g y = toFlatTorus.symm (hollowTriangleHomeomorph y)) ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) 1 g (closedFace s) ∧
      ∀ y ∈ closedFace s, ∀ L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] TangentSpace (𝓡 1) (g y),
        HasMFDerivWithinAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) g (closedFace s) y L →
        ∀ v : Fin 3 → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  obtain ⟨g, hg, hsm, hinj⟩ := hollowTriangleHomeomorph_c1 hs
  have hcomp : toFlatTorus ∘ (toFlatTorus.symm ∘ g) = g :=
    funext fun w => toFlatTorus.apply_symm_apply (g w)
  refine ⟨toFlatTorus.symm ∘ g, fun y hy => congrArg toFlatTorus.symm (hg y hy),
    toFlatTorus.contMDiffOn_pullback (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ) (by rw [hcomp]; exact hsm),
    fun y hy L hL => ?_⟩
  have hL' := (toFlatTorus.hasMFDerivWithinAt_pullback_iff (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ)).1 hL
  rw [hcomp] at hL'
  exact hinj y hy L hL'

/-- On the circle `ℝ / ℤ` triangulated by the boundary of a triangle, the image of the vector
field with components `y i * (∑ k, y k ^ 2 - y i)` under a derivative of the triangulation within
a closed simplex is `circleProfile` times the unit vector. -/
theorem triangulation_hasMFDerivWithinAt_field {s : Finset (Fin 3)}
    (hs : s ∈ hollowTriangle.faces) {g : (Fin 3 → ℝ) → UnitAddCircle}
    (hg : ∀ y : hollowTriangle.stdRealization, (y : Fin 3 → ℝ) ∈ closedFace s →
      g y = toFlatTorus.symm (hollowTriangleHomeomorph y))
    (y : hollowTriangle.stdRealization) (hy : (y : Fin 3 → ℝ) ∈ closedFace s)
    {L : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (y : Fin 3 → ℝ) →L[ℝ] TangentSpace (𝓡 1) (g y)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 1) g (closedFace s) y L) :
    L (fun i => (y : Fin 3 → ℝ) i * (∑ k, (y : Fin 3 → ℝ) k ^ 2 - (y : Fin 3 → ℝ) i)) =
      circleProfile (hollowTriangleHomeomorph y) •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  have hL' := (toFlatTorus.hasMFDerivWithinAt_pullback_iff (𝓡 1) 𝓘(ℝ, Fin 3 → ℝ)).1 hL
  exact hollowTriangle_hasMFDerivWithinAt_field hs (g := toFlatTorus ∘ g)
    (fun z hz => (congrArg toFlatTorus (hg z hz)).trans (toFlatTorus.apply_symm_apply _)) y hy hL'

/-- The open embedding of the line into the circle `ℝ / ℤ` whose restriction to the open unit
ball is onto the open arc from `1 / 8` to `25 / 24`. -/
noncomputable def ballMap (x : EuclideanSpace ℝ (Fin 1)) : UnitAddCircle :=
  toFlatTorus.symm (circleBallMap x)

/-- The map `ballMap` is an open embedding. -/
theorem isOpenEmbedding_ballMap : IsOpenEmbedding ballMap :=
  toFlatTorus.symm.isOpenEmbedding.comp isOpenEmbedding_circleBallMap

/-- The classes of the numbers from `1 / 6` to `1` lie in the image of the open unit ball. -/
theorem coe_mem_image_ballMap {t : ℝ} (ht : t ∈ Icc (1 / 6 : ℝ) 1) :
    (t : UnitAddCircle) ∈ ballMap '' ball 0 1 := by
  obtain ⟨x, hx, hxt⟩ := image_Icc_subset_image_circleBallMap ⟨t, ht, rfl⟩
  exact ⟨x, hx, congrArg toFlatTorus.symm hxt⟩

/-- Outside the image of the open unit ball the coefficient of the singular field of the
triangulated circle is at least `1 / 200`. -/
theorem le_circleProfile_of_notMem_image_ballMap {x : UnitAddCircle}
    (hx : x ∈ (ballMap '' ball 0 1)ᶜ) : 1 / 200 ≤ circleProfile (toFlatTorus x) := by
  refine le_circleProfile_of_mem_circleGap (compl_image_circleBallMap_subset fun h => hx ?_)
  obtain ⟨z, hz, hzx⟩ := h
  exact ⟨z, hz, (congrArg toFlatTorus.symm hzx).trans (toFlatTorus.symm_apply_apply x)⟩

end UnitAddCircle

namespace SmoothEulerStructure

open UnitAddCircle Manifold.FlatTorus

attribute [local instance] UnitAddCircle.chartedSpace UnitAddCircle.isManifold

/-- The unit vector field of the circle `ℝ / ℤ` in the direction of increasing angles is a
relative vector field. -/
theorem isRelativeVectorField_unitAddCircle :
    IsRelativeVectorField (𝓡 1) (fun _ : UnitAddCircle =>
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) :=
  ⟨toFlatTorus.continuous_tangent_pullback (𝓡 1) (isRelativeVectorField_torusFrame 0).1,
    fun _ => (by simp : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0),
    fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact absurd hx (Set.notMem_empty x)⟩

end SmoothEulerStructure
