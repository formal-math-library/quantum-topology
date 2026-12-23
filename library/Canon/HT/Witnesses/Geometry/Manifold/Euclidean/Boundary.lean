import Canon.Geometry.Manifold.Euclidean.Boundary
import Canon.Geometry.Manifold.Euclidean.Boundary.Sanity

open Set
open scoped ContDiff

namespace HT.Witnesses.Geometry.Manifold.Euclidean.Boundary

open CoordinateSpace

/-- The identity parametrization of the whole closed half-plane `H^2 = {x ∈ ℝ^2 | x₁ ≥ 0}`,
defined on `U = ℝ^2 ∩ H^2`, onto `H^2`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21; Cohen,
Bundles, Manifolds, and Homotopy, Definition 3.9; Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-manifold-with-boundary-3. -/
noncomputable def halfPlaneChart : HalfSpaceParametrization (halfSpace 2) 2 :=
  idParam 2 univ isOpen_univ

/-- The closed unit interval `[0, 1] ⊆ ℝ^1`, a `1`-manifold-with-boundary. -/
def unitIntervalOne : Set (Fin 1 → ℝ) := {y | 0 ≤ y 0 ∧ y 0 ≤ 1}

/-- The half-path `t ↦ 1 - t`, `t ∈ [0, 1)`, in `[0, 1] ⊆ ℝ^1`, starting at the boundary point `1`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, p. 291.
Catalogue: ht-def-inward-outward-pointing-vector. -/
noncomputable def intervalHalfPath : HalfPath unitIntervalOne (fun _ => 1) where
  ε := 1
  ε_pos := one_pos
  toFun t := fun _ => 1 - t
  smoothOn _ := (contDiff_const.sub contDiff_id).contDiffOn
  mapsTo t ht := ⟨by simp only; linarith [ht.2], by simp only; linarith [ht.1]⟩
  map_zero := by funext; simp

/-- The velocity of `intervalHalfPath` is `-e₁`, which is nonzero. -/
theorem intervalHalfPath_velocity : intervalHalfPath.velocity = fun _ => -1 := by
  funext a
  show derivWithin (fun t : ℝ => 1 - t) (Ici 0) 0 = -1
  exact ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)

end HT.Witnesses.Geometry.Manifold.Euclidean.Boundary

