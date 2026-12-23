/-
The regular tetrahedron inscribed in the unit sphere of Euclidean 3-space and its pairs of opposite
edges.
-/
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs

/-!
# The tetrahedron and its pairs of opposite edges

The picture of an unoriented skein triple is drawn in the closed unit ball of `ℝ³`, with
coordinates `(x, y, z)`, around a regular tetrahedron inscribed in the unit sphere.

## Main definitions

* `Knot.tetraVertex`: the four vertices `(1, 1, 1)/√3`, `(1, -1, -1)/√3`, `(-1, 1, -1)/√3`,
  `(-1, -1, 1)/√3` of the tetrahedron.
* `Knot.thirdTurn`: the third of a turn `(x, y, z) ↦ (y, z, x)` about the vertex `(1, 1, 1)/√3`,
  clockwise for an eye that looks at this vertex from outside the ball.
* `Knot.tetraEdgePair`: the two opposite edges from the vertex `0` to the vertex `1` and from the
  vertex `2` to the vertex `3`.
* `Knot.IsBallIsotopic S T`: the set `T` is the image of `S` under a homeomorphism of `ℝ³` that
  fixes every point outside the open unit ball.
-/

noncomputable section

namespace Knot

/-- The four vertices `(1, 1, 1)/√3`, `(1, -1, -1)/√3`, `(-1, 1, -1)/√3`, `(-1, -1, 1)/√3` of a
regular tetrahedron inscribed in the unit sphere of `ℝ³`. -/
def tetraVertex (k : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  (√3)⁻¹ • ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]] k

/-- The third of a turn of `ℝ³` about the axis through the origin and the vertex `(1, 1, 1)/√3`
of the tetrahedron: the linear isometry `(x, y, z) ↦ (y, z, x)`.  It takes the first basis vector
to the third, the third to the second and the second to the first, so it is the right-handed
turn for the axis pointing from that vertex to the origin: an eye outside the ball that looks
at the vertex sees the ball turn clockwise. -/
def thirdTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p 1, p 2, p 0]
  invFun p := !₂[p 2, p 0, p 1]
  map_add' p q := by
    ext k
    fin_cases k <;> simp
  map_smul' c p := by
    ext k
    fin_cases k <;> simp
  left_inv p := by
    ext k
    fin_cases k <;> simp
  right_inv p := by
    ext k
    fin_cases k <;> simp
  norm_map' p := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    congr 1
    simp
    ring

/-- Two opposite edges of the tetrahedron, as a subset of `ℝ³`: the straight segment from the
vertex `0` to the vertex `1` together with the straight segment from the vertex `2` to the
vertex `3`. -/
def tetraEdgePair : Set (EuclideanSpace ℝ (Fin 3)) :=
  segment ℝ (tetraVertex 0) (tetraVertex 1) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3)

/-- The set `T` of `ℝ³` is isotopic to the set `S` inside the unit ball, with the boundary
sphere fixed: `T` is the image of `S` under a homeomorphism of `ℝ³` that fixes every point of
norm at least `1`.  Such a homeomorphism maps the closed unit ball onto itself and is the
identity on the unit sphere. -/
def IsBallIsotopic (S T : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
    (∀ p, 1 ≤ ‖p‖ → h p = p) ∧ h '' S = T

end Knot
