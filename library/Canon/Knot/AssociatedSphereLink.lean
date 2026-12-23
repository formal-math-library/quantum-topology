/-
The link of the 3-sphere associated to a link of Euclidean 3-space.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.AssociatedSphere

/-!
# The link of the 3-sphere associated to a link of `ℝ³`

The 3-sphere is the unit sphere of `ℝ⁴`, and `ℝ³` is identified with the complement of the pole
`(0, 0, 0, 1)` by the inverse stereographic projection `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`.  A link
of `ℝ³` becomes a link of the 3-sphere: each component is carried over by this map, with its
label and its orientation.

## Main definitions

* `Knot.Link.associatedSphereLink`: the link of the 3-sphere associated to a link of `ℝ³`.

## Implementation notes

The definition takes, by `Classical.choose`, the link of the 3-sphere whose components are at
the points `(2x, ‖x‖² - 1) / (‖x‖² + 1)`; there is one (`Knot.Link.exists_sphere_apply_eq`) and
only one (`Knot.Link.eq_of_coe_apply_eq`).  It is the link `Knot.Link.toSphere`, which is built
from the map `Knot.stereoInv`; the tests prove that the two agree.
-/

open scoped Manifold

open Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- The link of the 3-sphere associated to a link `L` of `ℝ³`, the 3-sphere being the unit sphere
of `ℝ⁴` and `ℝ³` the complement of the pole `(0, 0, 0, 1)` through the inverse stereographic
projection `σ(x) = (2x, ‖x‖² - 1) / (‖x‖² + 1)`: the link with the same number of components whose
`i`-th component is the image under `σ` of the `i`-th component of `L`, with the same
parametrization, hence with the orientation carried over by `σ`.  There is such a link
(`Knot.Link.exists_sphere_apply_eq`), and only one (`Knot.Link.eq_of_coe_apply_eq`).

See more: standard textbooks
Convention: a link with `n` components is a `Knot.Link`, a family of `n` parametrized circles, and the associated link is the family of their images under `σ`, with the same labels and parameters; its image is `σ(L)`, and its complement in the 3-sphere is the complement of `σ(L)`. -/
noncomputable def associatedSphereLink (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  Classical.choose
    (p := fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n =>
      ∀ (i : Fin n) (t : ℝ), (K i t : EuclideanSpace ℝ (Fin 4)) =
        (‖L i t‖ ^ 2 + 1)⁻¹ • !₂[2 * L i t 0, 2 * L i t 1, 2 * L i t 2, ‖L i t‖ ^ 2 - 1])
    L.exists_sphere_apply_eq

end Link

end Knot
