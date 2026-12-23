/-
Thickened surfaces as oriented threefolds.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Euclidean

/-!
# Thickened surfaces

## Main definitions

* `SkeinCount.thickening F`: the threefold `F × ℝ`, for a subset `F` of the plane.
* `SkeinCount.thickeningOrientation F`: its orientation.
-/

open scoped Manifold

noncomputable section

namespace SkeinCount

/-- The **thickened surface** `F × ℝ`, for a subset `F` of the plane: the points of three-space over
the interior of `F`.

See more: standard textbooks
Convention: an open subset of three-space, taken as a threefold; for the annulus it is the open solid torus. -/
def thickening (F : Set ℂ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Homfly.thickening F, isOpen_interior.preimage <| Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1))⟩

/-- The orientation of the thickened surface `F × ℝ` as a part of three-space.

See more: standard textbooks -/
def thickeningOrientation (F : Set ℂ) : Manifold.Orientation (𝓡 3) (thickening F) :=
  (Manifold.Orientation.euclidean 3).restrictOpens (thickening F)

end SkeinCount
