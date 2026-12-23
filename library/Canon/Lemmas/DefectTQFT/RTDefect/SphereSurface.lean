/-
The round sphere of one region as a defect surface.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.Bordism.StereographicSphere
import Canon.Lemmas.DefectTQFT.RTDefect.SphereRealisation

/-!
# The round sphere as a defect surface

## Main definitions

* `DefectTQFT.RTDefect.sphereDefectSurface r`: the round sphere in the region `r`.
* `DefectTQFT.RTDefect.turnedSphereSurface r`: the same with three names moved cyclically.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {D : DefectData.{u} 3} (r : D.Label 3)

/-- The round sphere with the tetrahedral triangulation, in the region `r`. -/
def sphereDefectSurface : DefectSurface D where
  toExtendedSurface := BordismB.StereoSphere.extended
  shape := sphereObj r
  triangulation := Manifold.sphereTriangulation 2
  vertex a := 2 * (a : ℕ)
  isRealisation := tetrahedron_triangulates_sphere r 1 (map_one _)

/-- The round sphere in the region `r` with the names of three of its vertices moved cyclically. -/
def turnedSphereSurface : DefectSurface D where
  toExtendedSurface := BordismB.StereoSphere.extended
  shape := sphereObj r
  triangulation := Manifold.sphereTriangulation 2
  vertex a := 2 * (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) a : Fin 4) : ℕ)
  isRealisation := tetrahedron_triangulates_sphere r (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3)
    (by simp [Equiv.Perm.sign_swap (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide)])

end DefectTQFT.RTDefect

end
