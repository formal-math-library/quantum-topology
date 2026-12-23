import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyTriangulation
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.HQFT.StateSum.Marks

/-!
# Ordered triangulations of the spheres

The 2-sphere and, as a bordism between empty surfaces, the 3-sphere have ordered triangulations
by the boundary of a simplex, with the vertices in the order of the simplex.

## Main definitions

* `DefectTQFT.SphereModel.surface`: the ordered triangulation of the 2-sphere.
* `DefectTQFT.SphereModel.bordism`: the ordered triangulation of the 3-sphere.
-/

noncomputable section

namespace DefectTQFT.SphereModel

open scoped Manifold ContDiff
open BordismB CategoryTheory

/-- The triangulation of the sphere by the boundary of a simplex is of class `C¹`. -/
theorem isOfClass_sphereTriangulation (n : ℕ) :
    (Manifold.sphereTriangulation n).IsOfClass (𝓡 n) 1 :=
  ⟨le_rfl, fun _ hs => ⟨Manifold.sphereTriangulationMap n,
    fun y _ => Manifold.sphereTriangulationMap_eq y,
    (Manifold.contMDiffOn_sphereTriangulationMap.of_le (by simp)).mono fun _ hw =>
      Manifold.simplexPoint_ne_zero (Manifold.closedFace_subset_simplexBoundary hs hw),
    fun _ hy _ hL _ hv hsum hLv => Manifold.eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
      (fun w _ => Manifold.sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩⟩

/-- The ordered triangulation of the 2-sphere by the boundary of the tetrahedron. -/
def surface : OrderedTriangulation (BordismB.ClosedOrientedManifold.sphere 2) where
  toTriangulation := Manifold.sphereTriangulation 2
  isOfClass := isOfClass_sphereTriangulation 2
  sign := (Manifold.sphereTriangulationOrientation 2).sign
  isFundamentalCycle := Manifold.isFundamentalCycle_sphereTriangulation 2

/-- The ordered triangulation of the 3-sphere by the boundary of the 4-simplex, as a bordism
between empty surfaces. -/
def bordism : BordismTriangulation (BordismB.sphere 2) (EmptyModel.triangulation _)
    (EmptyModel.triangulation _) where
  toTriangulation := (Manifold.sphereTriangulation 3).mapHomeomorph
    (Manifold.ModelChange.homeomorph (EuclideanHalfSpace.expChart 3) _
      (Manifold.chartAt_mem_source_expChart 3 _))
  isOfClass := (isOfClass_sphereTriangulation 3).map_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
  sign := (Manifold.sphereTriangulationOrientation 3).sign
  isFundamentalCycle := Manifold.isFundamentalCycle_overHalfSpace_sphereTriangulation 3
  inVertex v := v.elim0
  outVertex v := v.elim0
  strictMono_inVertex v := v.elim0
  strictMono_outVertex v := v.elim0
  inVertex_mem _ hs := hs.elim
  outVertex_mem _ hs := hs.elim
  inVertex_apply y := isEmptyElim ((EmptyModel.triangulation
    (BordismB.ClosedOrientedManifold.empty 2)).toTriangulation.toHomeomorph y)
  outVertex_apply y := isEmptyElim ((EmptyModel.triangulation
    (BordismB.ClosedOrientedManifold.empty 2)).toTriangulation.toHomeomorph y)

end DefectTQFT.SphereModel

end
