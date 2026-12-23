/-
A Y₁-surgery on the 3-sphere giving an integral homology sphere which is not simply connected.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.Clasper.TwistedYGroup
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold3.SurgeryLinkHomologySphere

/-!
# A homology sphere `Y₁`-equivalent but not diffeomorphic to the 3-sphere

Surgery on the Y-clasper `Clasper.twistedY` of the 3-sphere gives a closed oriented 3-manifold
with the integral homology of the sphere and a fundamental group that maps onto the icosahedral
group.  So `Y₁`-equivalence of homology spheres is strictly coarser than diffeomorphism.

## Main results

* `Clasper.exists_isYSurgery_one_unitSphere_not_simplyConnectedSpace`.
* `Clasper.not_diffeomorphic_of_not_simplyConnectedSpace`.
-/

open scoped Manifold ContDiff
open Metric

namespace Clasper

/-- **A `Y₁`-surgery on the 3-sphere which does not give the sphere back.**  Some result of
surgery on a connected allowable graph clasper with one node in the 3-sphere is an integral
homology sphere that is not simply connected. -/
theorem exists_isYSurgery_one_unitSphere_not_simplyConnectedSpace :
    ∃ P : BordismB.ClosedOrientedManifold 3,
      AlgebraicTopology.HasHomologyOfSphere ℤ 3 P.carrier ∧
        ¬ SimplyConnectedSpace P.carrier ∧
          IsYSurgery 1
            ({ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
               orientation := Manifold.sphereOrientation 3 } :
              BordismB.ClosedOrientedManifold 3) P := by
  obtain ⟨N, c, e, L, T, hT, hs, hr⟩ := exists_isSurgeryResult_twistedY
  have hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier :=
    (hr.isIntegralHomologySphere_iff isConnected_twistedY_carrier isAllowable_twistedY).1
      HomologySphere.isIntegralHomologySphere_unitSphere
  exact ⟨N, hs.hasHomologyOfSphere_of_isIntegralHomologySphere (e.symm (0, true)) hN,
    not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY isDiscCompression_discCompress
      hT hs,
    twistedY, isConnected_twistedY_carrier, isAllowable_twistedY, twistedY_numNodes, hr⟩

/-- A closed oriented 3-manifold that is not simply connected is not diffeomorphic to the
3-sphere. -/
theorem not_diffeomorphic_of_not_simplyConnectedSpace {P : BordismB.ClosedOrientedManifold 3}
    (h : ¬ SimplyConnectedSpace P.carrier) :
    ¬ P.orientation.Diffeomorphic (Manifold.sphereOrientation 3) := by
  rintro ⟨f, -⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact h f.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

end Clasper
