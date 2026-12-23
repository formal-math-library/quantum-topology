/-
Bundled integral homology 3-spheres in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.HomologySphere
import Canon.Lemmas.SingularHomology.Basic
import Canon.Manifold3.IntegralHomologySphere

/-!
# Bundled integral homology 3-spheres in the two parts of the library

A bundled oriented manifold that is an integral homology sphere of this library is one of the other.

## Main results

* `Manifold3.isIntegralHomologySphere_iff_other_of_bundled`: the two notions agree for bundled
  manifolds.
* `BordismB.ClosedOrientedManifold.IsIntegralHomologySphere.toOther`: the homology of the
  3-sphere in every degree gives the notion of the other part of the library.
* `Canon.OrientedHomologySphere.ofBundled`: oriented homology spheres of this library as those of
  the other.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- On a closed oriented 3-manifold the two notions of an integral homology sphere agree. -/
theorem isIntegralHomologySphere_iff_other_of_bundled (M : BordismB.ClosedOrientedManifold 3) :
    IsIntegralHomologySphere (𝓡 3) M.carrier ↔ Canon.IsIntegralHomologySphere M.carrier :=
  isIntegralHomologySphere_iff_other M.orientation

end Manifold3

namespace BordismB.ClosedOrientedManifold

/-- A closed oriented 3-manifold with the homology of the 3-sphere in every degree is a homology
sphere of the other part of the library. -/
theorem IsIntegralHomologySphere.toOther {M : ClosedOrientedManifold 3}
    (h : M.IsIntegralHomologySphere) : Canon.IsIntegralHomologySphere M.carrier := by
  have hS : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_zerothHomotopy_equiv_of_singularHomologyZero
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (h 0).some
  have hu := pathConnectedSpace_iff_zerothHomotopy.1
    (inferInstance : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hp : PathConnectedSpace M.carrier :=
    pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩
  have h0 : Subsingleton (AlgebraicTopology.singularHomology ℤ 1
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    _root_.Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  exact (Manifold3.isIntegralHomologySphere_iff_other_of_bundled M).1
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      (h 1).some.toEquiv.subsingleton⟩

end BordismB.ClosedOrientedManifold

namespace Canon.OrientedHomologySphere

/-- An oriented homology sphere of this library, as one of the other. -/
@[reducible]
def ofBundled (M : BordismB.ClosedOrientedManifold 3)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) : OrientedHomologySphere :=
  ⟨M.toOther, h.toOther M.orientation⟩

end Canon.OrientedHomologySphere
