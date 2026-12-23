/-
An oriented integral homology 3-sphere has the homology of the 3-sphere in every degree.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.TopHomology
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.SecondHomology

/-!
# The homology of an oriented integral homology 3-sphere

Poincaré duality in the shape needed here: for a closed connected oriented 3-manifold with
trivial first homology every two-cycle bounds, the top homology is infinite cyclic and the higher
groups vanish.  So `Manifold3.IsIntegralHomologySphere` gives
`BordismB.ClosedOrientedManifold.IsIntegralHomologySphere`.

## Main results

* `Manifold3.IsIntegralHomologySphere.hasHomologyOfSphere`: the homology in every degree.
* `BordismB.ClosedOrientedManifold.isIntegralHomologySphere_iff_other`: the all-degree notion is
  the notion of the other part of the library.
-/

open scoped Manifold
open AlgebraicTopology Metric

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- A closed connected oriented 3-manifold with trivial first homology has the homology of the
3-sphere in every degree. -/
theorem IsIntegralHomologySphere.hasHomologyOfSphere (h : IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) : HasHomologyOfSphere ℤ 3 M := by
  obtain ⟨hcl, hH⟩ := h.toOther o
  have := hcl.isClosedManifold.t2Space
  have := hcl.isClosedManifold.compactSpace
  have := hcl.connectedSpace
  have hp : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  intro n
  match n with
  | 0 =>
    obtain ⟨e⟩ := nonempty_singularHomology_zero_sphere_linearEquiv
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (show (3 : ℕ) ≠ 0 by norm_num)
    exact ⟨(singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℤ (ULift.{0} ℤ))
      M).trans e.symm⟩
  | 1 =>
    have : Subsingleton (singularHomology ℤ 1 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      subsingleton_singularHomology_sphere one_ne_zero (by norm_num)
    have : Subsingleton (singularHomology ℤ 1 M) := h.2.2.2.2.2
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | 2 =>
    have : Subsingleton (singularHomology ℤ 2 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      subsingleton_singularHomology_sphere two_ne_zero (by norm_num)
    have : Subsingleton (singularHomology ℤ 2 M) := by
      rw [subsingleton_singularHomology_iff_other]
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective (X := M) (n := 1) x
      exact (Canon.cycleClass_eq_zero_iff z).2
        (Canon.exists_boundary_eq_of_oriented o.toOther hH z.2)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | 3 =>
    obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (show (3 : ℕ) ≠ 0 by norm_num)
    obtain ⟨g, hg⟩ := Canon.IsOrientableManifold.exists_isFundamentalClass (m := 2)
      hcl.isOrientable (Set.compl_empty_iff.2 hcl.isClosedManifold.interior_eq_univ)
    have hb := (hg : Canon.IsFundamentalClass 3 M g).bijective
    let q : ℤ ≃ₗ[ℤ] Canon.singularHomology 3 M :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ g)
        (by convert hb using 1; ext k; exact int_smul_eq_zsmul _ k g)
    exact ⟨(otherHomologyEquiv 3 M).trans
      ((q.symm.trans ULift.moduleEquiv.symm).trans e.symm)⟩
  | k + 4 =>
    have : Subsingleton (singularHomology ℤ (k + 4) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      subsingleton_singularHomology_sphere (by omega) (by omega)
    have : Subsingleton (singularHomology ℤ (k + 4) M) := by
      rw [subsingleton_singularHomology_iff_other]
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective (X := M) (n := k + 3) x
      refine (Canon.cycleClass_eq_zero_iff z).2 ((Canon.isTopExact_univ (M := M) three_ne_zero
        (k + 4) z.1 (by omega) ?_ fun h => absurd h (by omega)).exists_eq_boundary)
      rw [Canon.isCycleAway_succ,
        show Canon.singularBoundary M (k + 3) z.1 = 0 from z.2]
      exact zero_mem _
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end Manifold3

namespace BordismB.ClosedOrientedManifold

/-- A homology sphere of the other part of the library has the homology of the 3-sphere in every degree. -/
theorem IsIntegralHomologySphere.ofOther {M : ClosedOrientedManifold 3}
    (h : Canon.IsIntegralHomologySphere M.carrier) : M.IsIntegralHomologySphere :=
  ((Manifold3.isIntegralHomologySphere_iff_other_of_bundled M).2 h).hasHomologyOfSphere
    M.orientation

/-- The all-degree notion of an integral homology sphere is that of the other part of the library. -/
theorem isIntegralHomologySphere_iff_other (M : ClosedOrientedManifold 3) :
    M.IsIntegralHomologySphere ↔ Canon.IsIntegralHomologySphere M.carrier :=
  ⟨IsIntegralHomologySphere.toOther, IsIntegralHomologySphere.ofOther⟩

end BordismB.ClosedOrientedManifold
