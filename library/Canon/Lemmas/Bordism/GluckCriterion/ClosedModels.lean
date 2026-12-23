/-
The complex projective plane and the product of two 2-spheres as closed bordisms.
-/
import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.GluckCriterion.PlaneModel
import Canon.Lemmas.Manifold.EuclideanModel

/-!
# Closed models of the two summands

Both summands of the stabilisations are charted over the half space, so that they are closed
bordisms of dimension four with a diffeomorphism to the standard manifold.

## Main results

* `BordismB.isProjectivePlaneSum_of_isInteriorSum`: the model of the plane is a summand.
* `BordismB.exists_sphereProductModel`: a closed bordism diffeomorphic to `S² × S²`.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The plane with either orientation may be summed: its model is such a summand. -/
theorem isProjectivePlaneSum_of_isInteriorSum {A B : ClosedOrientedManifold 3}
    {o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane} {W W' : BordismB A B}
    (h : IsInteriorSum (projectivePlaneModel o) W W') : IsProjectivePlaneSum o W W' :=
  ⟨_, _, preserves_projectivePlaneModelDiffeo o, h⟩

/-- There is a closed bordism diffeomorphic to `S² × S²` preserving orientation. -/
theorem exists_sphereProductModel :
    ∃ (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
      (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      S.orientation.Preserves
        ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ := by
  obtain ⟨M, iT, iC, iM, ⟨e⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace
    ((𝓡 2).prod (𝓡 2)) (n := 4) (by simp) ∞
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have : T2Space M := e.toHomeomorph.t2Space
  have : CompactSpace M := e.toHomeomorph.compactSpace
  let o : Manifold.Orientation (𝓡 4) M :=
    ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)).comap e.symm
      (e.symm.contMDiff.of_le (by simp)) fun x => (e.symm.isLocalDiffeomorph x).bijective_mfderiv
        (by simp)
  have hd : (Manifold.OverHalfSpace.orientation 4 o).Preserves o
      (Manifold.OverHalfSpace.diffeomorph 4 M ∞).symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ o
  have : IsManifold (𝓡∂ (3 + 1)) ∞ (Manifold.OverHalfSpace 4 M) :=
    Manifold.OverHalfSpace.instIsManifold 4 M
  have : BoundarylessManifold (𝓡∂ (3 + 1)) (Manifold.OverHalfSpace 4 M) :=
    Manifold.OverHalfSpace.instBoundarylessManifold 4 M
  have hc : (Manifold.OverHalfSpace.orientation 4 o).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2))
      ((Manifold.OverHalfSpace.diffeomorph 4 M ∞).symm.trans e.symm) := fun x =>
    Manifold.Orientation.PreservesAt.comp (o' := o) (g := e.symm)
      (Manifold.Orientation.preserves_comap _ _ _ _ _) (hd x)
      (e.symm.contMDiff.mdifferentiableAt (by simp))
      ((Manifold.OverHalfSpace.diffeomorph 4 M ∞).symm.contMDiff.mdifferentiableAt (by simp))
  exact ⟨ofClosed (m := 3) (Manifold.OverHalfSpace 4 M) (Manifold.OverHalfSpace.orientation 4 o),
    (Manifold.OverHalfSpace.diffeomorph 4 M ∞).symm.trans e.symm, hc⟩

end BordismB
