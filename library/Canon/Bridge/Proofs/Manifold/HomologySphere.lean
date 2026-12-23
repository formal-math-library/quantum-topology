/-
Integral homology 3-spheres in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold3.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.Casson.Basic

/-!
# Integral homology 3-spheres in the two parts of the library

`Manifold3.IsIntegralHomologySphere` asks for a closed connected 3-manifold with trivial first
singular homology, `Canon.IsIntegralHomologySphere` in addition for topological orientability and
reads the first homology through fundamental groups.  With an orientation they agree.

## Main results

* `Manifold3.isIntegralHomologySphere_iff_other`: the two notions agree on oriented manifolds.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- An oriented homology sphere of this library is one of the other. -/
theorem IsIntegralHomologySphere.toOther (h : IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) : Canon.IsIntegralHomologySphere M := by
  obtain ⟨-, h2, hc, -, hcon, hs⟩ := h
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hp : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  refine ⟨⟨⟨hc, h2, inferInstance, Canon.manifoldInterior_eq_univ_of_chartedSpace⟩, hcon, ?_⟩,
    Canon.forall_subsingleton_abelianized_iff.2 hs⟩
  exact Canon.isOrientableManifold_of_manifoldOrientation o.toOther

omit [IsManifold (𝓡 3) 1 M] in
/-- A homology sphere of the other part of the library, with a smooth atlas, is one of this library. -/
theorem IsIntegralHomologySphere.ofOther (h : Canon.IsIntegralHomologySphere M) :
    IsIntegralHomologySphere (𝓡 3) M := by
  have h2 := h.isClosedManifold.t2Space
  have hc := h.isClosedManifold.compactSpace
  have hcon := h.connectedSpace
  have hp : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  exact ⟨by simp, h2, hc, inferInstance, hcon,
    Canon.forall_subsingleton_abelianized_iff.1 h.subsingleton_firstHomology⟩

/-- On an oriented manifold the two notions of an integral homology sphere agree. -/
theorem isIntegralHomologySphere_iff_other (o : Manifold.Orientation (𝓡 3) M) :
    IsIntegralHomologySphere (𝓡 3) M ↔ Canon.IsIntegralHomologySphere M :=
  ⟨fun h => h.toOther o, IsIntegralHomologySphere.ofOther⟩

end Manifold3

namespace Canon.OrientedHomologySphere

/-- An oriented homology sphere of the other part of the library is a homology sphere of this one. -/
theorem isIntegralHomologySphere_ofOther (M : OrientedHomologySphere) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier :=
  Manifold3.IsIntegralHomologySphere.ofOther M.isIntegralHomologySphere

end Canon.OrientedHomologySphere
