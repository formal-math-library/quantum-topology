/-
Lemmas only: every knot in the three-sphere has a diagram with analytic data.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleKnotExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists

/-!
# Diagrams of knots with analytic data

A knot in the three-sphere has a Heegaard diagram of positive genus with two basepoints and analytic
data.

## Main results

* `FloerAnalysis.Surgery.exists_analyticKnotDiagram`: the diagram of the knot.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

open Metric (sphere)

namespace FloerAnalysis.Surgery

/-- **Diagrams of knots with data.**  A knot in the three-sphere has a doubly pointed diagram of
positive genus with analytic data. -/
theorem exists_analyticKnotDiagram
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (D : HeegaardFloer.AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph
    (Manifold.sphereOrientation 3)
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF, hg⟩ := Diag.exists_heegaardFlow_carriesKnot_genus_pos N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  obtain ⟨g, X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, z, rfl, h, -, hd, hA⟩ :=
    Diag.exists_smoothKnotDiagram_of_carriesKnot (Manifold.sphereOrientation 3) Φ K hF
  obtain ⟨D, hgen, -, -, hK⟩ := h.exists_analyticDiagram
    (Diag.isAdmissibleDiagram_of_isNullHomologous hd
      (Diag.isNullHomologous_of_simplyConnectedSpace K) hA (Or.inl ⟨0, rfl⟩))
  obtain ⟨z', hz'⟩ := hK z K hd
  exact ⟨D, z', hgen ▸ hg, hz'⟩

end FloerAnalysis.Surgery
