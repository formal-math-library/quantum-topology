import Canon.Export.Skein.TorusDiffeomorph.Statements
import Canon.Bridge.Proofs.Export.Skein.TorusModel

/-!
# Closed surfaces of genus one: proof

A closed oriented surface of genus one is homeomorphic to a subspace of space, so Hausdorff; the
bridge to the model of genus one applies.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- A closed connected oriented smooth surface of genus one is, preserving orientations, the
standard torus.

Route: the surface is Hausdorff, being homeomorphic to a subspace of space; it is diffeomorphic
to a model surface of genus one (`Surface.ClosedOriented.exists_model_other`), which the
classification carried out in the older part of the library (`Canon.QuantumRep.exists_diffeomorph_torus`)
sends onto the torus; exchanging the circle factors corrects the orientation if needed. -/
theorem exists_diffeomorph_torus_of_genusOne_proved {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : Surface.ClosedOriented S 1) :
    ∃ f : S ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      Sg.orientation.Preserves Surface.torusOrientation f := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := Sg.isOfType
  have : T2Space S := e.symm.t2Space
  exact exists_diffeomorph_torusOrientation Sg

end Export
