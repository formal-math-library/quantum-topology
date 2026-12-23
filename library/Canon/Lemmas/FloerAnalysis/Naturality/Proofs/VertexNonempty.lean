/-
Every based manifold has an admissible diagram with generic analytic data.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.VertexExists

/-!
# Admissible diagrams with generic data exist

## Main results

* `FloerAnalysis.nonempty_floerVertex_of_spinClass`: for every `Spin^c` structure and flavour there
  is an admissible diagram with a generic path.
-/

namespace FloerAnalysis

/-- **Every based manifold has an admissible diagram with a generic path** of almost complex
structures, for each of its `Spin^c` structures and for each flavour. -/
theorem nonempty_floerVertex_of_spinClass (X : BasedThreeManifold) (f : HeegaardFloer.Flavour)
    (s : X.SpinClass) : Nonempty (FloerVertex X f s) :=
  nonempty_floerVertex X f s FloerTheory.GenericPaths.nonempty_genericPaths

end FloerAnalysis
