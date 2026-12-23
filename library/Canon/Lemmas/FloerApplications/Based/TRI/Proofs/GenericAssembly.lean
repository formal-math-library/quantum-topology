/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.Assembly
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.GenericPaths
import Canon.Lemmas.FloerApplications.Based.TRI.RegularFamilies
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly

/-!
# Triangles and associativity from regular families, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal TensorProduct

noncomputable section

namespace FarFloer.Based.MultiAnalyticData

open FloerAnalysis

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

/-- A family over the triangle of a triple, for given paths and some corner size, whose triangles
are regular. -/
def IsRegularFamily (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : Fin n → Fin n → D.PathOn) (i j l : Fin n)
    (K : D.FamilyOn) : Prop :=
  HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K ∧
    ∃ T, 1 ≤ T ∧ IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K

end FarFloer.Based.MultiAnalyticData
