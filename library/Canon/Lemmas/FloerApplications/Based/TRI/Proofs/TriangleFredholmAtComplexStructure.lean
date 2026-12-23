/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The Fredholm index at the complex structure, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

/-- At the complex structure the linearised equations of triangles are Fredholm with the index of
the class. -/
theorem hasTriangleFredholm_and_index_complexStructurePath {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {N : ℕ} {M : MultiDiagram N} (Δ : MultiAnalyticData M)
    {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (T : ℝ) :
    HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) T p ∧
      HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) T p :=
  have h := Δ.isNearlySymmetricPathFor_complexStructurePath
  ⟨Δ.hasTriangleFredholm hij hjl hil h h h hp hp' T,
    Δ.hasTriangleFredholmIndex hij hjl hil h h h hp hp' T⟩

end MultiAnalyticData

end FarFloer.Based

end
