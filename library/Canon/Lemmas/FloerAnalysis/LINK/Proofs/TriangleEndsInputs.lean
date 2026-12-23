/-
The facts about triangles of a quadruple that split the diagonal of a square.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Quadruple
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopDegree
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.Ends

/-!
# The inputs about triangles of a quadruple

The two facts about the triangles of a quadruple that the splitting along a translate takes as
inputs.

## Main definitions

* `FloerAnalysis.Link.IsMaslovRule`: a function changes by `μ - 2 ∑ n_w` along every class.
* `FloerAnalysis.Link.TriangleEndsInputs`: the triangles at a top count into the minus complexes.
* `FloerAnalysis.Link.TriangleFredholmInputs`: the linear theory of triangles.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

/-- Along every class the function changes by the index less twice the sum of the multiplicities
at the basepoints. -/
def IsMaslovRule (D : PointedDiagram) (M : D.Generator → ℤ) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw

/-- For generic paths and families the triangles at a generator of top degree with periodic
classes of all jumps count into the minus complexes, when the pairs they join have Maslov rules:
the facts that make the triangle map a chain map. -/
def TriangleEndsInputs : Prop :=
  ∀ (M : MultiDiagram 4) (θ : M.Generator 1 2), M.IsAdmissible → HS.HasPrescribedJumps M θ →
    MinusMoves.IsTopOfDegree M θ →
    (∃ N, IsMaslovRule (M.pair 0 1 (by decide)) N) →
    (∃ N, IsMaslovRule (M.pair 0 2 (by decide)) N) →
    ∀ Δ : MultiAnalyticData M,
      Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
        MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
          (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) M.w

/-- The linearised equation of a triangle of a quadruple at the complex structure is Fredholm
with the index of the class. -/
def TriangleFredholmInputs : Prop :=
  ∀ [Fact (1 ≤ (3 : ℝ≥0∞))] (N : MultiDiagram 4) (Δ : MultiAnalyticData N) (i j l : Fin 4),
    i ≠ j → j ≠ l → i ≠ l →
      HasTriangleFredholm (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 3 ∧
      HasTriangleFredholmIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 3

end FloerAnalysis.Link

end
