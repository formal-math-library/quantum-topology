/-
The comparisons of numbered diagrams from the linearised triangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SlideQuadrupleModels
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ComparableMoves

/-!
# The comparisons from the linearised triangles

When the linearised equation of a triangle is Fredholm with the index of its class, the models of
short steps and of slides exist.  So the inputs of the invariance of numbered diagrams reduce to
the theorem on triangles, the triangles that count into minus complexes, one model of a stabilisation
in the region of each basepoint, and a condition kept by moves with which squares vanish.

## Main results

* `FloerAnalysis.Link.comparisonInputs_of_fredholm`: the inputs.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsComparable IsGood)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {W : ∀ k : ℕ, LinkPointed k → Prop}

/-- **The inputs of the invariance under moves** from the linearised triangles at the complex
structure. -/
theorem comparisonInputs_of_fredholm (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l →
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
          (complexStructurePath _) 1 p)
    (hends : TriangleEndsInputs)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ u, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ u, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (keep : ∀ (k : ℕ) (comp : Fin k → Fin r) (P Q : LinkPointed k), P.IsComparable comp → W k P →
      P.IsMove Q → Q.D.IsAdmissible → W k Q)
    (keep_dual : ∀ (k : ℕ) (P : LinkPointed k), W k P → W k P.dual)
    (stab : ∀ (k : ℕ) (comp : Fin k → Fin r),
      LinkPointed.HasModelInvariance comp (fun P => P.IsComparable comp ∧ W k P) IsGood)
    (square : ∀ (k : ℕ) (comp : Fin k → Fin r) (P : LinkPointed k), P.IsComparable comp → W k P →
      ∀ (A : AnalyticData P.D) (J : P.Path), IsGood P A J →
        P.differential J ∘ₗ P.differential J = 0) :
    ComparisonInputs r W where
  keep := keep
  keep_dual := keep_dual
  triangles := htri
  bandModels := Isotopy.hasBandModels_of_fredholm hp hp' hfred
  bandComputations D z Q G ρ φ η₀ hρ _ hη₀ hφ hz h :=
    Isotopy.eventually_bandComputations_of_fredholm hp hp' hfred D z Q G ρ φ η₀ hρ hη₀ hφ hz h
  slideModels _ _ _ _ e hz _ _ hw hez hl hu :=
    HS.exists_slideQuadrupleModel hp hp' hfred
      (Isotopy.areEquivalent_of_triangles_and_models htri
        (Isotopy.hasBandModels_of_fredholm hp hp' hfred)) e hz hw hez hl hu
  ends := hends
  stabilisationModels := stab
  square := square

end FloerAnalysis.Link

end
