/-
The inputs of the invariance under moves from the theorem on triangles.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ComparisonModels
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleInputs

/-!
# The inputs of the moves between comparable diagrams

The linearised equation of a triangle is Fredholm with the index of the class at good paths, so
the invariance under moves between comparable numbered diagrams rests on the theorem on triangles,
one model of a stabilisation and squares zero at good paths.

## Main results

* `FloerAnalysis.Link.comparisonInputs_of_triangles`: the inputs.
-/

open Set HeegaardFloer
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsComparable IsGood)

/-- **The inputs of the invariance under moves of numbered diagrams**, from the theorem on
triangles, the models of stabilisations and squares zero. -/
theorem comparisonInputs_of_triangles {r : ℕ} {W : ∀ k : ℕ, LinkPointed k → Prop}
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ u, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ u, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hkeep : ∀ (k : ℕ) (comp : Fin k → Fin r) (P Q : LinkPointed k), P.IsComparable comp →
      W k P → P.IsMove Q → Q.D.IsAdmissible → W k Q)
    (hdual : ∀ (k : ℕ) (P : LinkPointed k), W k P → W k P.dual)
    (hmodels : ∀ (k : ℕ) (comp : Fin k → Fin r),
      LinkPointed.HasModelInvariance comp (fun P => P.IsComparable comp ∧ W k P) IsGood)
    (hsquare : ∀ (k : ℕ) (comp : Fin k → Fin r) (P : LinkPointed k), P.IsComparable comp →
      W k P → ∀ (A : AnalyticData P.D) (J : P.Path), IsGood P A J →
        P.differential J ∘ₗ P.differential J = 0) :
    ComparisonInputs r W :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  comparisonInputs_of_fredholm (by norm_num) ENNReal.ofNat_ne_top triangleFredholmInputs
    triangleEndsInputs htri hkeep hdual hmodels hsquare

end FloerAnalysis.Link

end
