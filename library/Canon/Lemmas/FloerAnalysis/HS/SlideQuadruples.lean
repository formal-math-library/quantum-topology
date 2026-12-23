/-
Quadruples for all slides from their models and the theorems on discs and triangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.HS.Reduction
import Canon.Lemmas.FloerAnalysis.TRI.Levels

/-!
# Quadruples of handleslides from their models

Every slide of an upper circle is to have four families on the surface after the slide, isotopic
to the circles before and after it, which make an admissible quadruple with the properties of a
model for all data.  With squares zero and the theorem on triangles this gives all the quadruples
from which invariance under handleslides follows.

## Main results

* `FloerAnalysis.HS.HasQuadrupleModels`: what the models are to give.
* `FloerAnalysis.HS.hasQuadruples_of_models`: the quadruples.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer Set

namespace FloerAnalysis.HS

/-- Every slide of an upper circle has an admissible quadruple of families isotopic to those
before and after it with the properties of a model for all data. -/
def HasQuadrupleModels : Prop :=
  ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
    D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
    e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
    IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
    ∃ (c : Fin 4 → Fin D'.d → Circle → D'.Surface) (hc : ∀ a, Isotopy.IsDiagramFamily D' (c a))
      (hx : ∀ a b, a ≠ b → CurveFamily.Crosses (c a) (c b))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (c i m) ∩ range (c j m') ∩ range (c l m'') = ∅),
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) (c 0) ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) (c 1) ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper (c 2) ∧
      (familiesQuadruple D' c hc hx h3).IsAdmissible ∧
      ∀ Δ : MultiAnalyticData (familiesQuadruple D' c hc hx h3),
        ∃ O θ θ' θ'', QuadrupleModel Δ z' O θ θ' θ''

/-- **The quadruples.**  Models, squares zero and the theorem on triangles give quadruples for
all slides of upper circles. -/
theorem hasQuadruples_of_models
    (hsquare : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (htriangles : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => TriangleFacts M u J K)
    (hmodels : HasQuadrupleModels) : HasQuadruples := by
  intro D D' z z' e hz hD hD' hw hez hl hu
  obtain ⟨c, hc, hx, h3, h₀, h₁, h₂, hadm, hmodel⟩ :=
    hmodels D D' z z' e hz hD hD' hw hez hl hu
  obtain ⟨Δ⟩ := (familiesQuadruple D' c hc hx h3).nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', M⟩ := hmodel Δ
  exact hasSlideQuadruple_of_families e hw hez hl h₀ h₁ h₂ hadm M.vanishes Δ
    (exists_quadrupleFacts M (fun i j h => hsquare _ (hadm.pair h.ne) (Δ.pairData i j h.ne))
      (fun u hu hv => htriangles _ Δ u hadm hu hv)
      fun hv => MultiDiagram.exists_isLevelSystem _ M.notMem hv)

end FloerAnalysis.HS
