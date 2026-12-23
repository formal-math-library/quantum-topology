/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.NICE.CellsNiceDomain
import Canon.Lemmas.FloerApplications.Based.NICE.Proofs.ModelRegular
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit

/-!
# ModelOrbit on based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit`
that concern the diagram, for a `FarFloer.Based.BasedDiagram`, whose circles need not be
`genus + k - 1` in number.
-/

noncomputable section

open Set Metric HeegaardFloer SymmetricProductSpace
open HeegaardFloer.ModelDisk
open scoped Manifold ContDiff ENNReal

namespace FarFloer.Based.NICE

open FloerAnalysis FloerAnalysis.NICE

variable {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **One regular orbit for each polygon.** -/
theorem ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p) {x y : D.Generator} {f : D.Surface → ℤ}
    (h : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) :
    (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 ∧
    ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ,
        TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
  have hc := isClosed_circles (Based.Cells.cellPair D)
  have hd := pairwise_disjoint_circles (Based.Cells.cellPair D)
  have hdense := (Based.Cells.cellPair D).dense_off
  set J₀ : A.PathsOf := ⟨_, A.isPath_complexStructurePath⟩
  rcases h with h | h
  · obtain ⟨M, h₁, h₀⟩ := (Based.Cells.cellPair D).exists_bigonModel_of_isEmptyPolygon h x.2 y.2
    obtain ⟨u, hW, hu, -, hone, g, hg, hpts⟩ := exists_singleton_bigon M (hc false) (hc true)
      (hd false) (hd true) hdense h₁ h₀
    obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays D A J₀.1 J₀.2 x y
      (Quot.mk _ ⟨u, hW⟩) u ⟨J₀.2.1, hW, rfl, hu⟩
    obtain ⟨W, hvar⟩ := exists_isVariationFamily_bigon D.isCurveFamily_lower
      D.isCurveFamily_upper M hg hpts hsm hends
    exact ncard_eq_one_and_isRegularDisc A hp hp' hindex hone hvar
  · obtain ⟨M, h₁, h₀⟩ := (Based.Cells.cellPair D).exists_squareModel_of_isEmptyPolygon h x.2 y.2
    obtain ⟨u, hW, hu, -, hone, s, q, hsq, hpts⟩ := exists_singleton_square M (hc false) (hc true)
      (hd false) (hd true) hdense h₁ h₀
    obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays D A J₀.1 J₀.2 x y
      (Quot.mk _ ⟨u, hW⟩) u ⟨J₀.2.1, hW, rfl, hu⟩
    obtain ⟨W, hvar⟩ := exists_isVariationFamily_square D.isCurveFamily_lower
      D.isCurveFamily_upper M hsq hpts hsm hends
    exact ncard_eq_one_and_isRegularDisc A hp hp' hindex hone hvar

end FarFloer.Based.NICE

