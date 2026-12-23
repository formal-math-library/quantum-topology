/-
Every disc of a pointed diagram has a chart family.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists

/-!
# Discs have chart families

By the regularity of holomorphic discs every disc between two generators is smooth up to the
boundary with exponential ends, hence a section of a chart family.

## Main results

* `FloerAnalysis.GLUA.hasDiscCharts`.
* `FloerAnalysis.GLUA.exists_joinedChart`: two consecutive discs in joined chart families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

/-- Every holomorphic disc between two generators is a section of some chart family. -/
theorem hasDiscCharts {D : PointedDiagram} (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TR.HasDiscCharts A p := fun J x y u hu => by
  obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays_proved D A J.1 J.2 x y
    (Quot.mk _ ⟨u, hu.1⟩) u ⟨J.2.1, hu.1, rfl, hu.2⟩
  exact exists_sectionChart_diagram A p J x y hu.1 hsm hends

/-- Two consecutive holomorphic discs are sections of two joined chart families, of at most a
quarter of the radius. -/
theorem exists_joinedChart {D : PointedDiagram} (A : AnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J : A.PathsOf} {x y z : D.Generator}
    {u v : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A J x y u) (hv : TR.IsDisc A J y z v) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, GLUB.IsJoinedChart (TR.lowerTorus D) (TR.upperTorus D)
        x.1 y.1 z.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₁ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₂ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨husm, huends⟩ := holomorphicDisk_isSmooth_and_decays_proved D A J.1 J.2 x y
    (Quot.mk _ ⟨u, hu.1⟩) u ⟨J.2.1, hu.1, rfl, hu.2⟩
  obtain ⟨hvsm, hvends⟩ := holomorphicDisk_isSmooth_and_decays_proved D A J.1 J.2 y z
    (Quot.mk _ ⟨v, hv.1⟩) v ⟨J.2.1, hv.1, rfl, hv.2⟩
  exact exists_joinedChart_diagram A p J x y z hu.1 husm huends hv.1 hvsm hvends

end FloerAnalysis.GLUA
