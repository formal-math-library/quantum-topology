/-
Two systems of orientations agree over classes with constant domain.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.TorsorAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Diagram

/-!
# The ratio over a class with constant domain

A class from a generator to itself with constant domain has a representative that is the
generator on the whole boundary, so two systems of orientations agree over it.

## Main results

* `FloerAnalysis.Orientation.hasSignRatio_one_of_constant_domain`: constant domains have ratio one.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hg : 0 < D.genus)
include hg

/-- **Constant domains have ratio one.** -/
theorem hasSignRatio_one_of_constant_domain
    (or or₂ : D.Orientations) {x : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
    (f : D.Surface → ℤ) (c : ℤ) (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hc : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = c) :
    HasSignRatio or or₂ φ 1 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have : Nonempty D.Surface := ⟨D.basepoint⟩
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, hv, huv, hbd⟩ := DomainDetermines.exists_homotopicWith_boundary_const ha hb hab hu
    (n := c) fun w hwa hwb => by
      have h := hasWindingAt_of_isDomain hu hf (w := w) hwa hwb
      rwa [hc w (by
        simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
        exact ⟨hwa, hwb⟩)] at h
  rw [show (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) x) = Quot.mk _ ⟨v, hv⟩ from Quot.sound huv]
  exact hasSignRatio_one_of_analyticDiagram D hg or or₂ ⟨v, hv, rfl, hbd⟩

end FloerAnalysis.Orientation

end
