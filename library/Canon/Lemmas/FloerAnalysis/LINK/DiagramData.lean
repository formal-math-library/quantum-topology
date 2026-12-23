/-
Data for nearly symmetric structures exist on the surface of every complex Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ComplexDiagram
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists

/-!
# Triples for a diagram in a three-manifold

The circles of a Heegaard diagram with a complex structure on its surface are two transverse
families of smooth circles on a compact Riemann surface, whatever their number.  So there are
marked points meeting every region, an open set whose closure misses both tori and a Kähler form
for which a nearly symmetric structure exists (Ozsváth and Szabó, Definition 3.1).

## Main results

* `FloerAnalysis.Link.exists_triple_of_isComplexHeegaardDiagram`.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S}

/-- **A triple exists** on the surface of a complex Heegaard diagram. -/
theorem exists_triple_of_isComplexHeegaardDiagram
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) :
    ∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + k - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
      Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b)) := by
  have : CompactSpace S :=
    (h.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
      ((h.complexStructure.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr h.complexStructure.range_eq)).symm)).compactSpace
  obtain ⟨ha, hb, hab'⟩ := DiagramClasses.isCurveFamily_and_crosses h hab
  obtain ⟨B, V, η, -, hmeet, hV, hJ⟩ :=
    Diag.exists_analyticData ha hb hab' finite_empty (empty_disjoint _)
  exact ⟨B, V, η, hJ, hmeet, hV⟩

end FloerAnalysis.Link
