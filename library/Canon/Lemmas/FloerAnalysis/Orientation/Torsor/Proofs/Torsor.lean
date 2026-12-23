/-
The torsor of equivalence classes of systems of orientations of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.ConstantDomain
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.EquivalentHomology
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.JoinedOfClass

/-!
# The torsor of a diagram

For a diagram of positive genus equivalence classes of systems of orientations on the generators
of one class form a torsor over `Hom(H¹(Y; ℤ), ℤ/2)` by their differences, and equivalent systems
give isomorphic homology: Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, §3.6.

## Main results

* `FloerAnalysis.Orientation.orientationTorsor`: the torsor.
* `FloerAnalysis.Orientation.nonempty_integralHomology_equiv`: equivalent systems.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerAnalysis.Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hg : 0 < D.genus)
  {s : Manifold.VectorFieldClass (𝓡 3) M}
include hg

/-- **The torsor** of systems of orientations on the generators of one class. -/
theorem orientationTorsor (hs : (D.spinGenerators s : Set D.Generator).Nonempty) :
    (∀ or or₂ : D.Orientations, ∃! δ : C(M, Circle) →* ℤˣ,
      AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
    (∀ (or : D.Orientations) (δ : C(M, Circle) →* ℤˣ), ∃ or₂ : D.Orientations,
      AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
    ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) ↔
      AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) 1 :=
  ⟨existsUnique_hasOrientationDifference D (fun _ _ φ => exists_framed_operator D hg φ)
      (fun or or₂ _ _ φ => exists_hasSignRatio_of_analyticDiagram D hg or or₂ φ)
      (fun or or₂ _ _ _ _ _ _ _ h h' =>
        hasSignRatio_juxtapose_of_analyticDiagram D hg or or₂ h h')
      (fun or or₂ _ φ f c hf hc =>
        hasSignRatio_one_of_constant_domain D hg or or₂ φ f c hf hc) hs
      fun _ hx _ hy => SpinClass.joined_of_mem_spinGenerators D hx hy,
    fun or δ => exists_hasOrientationDifference D or _ δ,
    fun or or₂ => areEquivalent_iff_hasOrientationDifference_one D or or₂ _⟩

/-- **Equivalent systems give isomorphic homology** at every path. -/
theorem nonempty_integralHomology_equiv {or or₂ : D.Orientations}
    (h : D.AreEquivalent or or₂ (D.spinGenerators s)) (J : D.StructurePath) (f : Flavour) :
    Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
      D.integralHomology or₂ J f (D.spinGenerators s)) :=
  nonempty_integralHomology_equiv_of_areEquivalent D
    (fun _ _ φ => exists_framed_operator D hg φ)
    (fun or or₂ _ _ φ => exists_hasSignRatio_of_analyticDiagram D hg or or₂ φ)
    (fun or or₂ _ _ _ _ _ _ _ h h' => hasSignRatio_juxtapose_of_analyticDiagram D hg or or₂ h h')
    (fun or or₂ _ φ f c hf hc => hasSignRatio_one_of_constant_domain D hg or or₂ φ f c hf hc)
    (fun _ hx _ hy => SpinClass.joined_of_mem_spinGenerators D hx hy) h J f

end FloerAnalysis.Orientation

end
