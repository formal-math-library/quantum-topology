import Canon.Bordism.Higher.StructureGroup.Proofs.AssociatedBundle
import Canon.Bordism.Higher.StructureGroup.Proofs.ClassifyingBase
import Canon.Topology.ClassifyingReduction

/-!
# Every homomorphism to the orthogonal group has a classifying pair

A topological group has a principal bundle over a CW complex with weakly contractible total
space; a continuous homomorphism to `O(n)` turns it into a vector bundle with a map of the total
space to its orthonormal frames.

## Main results

* `CobordismGeneral.StructureGroup.exists_isClassifyingReduction`
-/

open Bundle

namespace CobordismGeneral.StructureGroup

/-- **A continuous homomorphism to the orthogonal group has a classifying pair**: a CW complex
with a vector bundle with inner product and a weakly contractible reduction of its frames. -/
theorem exists_isClassifyingReduction {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ (X P : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace P) (_ : MulAction G P)
      (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
      (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace),
      Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ := by
  obtain ⟨X, P, tX, t2X, cwX, tP, aP, pr, hpr, hne, hP⟩ := exists_classifyingBase G
  obtain ⟨E, e₁, e₂, e₃, e₄, e₅, e₆, φ, hc, hproj, heq⟩ := exists_frameMap hpr χ
  exact ⟨X, P, tX, t2X, cwX, tP, aP, E, e₁, e₂, e₃, e₄, e₅, e₆, pr, φ, hpr, ⟨hne, hP⟩, hc, hproj,
    heq⟩

end CobordismGeneral.StructureGroup
