/-
Supporting open books of contact structures on closed three-manifolds.
-/
import Canon.Lemmas.ContactOpenBook.Manifold
import Canon.Lemmas.ContactOpenBook.Positivity

/-!
# Existence of supporting open books

The manifold is embedded in a Euclidean space, where sums of peak functions give an adapted
section; its argument is the projection of a supporting open book.

* `ContactOpenBook.exists_supportingOpenBook`: every positive contact form on a closed oriented
  three-manifold that is not empty has a supporting open book.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ContactOpenBook

/-- Every positive contact form on a closed oriented three-manifold that is not empty has a
supporting open book. -/
theorem exists_supportingOpenBook {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α) :
    ∃ B : Manifold3.OpenBook o, Manifold3.IsSupportingOpenBook o α B.binding B.proj := by
  obtain ⟨N, A, hA⟩ := exists_ambient hα
  obtain ⟨S, H, hSH⟩ := A.exists_isAdaptedSection
  exact hA S H hSH

end ContactOpenBook
