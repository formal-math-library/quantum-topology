/-
Good pieces of weight zero glue horizontally to weight zero.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Structural
import Canon.Lemmas.BordismPresentation.Signature.Laws.HorizontalGood

/-!
# Horizontal gluings of good pieces of weight zero

Along the side of two representatives good at their sources the weights add, so a horizontal
gluing of two such of weight zero has weight zero.

## Main results

* `BordismPresentation.Signature.isZeroGluing`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

/-- **Good pieces of weight zero glue horizontally to weight zero.** -/
theorem isZeroGluing : IsZeroGluing := by
  intro A B C f f' g g' h h' a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i' hz hx hy hx₀ hy₀ U hU
  have hP := hz.bounding
  have h := isSignature_add_of_isSourceGood_horizontal hx.2 hy.2 hP U hU
    (hx₀ ⟨i ⁻¹' U, U.2.preimage hP.1.1⟩ (hU.preimage hP.1.1))
    (hy₀ ⟨i' ⁻¹' U, U.2.preimage hP.1.2⟩ (hU.preimage hP.1.2))
  rwa [add_zero] at h

end BordismPresentation.Signature
