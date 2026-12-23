import Canon.ClassicalLanglands.IndScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Projective maps are proper

A closed immersion into a projective space over the target, followed by the projection, is proper.

## Main result

* `AlgebraicGeometry.IsProjectiveOver.isProper`: projective maps are proper.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A projective map is proper. -/
theorem IsProjectiveOver.isProper {k : CommRingCat.{u}} {X Y : Over (Spec k)} {f : X ⟶ Y}
    (hf : IsProjectiveOver f) : IsProper f.left := by
  obtain ⟨n, i, hi, hif⟩ := hf
  have : IsProper (projectiveSpaceToBase n k) := isProper_projectiveSpaceToBase n k
  have : IsProper (pullback.fst Y.hom (projectiveSpaceToBase n k)) :=
    inferInstance
  rw [← hif]
  infer_instance

end AlgebraicGeometry
