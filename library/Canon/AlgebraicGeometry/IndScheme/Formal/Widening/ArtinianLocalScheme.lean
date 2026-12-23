import Canon.AlgebraicGeometry.IndScheme.Formal
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ArtinianLocalSchemeWidening

open CategoryTheory Opposite AlgebraicGeometry

/-- The instance: `Spec ℂ` is an object of `Art` over `ℝ` (`ℂ` is a field, so local, and finite over
`ℝ`).
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-category-art-artinian-local-c-schemes. -/
theorem exists_artinianLocalScheme_real_complex :
    ∃ S : ArtinianLocalScheme ℝ, S.obj = op (CommAlgCat.of ℝ ℂ) :=
  ⟨⟨op (CommAlgCat.of ℝ ℂ), inferInstanceAs (IsLocalRing ℂ),
    inferInstanceAs (Module.Finite ℝ ℂ)⟩, rfl⟩

/-- The source's assumption fails of the instance: the base field `ℝ` is not algebraically
closed (the source's `ℂ` is), since `-1` is not a square in `ℝ`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-category-art-artinian-local-c-schemes. -/
theorem not_isAlgClosed_real : ¬ IsAlgClosed ℝ := by
  intro h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℝ)
  nlinarith [mul_self_nonneg x]

/-- `ℝ → ℂ` is not onto. Read: the residue field of the object `Spec ℂ` (a field, its own residue
field) is strictly larger
than the base `ℝ`: `ℝ → ℂ` is not onto, so the object is not in Schlessinger's `Art_ℝ`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-category-art-artinian-local-c-schemes. -/
theorem not_surjective_algebraMap_real_complex :
    ¬ Function.Surjective (algebraMap ℝ ℂ) := by
  intro h
  obtain ⟨r, hr⟩ := h Complex.I
  have him := congrArg Complex.im hr
  simp at him

/-- Contrast: over the source's base `ℂ` the field is algebraically closed
and `algebraMap ℂ ℂ` is onto. The statement does not mention `ArtinianLocalScheme`.
See more: Simpson, Moduli of representations of the fundamental group II, §10, p. 64, prose.
Catalogue: rt-def-category-art-artinian-local-c-schemes. -/
theorem isAlgClosed_complex_and_surjective :
    IsAlgClosed ℂ ∧ Function.Surjective (algebraMap ℂ ℂ) :=
  ⟨Complex.isAlgClosed, fun z => ⟨z, rfl⟩⟩

end ArtinianLocalSchemeWidening
