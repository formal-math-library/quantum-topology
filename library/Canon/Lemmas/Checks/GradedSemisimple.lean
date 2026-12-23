import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical

/-!
# Graded vector spaces of an infinite group

For every group `G` the finite-dimensional `G`-graded vector spaces form a semisimple spherical
category.  It is a finite one exactly when `G` is finite.

## Main statements

* `Checks.GradedSemisimple.isSemisimpleSpherical`.
* `Checks.GradedSemisimple.isFiniteSemisimpleSpherical_iff`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat VecG

namespace Checks.GradedSemisimple

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Graded vector spaces form a semisimple spherical category, also for an infinite group. -/
theorem isSemisimpleSpherical : IsSemisimpleSpherical k (VecG k ω) := by
  refine ⟨{ algebraMap_bijective := unit_end, finite_hom := finite_hom }, isNonDegenerate,
    Set.range fun g : G => single k ω g, ?_⟩
  refine isSplittingFamily_single.of_complete ?_ ?_ fun X hX => ?_
  · rintro ⟨_, g, rfl⟩
    exact isSimpleObject_single g
  · rintro ⟨_, g, rfl⟩ ⟨_, h, rfl⟩ ⟨e⟩
    exact Subtype.ext (congrArg (single k ω) (single_iso_iff.1 ⟨e⟩))
  · obtain ⟨g, ⟨e⟩, -⟩ := existsUnique_iso_single hX
    exact ⟨⟨single k ω g, g, rfl⟩, ⟨e⟩⟩

/-- It is a finite semisimple spherical category exactly when the group is finite. -/
theorem isFiniteSemisimpleSpherical_iff : IsFiniteSemisimpleSpherical k (VecG k ω) ↔ Finite G :=
  (and_iff_right (isSemisimpleSpherical k ω)).trans (finite_image_quotient_iff
    isSimpleObject_single (fun _ _ e => single_iso_iff.1 e)
      fun _ hX => (existsUnique_iso_single hX).exists)

end Checks.GradedSemisimple
