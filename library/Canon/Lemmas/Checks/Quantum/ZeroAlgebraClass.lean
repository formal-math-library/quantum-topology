/-
Projective unitary representations in the zero algebra.
-/
import Canon.Lemmas.RepresentationTheory.ProjectiveClass

/-!
# The class of unitaries of the zero algebra

Unitaries of a non-zero algebra that multiply up to phases have exactly one class in the second
cohomology.  In the zero algebra the phases are not determined, and every class is one of theirs.

* `Checks.ProjectiveClass.hasProjectiveClass_of_subsingleton`: this fact.
-/

open groupCohomology

namespace Checks.ProjectiveClass

/-- In the zero algebra every family of unitaries has every class. -/
theorem hasProjectiveClass_of_subsingleton {G : Type} [Group G] {R : Type*} [Semiring R]
    [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [Subsingleton R] (u : G → unitary R)
    (κ : H2 (Rep.trivial ℤ G (Additive Circle))) : Representation.HasProjectiveClass u κ := by
  obtain ⟨c, hc⟩ : ∃ c, H2π (Rep.trivial ℤ G (Additive Circle)) c = κ :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance κ
  exact Representation.hasProjectiveClass_iff.2 ⟨c, fun _ _ => Subsingleton.elim _ _, hc⟩

end Checks.ProjectiveClass
