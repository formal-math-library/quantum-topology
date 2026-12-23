/-
The empty decorated surface is the unit of disjoint union.
-/
import Canon.Lemmas.DGGPR.EmptyUnique
import Canon.Lemmas.DGGPR.Universal.SurfaceIso

/-!
# The empty decorated surface is the unit

The decorated surfaces without points are the units of disjoint union, and all of them are
isomorphic to the empty decorated surface.

* `DGGPR.DecoratedSurface.tfae_empty`: this theorem.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

universe u

namespace DGGPR.DecoratedSurface

variable {C : Type u}

/-- **The empty decorated surface is the unit of disjoint union**, and the only one whose surface is
empty.  For a decorated surface `E` it is the same that its surface is empty, that `E` is isomorphic
to the empty decorated surface, and that the disjoint unions of `E` with any decorated surface `S`,
on both sides, are isomorphic to `S`.  An isomorphism is a diffeomorphism that preserves the
orientations, the marked points and the Lagrangian subspaces. -/
theorem tfae_empty (E : DecoratedSurface C) :
    List.TFAE [IsEmpty E.surface.carrier, Nonempty (SurfaceIso E DecoratedSurface.empty),
      ∀ S : DecoratedSurface C, Nonempty (SurfaceIso (E.sum S) S) ∧
        Nonempty (SurfaceIso (S.sum E) S)] := by
  tfae_have 1 → 2 := by
    intro h
    obtain ⟨f, ⟨hf, -⟩, -⟩ := E.existsUnique_diffeomorph_empty
    have : Subsingleton
        (singularCohomologyB ℝ (DecoratedSurface.empty (C := C)).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) 1
    exact ⟨⟨f, hf, by simp [marks_eq_empty_of_isEmpty], Subsingleton.elim _ _⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨f⟩ S
    exact ⟨⟨(f.sumCongr (.refl S)).trans (.emptySum S)⟩,
      ⟨((SurfaceIso.refl S).sumCongr f).trans (.sumEmpty S)⟩⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨⟨f⟩, -⟩ := h DecoratedSurface.empty
    exact ⟨fun x => isEmptyElim (f.toDiffeomorph (Sum.inl x))⟩
  tfae_finish

end DGGPR.DecoratedSurface
