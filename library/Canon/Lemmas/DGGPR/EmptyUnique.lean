/-
The decorated surface without points is unique.
-/
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.Bordism.CircleReduction

/-!
# Uniqueness of the empty decorated surface

A decorated surface whose surface has no point has no marked point and the zero Lagrangian
subspace, so it is the empty decorated surface up to the only diffeomorphism between the two
surfaces, which preserves the orientations.

* `DGGPR.DecoratedSurface.marks_eq_empty_of_isEmpty`: it has no marked point.
* `DGGPR.DecoratedSurface.lagrangian_eq_bot_of_isEmpty`: its Lagrangian subspace is zero.
* `DGGPR.DecoratedSurface.ext_of_isEmpty`: two of them on one surface are equal.
* `DGGPR.DecoratedSurface.existsUnique_diffeomorph_empty`: **the empty object is unique**.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB

noncomputable section

universe u

namespace DGGPR.DecoratedSurface

variable {C : Type u} (S : DecoratedSurface C) [IsEmpty S.surface.carrier]

/-- A surface without points carries no marked point. -/
theorem marks_eq_empty_of_isEmpty : S.marks = ∅ :=
  Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.pt

/-- The Lagrangian subspace of a surface without points is zero. -/
theorem lagrangian_eq_bot_of_isEmpty : S.lagrangian = ⊥ := by
  have : Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) 1
  exact Subsingleton.elim _ _

/-- Two decorated surfaces on one surface without points are equal. -/
theorem ext_of_isEmpty (S' : DecoratedSurface C) (h : S.surface = S'.surface) : S = S' := by
  obtain ⟨⟨F, L, hL⟩, P, hP, hP'⟩ := S
  obtain ⟨⟨F', L', hL'⟩, P', hQ, hQ'⟩ := S'
  obtain rfl : F = F' := h
  have : IsEmpty F.carrier := ‹_›
  obtain rfl : P = P' := Set.ext fun p => isEmptyElim p.pt
  have : Subsingleton (singularCohomologyB ℝ F.carrier ℝ 1) :=
    subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ) 1
  obtain rfl : L = L' := Subsingleton.elim _ _
  rfl

/-- **The empty object is unique**: exactly one diffeomorphism leads from a decorated surface
without points to the empty one, it preserves the orientations and carries the Lagrangian
subspace of the one to that of the other. -/
theorem existsUnique_diffeomorph_empty :
    ∃! f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (empty : DecoratedSurface C).surface.carrier,
      S.surface.orientation.Preserves (empty : DecoratedSurface C).surface.orientation f ∧
        (empty : DecoratedSurface C).lagrangian.map
          (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian := by
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x },
    ⟨fun x => isEmptyElim x, ?_⟩, fun g _ => Diffeomorph.ext fun x => isEmptyElim x⟩
  rw [lagrangian_eq_bot_of_isEmpty (S := S), lagrangian_eq_bot_of_isEmpty (S := empty),
    Submodule.map_bot]

end DGGPR.DecoratedSurface

end
