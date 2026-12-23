/-
Tests for the inclusion of open surfaces in open–closed surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Invariants
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Morphisms
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Morphisms
import Canon.FurtherNotions.OpenClosedModuli.OpenInclusion

/-!
# Tests for the inclusion of open surfaces in open–closed surfaces

* The inclusion keeps families of surfaces and their sections, and identifies the union of two
  images with the image of the union by the identity.
* It is bijective on morphisms, and its image consists of the objects without circles.
* Every object is the union of circles and an object without circles.
* Unions of circles are circles, and permutations of circles are different automorphisms.
-/

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenInclusionSanity

universe u

open CategoryTheory ChainFactorization OpenClosedChains _root_.StatementNotions.OpenModuli
open DGSymmetricMonoidalCategory (tensorObj)

variable {L K : Type u} [Field K] [CharZero K] {d e : ℤ} {n : ℕ}

section Inclusion

variable {X Y : ModuliChains K d L}

/-- A family of open surfaces remains the same. -/
theorem openInclusion_map_surface
    (x : TwistedSimplex (StatementNotions.OpenModuli.det K d X.boundary Y.boundary) n e) :
    (openInclusion K d L).map (ModuliChains.surface x) =
      surface (X := ⟨X.boundary.1⟩) (Y := ⟨Y.boundary.1⟩) x := rfl

/-- The inclusion is fully faithful. -/
theorem bijective_openInclusion_map :
    Function.Bijective ((openInclusion K d L).map : (X ⟶ Y) → _) :=
  Function.bijective_id

/-- The union of two images is the image of the union. -/
theorem openInclusion_μ : (openInclusion K d L).μ X Y =
    𝟙 (tensorObj (R := K) ((openInclusion K d L).obj X) ((openInclusion K d L).obj Y)) := rfl

end Inclusion

/-- The objects in the image are those without circles. -/
theorem exists_openInclusion_obj_eq_iff {X : OpenClosedChains K d L} :
    (∃ Y, (openInclusion K d L).obj Y = X) ↔ X.boundary.numClosed = 0 :=
  ⟨fun ⟨Y, h⟩ => h ▸ Y.boundary.2, fun h => ⟨⟨⟨X.boundary, h⟩⟩, rfl⟩⟩

section Circles

variable {C C' : ℕ}

omit [Field K] [CharZero K] in
/-- The object with `C` circles is the only one with `C` circles and no intervals. -/
theorem eq_closedCircles_iff {X : OpenClosedChains K d L} :
    X = closedCircles K d L C ↔ X.boundary.numClosed = C ∧ X.boundary.numOpen = 0 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨⟨C', O, s, t⟩⟩ := X
  obtain rfl : C' = C := h
  obtain rfl : O = 0 := h'
  rw [Subsingleton.elim s Fin.elim0, Subsingleton.elim t Fin.elim0]
  rfl

/-- Circles are not in the image of the inclusion. -/
theorem openInclusion_obj_ne_closedCircles (hC : C ≠ 0) (X : ModuliChains K d L) :
    (openInclusion K d L).obj X ≠ closedCircles K d L C := fun h =>
  hC (exists_openInclusion_obj_eq_iff.1 ⟨X, h⟩)

/-- Unions of circles. -/
theorem tensorObj_closedCircles :
    tensorObj (R := K) (closedCircles K d L C) (closedCircles K d L C') =
      closedCircles K d L (C + C') :=
  eq_closedCircles_iff.2 ⟨rfl, rfl⟩

/-- The object `(C, O, s, t)` is the union of `C` circles and an object without circles. -/
theorem exists_tensorObj_closedCircles_eq (X : OpenClosedChains K d L) :
    ∃ Y, tensorObj (R := K) (closedCircles K d L X.boundary.numClosed)
      ((openInclusion K d L).obj Y) = X := by
  obtain ⟨⟨C, O, s, t⟩⟩ := X
  exact ⟨⟨⟨⟨0, O, s, t⟩, rfl⟩⟩, congrArg OpenClosedChains.mk (OpenClosed.boundary_eq
    ⟨.refl _, finCongr (Nat.zero_add O), fun o => (congrFun (Fin.elim0_append s) o).symm,
      fun o => (congrFun (Fin.elim0_append t) o).symm⟩ (fun _ => rfl) fun _ => rfl)⟩

/-- Permutations of circles are different automorphisms, which compose as in the symmetric
group. -/
theorem exists_injective_permutation :
    ∃ f : Equiv.Perm (Fin C) → (closedCircles K d L C ⟶ closedCircles K d L C),
      Function.Injective f ∧ f 1 = 𝟙 _ ∧ ∀ σ τ, f (σ * τ) = f τ ≫ f σ := by
  let e (σ : Equiv.Perm (Fin C)) : BoundaryIso (closedCircles K d L C).boundary
      (closedCircles K d L C).boundary := ⟨σ, .refl _, finZeroElim, finZeroElim⟩
  refine ⟨fun σ => thin K d (e σ), fun σ τ h => ?_, rfl, fun σ τ => ?_⟩
  · exact congrArg BoundaryIso.closed (thin_injective h)
  · exact (thin_comp_thin (e τ) (e σ)).symm

end Circles

end FurtherNotions.OpenClosedModuli.OpenInclusionSanity

end
