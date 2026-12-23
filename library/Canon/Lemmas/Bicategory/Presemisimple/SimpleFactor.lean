import Canon.CategoryTheory.Linear.Semisimple

/-!
# Morphisms detected on simple objects

In a category whose objects are finite direct sums of simple objects a nonzero morphism is
detected on simple objects, on either side, and a nonzero morphism between simple objects is an
isomorphism.

## Main results

* `CategoryTheory.IsPresemisimple.exists_simple_comp_ne_zero`,
  `CategoryTheory.IsPresemisimple.exists_comp_simple_ne_zero`: detection on simple objects.
* `CategoryTheory.IsPresemisimple.isIso_of_simple`: a nonzero morphism between simple objects.
-/

namespace CategoryTheory

open Limits

universe v u

namespace IsPresemisimple

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsPresemisimple C]

/-- A nonzero morphism has a nonzero composite with some morphism from a simple object. -/
theorem exists_simple_comp_ne_zero {X Y : C} {α : X ⟶ Y} (hα : α ≠ 0) :
    ∃ (S : C) (_ : Simple S) (ι : S ⟶ X), ι ≫ α ≠ 0 := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := isSemisimpleObject X
  by_contra hc
  push Not at hc
  refine hα ?_
  have : e.hom ≫ α = 0 := by
    rw [← Category.id_comp (e.hom ≫ α), ← IsBilimit.total hb, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Category.assoc, ← Category.assoc (b.ι i), hc _ (hS i) (b.ι i ≫ e.hom), comp_zero]
  simpa using congrArg (e.inv ≫ ·) this

/-- A nonzero morphism has a nonzero composite with some morphism to a simple object. -/
theorem exists_comp_simple_ne_zero {X Y : C} {α : X ⟶ Y} (hα : α ≠ 0) :
    ∃ (S : C) (_ : Simple S) (p : Y ⟶ S), α ≫ p ≠ 0 := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := isSemisimpleObject Y
  by_contra hc
  push Not at hc
  refine hα ?_
  have : α ≫ e.inv = 0 := by
    rw [← Category.comp_id (α ≫ e.inv), ← IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← Category.assoc, Category.assoc α, hc _ (hS i) (e.inv ≫ b.π i), zero_comp]
  simpa using congrArg (· ≫ e.hom) this

/-- A nonzero morphism between simple objects is an isomorphism. -/
theorem isIso_of_simple {S T : C} [Simple S] [Simple T] {f : S ⟶ T} (hf : f ≠ 0) : IsIso f := by
  have : Mono f := Preadditive.mono_of_cancel_zero f fun {Z} g hg => by
    by_contra hg0
    obtain ⟨U, hU, ι, hι⟩ := exists_simple_comp_ne_zero hg0
    exact comp_ne_zero hι hf (by rw [Category.assoc, hg, comp_zero])
  exact (Simple.mono_isIso_iff_nonzero f).2 hf

end IsPresemisimple

end CategoryTheory
