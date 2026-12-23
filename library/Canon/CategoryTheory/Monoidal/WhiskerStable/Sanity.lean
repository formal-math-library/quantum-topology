/-
Tests for relations stable under whiskering.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.FreeCategory.Sanity
import Canon.CategoryTheory.Monoidal.WhiskerStable
import Canon.Lemmas.CategoryTheory.Monoidal.WhiskerCongruence
import Canon.Lemmas.CategoryTheory.Monoidal.WhiskerExamples
import Mathlib.Logic.Basic

/-!
# Tests for relations stable under whiskering

The closure contains the relation and its whiskerings, is the least stable relation doing so, and
relates nothing when the relation relates nothing.  Having equal images under a monoidal functor is
stable; among words in two letters stability on either side alone is not enough.  The quotient by
the closure is that by the monoidal congruence generated; the closure of the relations `(f)` and
`(n)` relates their whiskerings in the free category on a BP Hopf algebra but keeps the ribbon
morphism apart from the identity.
-/

namespace CategoryTheory.QuotientMonoidalTests

universe v u

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (r : HomRel C)

/-- The closure contains the relation and its whiskerings on both sides. -/
theorem whiskerClosure_contains {X Y : C} {f g : X ⟶ Y} (h : r f g) (Z W : C) :
    HomRel.WhiskerClosure r f g ∧ HomRel.WhiskerClosure r (Z ◁ f) (Z ◁ g) ∧
      HomRel.WhiskerClosure r (f ▷ W) (g ▷ W) ∧
        HomRel.WhiskerClosure r ((Z ◁ f) ▷ W) ((Z ◁ g) ▷ W) :=
  ⟨.of h, .whiskerLeft Z (.of h), .whiskerRight W (.of h), .whiskerRight W (.whiskerLeft Z (.of h))⟩

/-- The closure is contained in every relation that contains the given one and is stable under
whiskering. -/
theorem whiskerClosure_le {s : HomRel C} [HomRel.IsStableUnderWhisker s]
    (hs : ∀ {X Y : C} {f g : X ⟶ Y}, r f g → s f g) {X Y : C} {f g : X ⟶ Y}
    (h : HomRel.WhiskerClosure r f g) : s f g := by
  induction h with
  | of h => exact hs h
  | whiskerLeft Z _ ih => exact HomRel.IsStableUnderWhisker.whiskerLeft Z ih
  | whiskerRight Z _ ih => exact HomRel.IsStableUnderWhisker.whiskerRight Z ih

/-- The closure of the empty relation is empty. -/
theorem whiskerClosure_empty {X Y : C} (f g : X ⟶ Y) :
    ¬ HomRel.WhiskerClosure (fun _ _ _ _ => False) f g := by
  intro h
  induction h with
  | of h => exact h
  | whiskerLeft Z _ ih => exact ih
  | whiskerRight Z _ ih => exact ih

/-- Equality is stable under whiskering. -/
theorem eq_isStableUnderWhisker :
    HomRel.IsStableUnderWhisker (C := C) (fun _ _ f g => f = g) where
  whiskerLeft Z _ _ _ _ h := congrArg (Z ◁ ·) h
  whiskerRight Z h := congrArg (· ▷ Z) h

/-- The kernel of a monoidal functor is stable. -/
theorem kernel_isStableUnderWhisker {D : Type*} [Category D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] : HomRel.IsStableUnderWhisker (C := C) fun _ _ f g => F.map f = F.map g :=
  HomRel.isStableUnderWhisker_of_functor F

/-- A last letter is kept by whiskering on the left, but a relation by it is not stable. -/
theorem left_not_enough :
    ∃ r : HomRel (Discrete (FreeMonoid Bool)),
      (∀ (Z : Discrete (FreeMonoid Bool)) {X Y : Discrete (FreeMonoid Bool)} {f g : X ⟶ Y},
        r f g → r (Z ◁ f) (Z ◁ g)) ∧ ¬ HomRel.IsStableUnderWhisker r :=
  HomRel.exists_stable_left_not_right

/-- A first letter is kept by whiskering on the right, but a relation by it is not stable. -/
theorem right_not_enough :
    ∃ r : HomRel (Discrete (FreeMonoid Bool)),
      (∀ {X Y : Discrete (FreeMonoid Bool)} {f g : X ⟶ Y} (Z : Discrete (FreeMonoid Bool)),
        r f g → r (f ▷ Z) (g ▷ Z)) ∧ ¬ HomRel.IsStableUnderWhisker r :=
  HomRel.exists_stable_right_not_left

/-- The quotient by the closure is the quotient by the monoidal congruence generated: it
identifies two morphisms exactly when every monoidal congruence containing the relation does. -/
theorem quotient_whiskerClosure_eq_iff {X Y : C} (f g : X ⟶ Y) :
    (Quotient.functor (HomRel.WhiskerClosure r)).map f =
        (Quotient.functor (HomRel.WhiskerClosure r)).map g ↔
      ∀ s : HomRel C, Congruence s → HomRel.IsStableUnderWhisker s →
        (∀ {A B : C} {u v : A ⟶ B}, r u v → s u v) → s f g :=
  HomRel.functor_whiskerClosure_map_eq_iff r f g

section FreeBPHopf

open FreeBPHopfCat PROB PROB.Presented

/-- Example: in the free category on a BP Hopf algebra the closure of `(f)` and `(n)` relates
their whiskerings, but not the ribbon morphism with the identity. -/
theorem factorizable_closure :
    (∀ Z : FreeBPHopfCat, HomRel.WhiskerClosure FactorizableRelation
      (Z ◁ (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩)) (Z ◁ homMk Lamw)) ∧
      ¬ HomRel.WhiskerClosure FactorizableRelation
        (homMk vw : (⟨1⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) (homMk iw) := by
  refine ⟨fun Z => .whiskerLeft Z (.of .factorizable), fun h => ?_⟩
  obtain ⟨a, q, e, e'⟩ :=
    (FreeBPHopfCatTests.torusEval_whiskerClosure h [(1, 0)] [(1, 0)]).2 ⟨rfl, rfl⟩
  simp only [List.cons.injEq, and_true, Prod.mk.injEq] at e e'
  obtain ⟨rfl, rfl⟩ := e
  simp at e'

end FreeBPHopf

end CategoryTheory.QuotientMonoidalTests
