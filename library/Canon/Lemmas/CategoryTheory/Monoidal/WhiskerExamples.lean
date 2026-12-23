/-
Relations which are and are not stable under whiskering.
-/
import Canon.CategoryTheory.Monoidal.WhiskerStable
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Relations stable on one side or on both

Having equal images under a monoidal functor is stable under whiskering.  Among the words in two
letters, as a discrete monoidal category, relating the morphisms at words with a given last letter
is stable under whiskering on the left but not on the right, and with a given first letter on the
right but not on the left.

## Main results

* `CategoryTheory.HomRel.isStableUnderWhisker_of_functor`.
* `CategoryTheory.HomRel.exists_stable_left_not_right`, `exists_stable_right_not_left`.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory

namespace CategoryTheory.HomRel

/-- Having equal images under a monoidal functor is stable under whiskering. -/
theorem isStableUnderWhisker_of_functor {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    IsStableUnderWhisker (C := C) fun _ _ f g => F.map f = F.map g where
  whiskerLeft Z _ _ f g h := by
    rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft, h]
  whiskerRight {_ _ f g} Z h := by
    rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight, h]

/-- Some relation is stable under whiskering on the left but is not stable. -/
theorem exists_stable_left_not_right :
    ∃ r : HomRel (Discrete (FreeMonoid Bool)),
      (∀ (Z : Discrete (FreeMonoid Bool)) {X Y : Discrete (FreeMonoid Bool)} {f g : X ⟶ Y},
        r f g → r (Z ◁ f) (Z ◁ g)) ∧ ¬ IsStableUnderWhisker r := by
  refine ⟨fun X _ _ _ => (FreeMonoid.toList X.as).getLast? = some true, fun Z X _ _ _ h => ?_,
    fun hr => ?_⟩
  · change (FreeMonoid.toList (Z.as * X.as)).getLast? = some true
    rw [FreeMonoid.toList_mul, List.getLast?_append, h]
    rfl
  · have h := hr.whiskerRight (X := Discrete.mk (FreeMonoid.of true)) (f := 𝟙 _) (g := 𝟙 _)
      (Discrete.mk (FreeMonoid.of false)) rfl
    exact absurd h (by decide)

/-- Some relation is stable under whiskering on the right but is not stable. -/
theorem exists_stable_right_not_left :
    ∃ r : HomRel (Discrete (FreeMonoid Bool)),
      (∀ {X Y : Discrete (FreeMonoid Bool)} {f g : X ⟶ Y} (Z : Discrete (FreeMonoid Bool)),
        r f g → r (f ▷ Z) (g ▷ Z)) ∧ ¬ IsStableUnderWhisker r := by
  refine ⟨fun X _ _ _ => (FreeMonoid.toList X.as).head? = some true, fun {X _ _ _} Z h => ?_,
    fun hr => ?_⟩
  · change (FreeMonoid.toList (X.as * Z.as)).head? = some true
    rw [FreeMonoid.toList_mul, List.head?_append, h]
    rfl
  · have h := hr.whiskerLeft (X := Discrete.mk (FreeMonoid.of true)) (f := 𝟙 _) (g := 𝟙 _)
      (Discrete.mk (FreeMonoid.of false)) rfl
    exact absurd h (by decide)

end CategoryTheory.HomRel
