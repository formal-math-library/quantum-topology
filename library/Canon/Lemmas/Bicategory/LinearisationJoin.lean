/-
The join of two copies of the group with two elements.
-/
import Canon.Lemmas.Bicategory.Linearisation

/-!
# The join of two copies of the group with two elements

`CategoryTheory.JoinZ2` is the category with two objects, each with the group `ℤ/2` of
endomorphisms, one morphism from the first object to the second, and none back.  In its
linearisation both objects are simple (`CategoryTheory.JoinZ2.isSimple`), they are joined by a
1-morphism, and they are not equivalent (`CategoryTheory.JoinZ2.isEmpty_equivalence`).
-/

universe u

namespace CategoryTheory

/-- The two objects of the join of two copies of the group with two elements. -/
inductive JoinZ2 : Type
  /-- The first object. -/
  | left : JoinZ2
  /-- The second object. -/
  | right : JoinZ2
  deriving DecidableEq

namespace JoinZ2

/-- The morphisms of the join: the group with two elements at each object, one morphism from the
first object to the second, and none from the second to the first. -/
def Maps : JoinZ2 → JoinZ2 → Type
  | left, left => ZMod 2
  | left, right => Unit
  | right, right => ZMod 2
  | right, left => Empty

/-- The join of two copies of the group with two elements, seen as categories with one
object. -/
instance : Category JoinZ2 where
  Hom := Maps
  id X := match X with
    | left => (0 : ZMod 2)
    | right => (0 : ZMod 2)
  comp {X Y Z} f g := match X, Y, Z, f, g with
    | left, left, left, f, g => (show ZMod 2 from f) + (show ZMod 2 from g)
    | right, right, right, f, g => (show ZMod 2 from f) + (show ZMod 2 from g)
    | left, left, right, _, _ => ()
    | left, right, right, _, _ => ()
    | left, right, left, _, g => g.elim
    | right, left, _, f, _ => f.elim
    | right, right, left, _, g => g.elim
  id_comp {X Y} f := by
    rcases X with _ | _ <;> rcases Y with _ | _ <;>
      first | exact zero_add (show ZMod 2 from f) | rfl | exact Empty.elim f
  comp_id {X Y} f := by
    rcases X with _ | _ <;> rcases Y with _ | _ <;>
      first | exact add_zero (show ZMod 2 from f) | rfl | exact Empty.elim f
  assoc {W X Y Z} f g h := by
    rcases W with _ | _ <;> rcases X with _ | _ <;> rcases Y with _ | _ <;> rcases Z with _ | _ <;>
      first
      | exact add_assoc (show ZMod 2 from f) (show ZMod 2 from g) (show ZMod 2 from h)
      | rfl
      | exact Empty.elim f
      | exact Empty.elim g
      | exact Empty.elim h

/-- Every endomorphism of an object of the join is an isomorphism, its own inverse. -/
theorem isIso_end : ∀ {X : JoinZ2} (f : X ⟶ X), IsIso f
  | left, f =>
    have h : (show ZMod 2 from f) + (show ZMod 2 from f) = 0 :=
      (by decide : ∀ z : ZMod 2, z + z = 0) f
    ⟨f, h, h⟩
  | right, f =>
    have h : (show ZMod 2 from f) + (show ZMod 2 from f) = 0 :=
      (by decide : ∀ z : ZMod 2, z + z = 0) f
    ⟨f, h, h⟩

/-- Every monomorphism of the join is an isomorphism: the morphism from the first object to the
second equalises the two endomorphisms of the first. -/
theorem isIso_of_mono : ∀ {X Y : JoinZ2} (f : X ⟶ Y), Mono f → IsIso f
  | left, left, f, _ => isIso_end f
  | right, right, f, _ => isIso_end f
  | right, left, f, _ => Empty.elim f
  | left, right, f, _ =>
    absurd (show (0 : ZMod 2) = 1 from (cancel_mono f).1
      (show (show left ⟶ left from (0 : ZMod 2)) ≫ f =
        (show left ⟶ left from (1 : ZMod 2)) ≫ f from rfl)) (by decide)

/-- Each object of the join has two endomorphisms. -/
instance fintypeEnd : ∀ X : JoinZ2, Fintype (X ⟶ X)
  | left => inferInstanceAs (Fintype (ZMod 2))
  | right => inferInstanceAs (Fintype (ZMod 2))

/-- Each object of the join has two endomorphisms. -/
theorem card_end : ∀ X : JoinZ2, Fintype.card (X ⟶ X) = 2
  | left => ZMod.card 2
  | right => ZMod.card 2

variable {R : Type u} [CommRing R]

/-- The two objects of the linearisation of the join are not equivalent: there is no 1-morphism
from the second to the first. -/
theorem isEmpty_equivalence :
    IsEmpty (Bicategory.Equivalence (⟨left⟩ : Linearisation R JoinZ2) ⟨right⟩) :=
  ⟨fun e => Empty.elim e.inv.as⟩

/-- Both objects of the linearisation of the join are simple. -/
theorem isSimple [Nontrivial R] (X : Linearisation R JoinZ2) : Bicategory.IsSimple X :=
  Linearisation.isSimple_of_forall_isIso X fun _ f hf => isIso_of_mono f hf

/-- The 1-morphism from the first object of the linearisation of the join to the second. -/
def arrow : (⟨left⟩ : Linearisation R JoinZ2) ⟶ ⟨right⟩ := ⟨()⟩

end JoinZ2

end CategoryTheory
