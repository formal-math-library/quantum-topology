import Canon.CategoryTheory.OppositeCategory
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.EpiMono

/-!
# Tests for the opposite category

`Op C` is the type of objects of `C` with the category structure `oppositeCategory C`. It is
shown to be isomorphic to Mathlib's `Cᵒᵖ`; its arrows are computed in the ordered set `ℕ` and in
the category of types; taking the opposite twice gives `C` back; and monomorphisms of the
opposite category are the epimorphisms of `C`.
-/

namespace CategoryTheory.oppositeCategory

open CategoryTheory Opposite

universe v u

/-- The objects of `C`, carrying the opposite category structure `oppositeCategory C`. -/
def Op (C : Type u) : Type u := C

instance instCategoryOp (C : Type u) [Category.{v} C] : Category.{v} (Op C) :=
  oppositeCategory C

variable (C : Type u) [Category.{v} C]

/-- The functor to Mathlib's opposite category `Cᵒᵖ`: `A ↦ op A`, `f ↦ f.op`. -/
def toOp : Op C ⥤ Cᵒᵖ where
  obj A := op (show C from A)
  map {A B} f := (show (show C from B) ⟶ (show C from A) from f).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor from Mathlib's opposite category `Cᵒᵖ`: `A ↦ unop A`, `f ↦ f.unop`. -/
def ofOp : Cᵒᵖ ⥤ Op C where
  obj A := (show Op C from unop A)
  map {A B} f := (show (show Op C from unop A) ⟶ (show Op C from unop B) from f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Going to `Cᵒᵖ` and back is the identity functor. -/
theorem toOp_comp_ofOp : toOp C ⋙ ofOp C = 𝟭 (Op C) :=
  rfl

/-- Coming from `Cᵒᵖ` and going back is the identity functor, so that the opposite category on
the objects of `C` is isomorphic to Mathlib's `Cᵒᵖ`. -/
theorem ofOp_comp_toOp : ofOp C ⋙ toOp C = 𝟭 Cᵒᵖ :=
  rfl

/-- The opposite of the opposite category is the category itself. -/
theorem oppositeCategory_oppositeCategory :
    @oppositeCategory C (oppositeCategory C) = (inferInstance : Category.{v} C) :=
  rfl

variable {C}

/-- The identity of `A` in the opposite category is the identity of `A` in `C`. -/
theorem id_eq (A : Op C) : 𝟙 A = (show (show C from A) ⟶ (show C from A) from 𝟙 (show C from A)) :=
  rfl

/-- Composition in the opposite category is composition in `C` in the other order. -/
theorem comp_eq {A B D : Op C} (f : A ⟶ B) (g : B ⟶ D) :
    f ≫ g = (show (show C from D) ⟶ (show C from A) from
      (show (show C from D) ⟶ (show C from B) from g) ≫
        (show (show C from B) ⟶ (show C from A) from f)) :=
  rfl

/-- A morphism of `C` is a monomorphism of the opposite category exactly when it is an
epimorphism of `C`. -/
theorem mono_iff_epi {A B : C} (f : A ⟶ B) :
    Mono (show (show Op C from B) ⟶ (show Op C from A) from f) ↔ Epi f := by
  constructor
  · intro h
    exact ⟨fun g k hgk => h.right_cancellation (Z := (show Op C from _)) g k hgk⟩
  · intro h
    exact ⟨fun g k hgk => h.left_cancellation g k hgk⟩

/-- In the opposite of the ordered set `ℕ` there is an arrow from `1` to `0`, because `0 ≤ 1`. -/
theorem nat_hom : Nonempty ((show Op ℕ from (1 : ℕ)) ⟶ (show Op ℕ from (0 : ℕ))) :=
  ⟨@homOfLE ℕ _ 0 1 (Nat.zero_le 1)⟩

/-- In the opposite of the ordered set `ℕ` there is no arrow from `0` to `1`. -/
theorem nat_not_hom : IsEmpty ((show Op ℕ from (0 : ℕ)) ⟶ (show Op ℕ from (1 : ℕ))) :=
  ⟨fun f => absurd (@leOfHom ℕ _ 1 0 f) (by decide)⟩

/-- In the opposite of the category of types there is an arrow from the one-point type to the
empty type: the empty function. -/
theorem type_hom : Nonempty ((show Op Type from Unit) ⟶ (show Op Type from Empty)) :=
  ⟨show (Empty : Type) ⟶ Unit from ↾fun x => x.elim⟩

/-- In the opposite of the category of types there is no arrow from the empty type to the
one-point type, as no function goes from a point to the empty type. -/
theorem type_not_hom : IsEmpty ((show Op Type from Empty) ⟶ (show Op Type from Unit)) :=
  ⟨fun f => ((show (Unit : Type) ⟶ Empty from f) ()).elim⟩

end CategoryTheory.oppositeCategory
