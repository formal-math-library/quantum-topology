import Canon.CategoryTheory.Functor.Contravariant
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Tests of contravariant functors

* the two laws in their spelled-out form: identities are kept and composition is reversed;
* spelled-out data (an object map, an arrow-reversing map on morphisms, and the two laws) are the
  same thing as a contravariant functor;
* examples: the functor `Hom(-, X)`, with its value on a morphism, and the inverse image functor
  on subsets, built from its spelled-out data;
* contravariant functors to `D` are the functors to the opposite of `D`, and the composite of two
  contravariant functors is an ordinary functor;
* a non-example: no contravariant functor from the poset `ℕ` to itself is injective on objects,
  whereas one to `ℤ` is.
-/

namespace CategoryTheory.ContravariantFunctor

universe v₁ v₂ v₃ u₁ u₂ u₃

open Opposite

section Laws

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Property. A contravariant functor reverses arrows: the image of `f : A ⟶ B` goes from the
image of `B` to the image of `A`, and the identity of `A` goes to the identity of its image. -/
theorem map_id_op (F : ContravariantFunctor C D) (A : C) :
    F.map (𝟙 A).op = 𝟙 (F.obj (op A)) := by
  rw [op_id, F.map_id]

/-- Property. A contravariant functor reverses composition: `F (f ≫ g) = F g ≫ F f`, that is
`F (g ∘ f) = F f ∘ F g`. -/
theorem map_comp_op (F : ContravariantFunctor C D) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    F.map (f ≫ g).op = F.map g.op ≫ F.map f.op := by
  rw [op_comp, F.map_comp]

/-- The spelled-out form of a contravariant functor: a map on objects, a map on morphisms that
reverses their direction, preservation of identities, and reversal of composition. -/
structure SpelledOut (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] where
  /-- The map on objects. -/
  obj : C → D
  /-- The map on morphisms, which reverses their direction. -/
  map : ∀ {A B : C}, (A ⟶ B) → (obj B ⟶ obj A)
  /-- Identities are preserved. -/
  map_id : ∀ A : C, map (𝟙 A) = 𝟙 (obj A)
  /-- Composition is reversed. -/
  map_comp : ∀ {A B E : C} (f : A ⟶ B) (g : B ⟶ E), map (f ≫ g) = map g ≫ map f

/-- The contravariant functor with given spelled-out data. -/
def ofSpelledOut (S : SpelledOut C D) : ContravariantFunctor C D where
  obj A := S.obj A.unop
  map f := S.map f.unop
  map_id A := S.map_id A.unop
  map_comp f g := S.map_comp g.unop f.unop

/-- The spelled-out data of a contravariant functor. -/
def toSpelledOut (F : ContravariantFunctor C D) : SpelledOut C D where
  obj A := F.obj (op A)
  map f := F.map f.op
  map_id A := map_id_op F A
  map_comp f g := map_comp_op F f g

/-- Property. Passing from a contravariant functor to its spelled-out data and back gives the
functor again. -/
theorem ofSpelledOut_toSpelledOut (F : ContravariantFunctor C D) :
    ofSpelledOut (toSpelledOut F) = F :=
  rfl

/-- Property. Passing from spelled-out data to the contravariant functor and back gives the
data again. -/
theorem toSpelledOut_ofSpelledOut (S : SpelledOut C D) : toSpelledOut (ofSpelledOut S) = S :=
  rfl

/-- Property. A contravariant functor from `C` to `D` is the same as a functor from `C` to the
opposite of `D`: the two passages are inverse to each other. -/
theorem rightOp_leftOp (F : ContravariantFunctor C D) (G : C ⥤ Dᵒᵖ) :
    (F.rightOp.leftOp : ContravariantFunctor C D) = F ∧
      (G.leftOp : ContravariantFunctor C D).rightOp = G :=
  ⟨rfl, rfl⟩

/-- Property. The composite of two contravariant functors is a functor in the ordinary sense: it
sends `f : A ⟶ B` to a morphism from the image of `A` to the image of `B`, namely `G (F f)`. -/
theorem rightOp_comp_map {E : Type u₃} [Category.{v₃} E] (F : ContravariantFunctor C D)
    (G : ContravariantFunctor D E) {A B : C} (f : A ⟶ B) :
    (F.rightOp ⋙ G).map f = G.map (F.map f.op).op :=
  rfl

end Laws

section Examples

/-- Example. For an object `X` of `C`, the functor `Hom(-, X)` is a contravariant functor from
`C` to types; it sends `A` to the set of morphisms `A ⟶ X`. -/
def homTo {C : Type u₁} [Category.{v₁} C] (X : C) : ContravariantFunctor C (Type v₁) :=
  yoneda.obj X

/-- Value. `Hom(-, X)` sends `f : A ⟶ B` to the map `Hom(B, X) → Hom(A, X)` that composes with
`f`. -/
theorem homTo_map {C : Type u₁} [Category.{v₁} C] (X : C) {A B : C} (f : A ⟶ B) (g : B ⟶ X) :
    (homTo X).map f.op g = f ≫ g :=
  rfl

/-- Example. The inverse image functor: it sends a type `X` to the type of its subsets and a map
`f : X → Y` to the map `Set Y → Set X` taking inverse images. It is built from its spelled-out
data. -/
def inverseImage : ContravariantFunctor (Type u₁) (Type u₁) :=
  ofSpelledOut
    { obj := fun X => Set X
      map := fun f => TypeCat.ofHom fun S => f ⁻¹' S
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- Value. The inverse image functor sends `f : X → Y` to `S ↦ f ⁻¹' S`. -/
theorem inverseImage_map {X Y : Type u₁} (f : X → Y) (S : Set Y) :
    inverseImage.map (TypeCat.ofHom f).op S = f ⁻¹' S :=
  rfl

/-- Example. Negation is a contravariant functor from the poset `ℕ` to the poset `ℤ` that is
injective on objects. -/
theorem exists_injective_obj_nat_int :
    ∃ F : ContravariantFunctor ℕ ℤ, Function.Injective F.obj := by
  refine ⟨ofSpelledOut
    { obj := fun n => -(n : ℤ)
      map := fun f => homOfLE (by simpa using leOfHom f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }, ?_⟩
  intro A B h
  have h' : -((unop A : ℕ) : ℤ) = -((unop B : ℕ) : ℤ) := h
  exact unop_injective (by omega)

/-- Non-example. No contravariant functor from the poset `ℕ` to itself is injective on objects:
it would give a strictly decreasing sequence of natural numbers. The identity of `ℕ`, which is
injective on objects, is therefore not contravariant. -/
theorem not_exists_injective_obj_nat :
    ¬ ∃ F : ContravariantFunctor ℕ ℕ, Function.Injective F.obj := by
  rintro ⟨F, hF⟩
  have hstep : ∀ n : ℕ, F.obj (op (n + 1)) < F.obj (op n) := by
    intro n
    have hle : F.obj (op (n + 1)) ≤ F.obj (op n) :=
      leOfHom (F.map (homOfLE (Nat.le_succ n)).op)
    refine lt_of_le_of_ne hle fun h => ?_
    have := congrArg unop (hF h)
    simp at this
  have hbound : ∀ n : ℕ, F.obj (op n) + n ≤ F.obj (op 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hstep n; omega
  have := hbound (F.obj (op 0) + 1)
  omega

end Examples

end CategoryTheory.ContravariantFunctor
