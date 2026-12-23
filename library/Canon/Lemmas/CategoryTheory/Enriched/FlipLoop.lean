import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# A category enriched in sets with an involution

`FlipLoop` has one object, and its endomorphisms are the integers modulo `3` under addition, with
negation as the involution. The identity is the only fixed endomorphism, so the maps from the
point into its hom-object do not see the whole of the hom-object.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.FlipLoop

/-- Sets with an involution, as functors out of the group of order two. -/
abbrev Flip : Type 1 := SingleObj (Multiplicative (ZMod 2)) ⥤ Type

/-- The action of the group of order two on the integers modulo `3`, by negation. -/
def negBy (g : ZMod 2) (x : ZMod 3) : ZMod 3 :=
  if g = 0 then x else -x

theorem negBy_mul : ∀ g h : ZMod 2, ∀ x, negBy (g + h) x = negBy g (negBy h x) := by decide

theorem negBy_zero : ∀ g : ZMod 2, negBy g 0 = 0 := by decide

theorem negBy_add : ∀ g : ZMod 2, ∀ x y, negBy g (x + y) = negBy g x + negBy g y := by decide

theorem eq_zero_of_fixed : ∀ x : ZMod 3, x = negBy 1 x → x = 0 := by decide

/-- The integers modulo `3`, with negation as the involution. -/
def endObj : Flip where
  obj _ := ZMod 3
  map g := TypeCat.ofHom fun x : ZMod 3 ↦ negBy (Multiplicative.toAdd g) x
  map_id _ := by ext x; exact (if_pos rfl : negBy 0 x = x)
  map_comp f g := by ext x; exact negBy_mul (Multiplicative.toAdd g) (Multiplicative.toAdd f) x

/-- The one object. -/
structure Obj : Type where
  mk ::

instance : EnrichedCategory Flip Obj where
  Hom _ _ := endObj
  id _ :=
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (0 : ZMod 3)
      naturality := fun _ _ g ↦ by ext; exact (negBy_zero _).symm }
  comp _ _ _ :=
    { app := fun _ ↦ TypeCat.ofHom fun p : ZMod 3 × ZMod 3 ↦ p.1 + p.2
      naturality := fun _ _ g ↦ by ext p; exact (negBy_add _ p.1 p.2).symm }
  id_comp _ _ := by ext _ x; exact zero_add (show ZMod 3 from x)
  comp_id _ _ := by ext _ x; exact add_zero (show ZMod 3 from x)
  assoc _ _ _ _ := by ext _ ⟨x, y, z⟩; exact add_assoc (show ZMod 3 from x) y z

/-- The set with no element. -/
def emptyObj : Flip := (Functor.const _).obj PEmpty

theorem hom_ext_of_isEmpty {X Y : Flip} (h : ∀ a, IsEmpty (X.obj a)) (f g : X ⟶ Y) : f = g := by
  ext a x
  exact (h a).elim x

/-- The identity is the only endomorphism that the involution fixes. -/
theorem subsingleton_fixed : Subsingleton (𝟙_ Flip ⟶ endObj) := by
  refine ⟨fun f g ↦ ?_⟩
  ext a x
  have fixed : ∀ k : 𝟙_ Flip ⟶ endObj,
      @Eq (ZMod 3) (k.app a x) 0 := fun k ↦
    eq_zero_of_fixed _ (congrArg (fun m ↦ m x)
      (k.naturality (X := a) (Y := a) (Multiplicative.ofAdd 1)))
  exact (fixed f).trans (fixed g).symm

/-- The whole hom-object has more than one endomorphism. -/
theorem exists_ne_endObj : ∃ f g : endObj ⟶ endObj, f ≠ g :=
  ⟨𝟙 _,
    { app := fun _ ↦ TypeCat.ofHom fun _ ↦ (0 : ZMod 3)
      naturality := fun _ _ g ↦ by ext; exact (negBy_zero _).symm },
    fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (congrArg (fun k : endObj ⟶ endObj ↦
      k.app (SingleObj.star _) (1 : ZMod 3)) h)⟩

end CategoryTheory.FlipLoop
