import Canon.Lemmas.Bicategory.GradedWords.Monoidal
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The strict 2-category of words of graded finite sets

The strict monoidal category of words of graded finite sets is the category of 1-morphisms of
a strict 2-category with one object: the composite of two 1-morphisms is the concatenation of
the words, and whiskering is the Kronecker product with an identity matrix.

## Main definitions

* `GradedWords.Deloop G k`: the 2-category with one object.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

variable (G : Type u) [DecidableEq G] [AddCommGroup G] (k : Type v) [Field k]

/-- The 2-category with one object whose 1-morphisms are the words of graded finite sets,
composed by concatenation, and whose 2-morphisms are the matrices. -/
abbrev Deloop : Type :=
  MonoidalSingleObj (Word G k)

instance : Bicategory.Strict (Deloop G k) where
  id_comp f := Word.nil_append f
  comp_id f := Word.append_nil f
  assoc f g h := Word.append_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

variable {G k}

/-- The 1-morphisms between equal objects are empty words. -/
theorem eqToHom_eq_nil {a b : Deloop G k} (h : a = b) : (eqToHom h : a ⟶ b) = Word.nil := by
  subst h
  rfl

/-- The identity 1-morphism of the delooping is the empty word. -/
theorem id_eq_nil (a : Deloop G k) : (𝟙 a : a ⟶ a) = Word.nil :=
  rfl

/-- The composition of 1-morphisms of the delooping is the concatenation of words. -/
theorem comp_eq_append {a b c : Deloop G k} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = Word.append f g :=
  rfl

/-- Whiskering a 2-morphism of the delooping on the left by a word is the Kronecker product with
the identity of the word. -/
theorem bicategory_whiskerLeft_eq {a b c : Deloop G k} (f : a ⟶ b) {g h : b ⟶ c} (β : g ⟶ h) :
    f ◁ β = tensorHom (𝟙 (f : Word G k)) β :=
  rfl

/-- Whiskering a 2-morphism of the delooping on the right by a word is the Kronecker product with
the identity of the word. -/
theorem bicategory_whiskerRight_eq {a b c : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    α ▷ h = tensorHom α (𝟙 (h : Word G k)) :=
  rfl

/-- The associator of the delooping is the morphism of the associativity of concatenation. -/
theorem bicategory_associator_hom_toFun {a b c d : Deloop G k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).hom = eqToHom (Word.append_assoc f g h) :=
  rfl

/-- The inverse of the associator of the delooping is the morphism of the associativity of
concatenation, read backwards. -/
theorem bicategory_associator_inv_toFun {a b c d : Deloop G k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).inv = eqToHom (Word.append_assoc f g h).symm :=
  rfl

end GradedWords
