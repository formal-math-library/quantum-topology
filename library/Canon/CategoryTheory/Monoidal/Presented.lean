/-
Strict braided monoidal categories presented by generators and relations.
-/
import Canon.CategoryTheory.Monoidal.Presentation
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.Ext

/-!
# Presented braided monoidal categories on natural numbers

The category presented by operations and relations has the natural numbers as objects and the
classes of words as morphisms.  It is strict monoidal under addition and braided.

## Main definitions

* `CategoryTheory.PROB.Presented.bundle`: objects, morphisms, juxtaposition and crossings in one
  package.
* `CategoryTheory.PROB.Presented R`: the presented category, with `category`, `monoidalCategory`
  and `braidedCategory` as the components of the package.
* `CategoryTheory.PROB.Presented.homMk`: the morphism of a word.
-/

universe u

open CategoryTheory

namespace CategoryTheory.PROB

variable {G : ℕ → ℕ → Type u}

namespace Presented

variable {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}

/-- An object of the presented category: a tensor power of the generator, by its number of
factors. -/
@[ext]
structure Rank (R : ∀ a b : ℕ, Word G a b → Word G a b → Prop) : Type where
  /-- The number of tensor factors. -/
  rank : ℕ

namespace Rank

/-- The classes of words between two objects. -/
def Hom (X Y : Rank R) : Type u :=
  Quotient (congrSetoid R X.rank Y.rank)

/-- Classes of words form a category under composition of words. -/
abbrev category : Category (Rank R) where
  Hom := Hom
  id X := Quotient.mk _ (Word.id X.rank)
  comp f g := Quotient.liftOn₂ f g (fun f g => Quotient.mk _ (f.comp g))
    fun _ _ _ _ h h' => Quotient.sound (Congr.comp_congr h h')
  id_comp f := Quotient.inductionOn f fun f => Quotient.sound (Congr.id_comp f)
  comp_id f := Quotient.inductionOn f fun f => Quotient.sound (Congr.comp_id f)
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h => Quotient.sound (Congr.assoc f g h)

attribute [local instance] category

/-- The morphism presented by a word. -/
def classOf {a b : ℕ} (f : Word G a b) : (mk a : Rank R) ⟶ mk b :=
  Quotient.mk _ f

theorem classOf_comp {a b c : ℕ} (f : Word G a b) (g : Word G b c) :
    (classOf (f.comp g) : (mk a : Rank R) ⟶ mk c) = classOf f ≫ classOf g :=
  rfl

theorem classOf_surjective {a b : ℕ} :
    Function.Surjective (classOf : Word G a b → ((mk a : Rank R) ⟶ mk b)) :=
  Quotient.mk_surjective

theorem classOf_sound {a b : ℕ} {f g : Word G a b} (h : Congr R f g) :
    (classOf f : (mk a : Rank R) ⟶ mk b) = classOf g :=
  Quotient.sound h

theorem classOf_cast {a b : ℕ} (h : a = b) :
    (classOf (Word.cast h) : (mk a : Rank R) ⟶ mk b) = eqToHom (congrArg mk h) := by
  subst h
  rfl

/-- Juxtaposition of classes of words. -/
def tensorClass {X₁ Y₁ X₂ Y₂ : Rank R} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    mk (R := R) (X₁.rank + X₂.rank) ⟶ mk (Y₁.rank + Y₂.rank) :=
  Quotient.liftOn₂ f g (fun f g => classOf (f.tensor g))
    fun _ _ _ _ h h' => Quotient.sound (Congr.tensor_congr h h')

/-- Juxtaposition, with identities for the associators and unitors. -/
abbrev monoidalStruct : MonoidalCategoryStruct (Rank R) where
  tensorObj X Y := mk (X.rank + Y.rank)
  tensorHom f g := tensorClass f g
  whiskerLeft X _ _ f := tensorClass (𝟙 X) f
  whiskerRight f Y := tensorClass f (𝟙 Y)
  tensorUnit := mk 0
  associator _ _ _ := eqToIso (congrArg mk (Nat.add_assoc _ _ _))
  leftUnitor X := eqToIso (congrArg mk (Nat.zero_add X.rank))
  rightUnitor X := eqToIso (congrArg mk (Nat.add_zero X.rank))

open MonoidalCategory

attribute [local instance] monoidalStruct

theorem id_tensorClass_id (X Y : Rank R) :
    tensorClass (𝟙 X) (𝟙 Y) = 𝟙 (mk (X.rank + Y.rank) : Rank R) :=
  Quotient.sound (Congr.tensor_id X.rank Y.rank)

theorem eqToHom_tensorHom_id {X Y : Rank R} (h : X = Y) (Z : Rank R) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (by rw [h]) := by
  subst h
  exact id_tensorClass_id _ _

theorem id_tensorHom_eqToHom {X Y : Rank R} (h : X = Y) (Z : Rank R) :
    (𝟙 Z ⊗ₘ eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  exact id_tensorClass_id _ _

theorem associator_eq (X Y Z : Rank R) :
    α_ X Y Z = eqToIso (congrArg mk (Nat.add_assoc X.rank Y.rank Z.rank)) :=
  rfl

theorem leftUnitor_eq (X : Rank R) :
    λ_ X = eqToIso (congrArg mk (Nat.zero_add X.rank)) :=
  rfl

theorem rightUnitor_eq (X : Rank R) :
    ρ_ X = eqToIso (congrArg mk (Nat.add_zero X.rank)) :=
  rfl

theorem tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Rank R} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  induction f₁ using Quotient.inductionOn
  induction f₂ using Quotient.inductionOn
  induction g₁ using Quotient.inductionOn
  induction g₂ using Quotient.inductionOn
  exact (Quotient.sound (Congr.tensor_comp _ _ _ _)).symm

theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Rank R} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) := by
  obtain ⟨T₁, rfl⟩ := classOf_surjective f₁
  obtain ⟨T₂, rfl⟩ := classOf_surjective f₂
  obtain ⟨T₃, rfl⟩ := classOf_surjective f₃
  have h := classOf_sound (R := R) (Congr.tensor_assoc T₁ T₂ T₃)
  rw [classOf_comp, classOf_comp, classOf_cast, classOf_cast] at h
  exact h

theorem leftUnitor_naturality {X Y : Rank R} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (Rank R)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  obtain ⟨T, rfl⟩ := classOf_surjective f
  have h := classOf_sound (R := R) (Congr.zero_tensor T)
  rw [classOf_comp, classOf_comp, classOf_cast, classOf_cast] at h
  exact h

theorem rightUnitor_naturality {X Y : Rank R} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (Rank R))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  obtain ⟨T, rfl⟩ := classOf_surjective f
  change classOf (T.tensor (Word.id 0)) ≫ 𝟙 _ = 𝟙 _ ≫ classOf T
  rw [Category.comp_id, Category.id_comp]
  exact classOf_sound (Congr.tensor_zero T)

theorem pentagon (W X Y Z : Rank R) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  simp only [associator_eq, eqToIso.hom]
  rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
  simp

theorem triangle (X Y : Rank R) :
    (α_ X (𝟙_ (Rank R)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom]
  rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom]
  simp

/-- Classes of words form a strict monoidal category under juxtaposition. -/
abbrev monoidalCategory : MonoidalCategory (Rank R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorClass_id)
    (tensorHom_comp_tensorHom := tensorHom_comp)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := pentagon)
    (triangle := triangle)

attribute [local instance] monoidalCategory

/-- The braiding by crossings of blocks. -/
def braidIso (X Y : Rank R) : X ⊗ Y ≅ Y ⊗ X where
  hom := classOf (Word.braid X.rank Y.rank)
  inv := classOf (Word.braidInv X.rank Y.rank)
  hom_inv_id := classOf_sound (Congr.braid_inv _ _)
  inv_hom_id := classOf_sound (Congr.inv_braid _ _)

theorem braidIso_naturality_right (X : Rank R) {Y Z : Rank R} (f : Y ⟶ Z) :
    X ◁ f ≫ (braidIso X Z).hom = (braidIso X Y).hom ≫ f ▷ X := by
  obtain ⟨T, rfl⟩ := classOf_surjective f
  exact classOf_sound (Congr.braid_natural (Word.id _) T)

theorem braidIso_naturality_left {X Y : Rank R} (f : X ⟶ Y) (Z : Rank R) :
    f ▷ Z ≫ (braidIso Y Z).hom = (braidIso X Z).hom ≫ Z ◁ f := by
  obtain ⟨T, rfl⟩ := classOf_surjective f
  exact classOf_sound (Congr.braid_natural T (Word.id _))

theorem hexagon_forward (X Y Z : Rank R) :
    (α_ X Y Z).hom ≫ (braidIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((braidIso X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (braidIso X Z).hom) := by
  have h := classOf_sound (R := R) (Congr.braid_add_right X.rank Y.rank Z.rank)
  simp only [classOf_comp, classOf_cast] at h
  rw [associator_eq, associator_eq, associator_eq]
  simp only [eqToIso.hom]
  rw [show (braidIso X (Y ⊗ Z)).hom =
    classOf (Word.braid X.rank (Y.rank + Z.rank)) from rfl, h]
  simp
  rfl

theorem hexagon_reverse (X Y Z : Rank R) :
    (α_ X Y Z).inv ≫ (braidIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (braidIso Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((braidIso X Z).hom ▷ Y) := by
  have h := classOf_sound (R := R) (Congr.braid_add_left X.rank Y.rank Z.rank)
  simp only [classOf_comp, classOf_cast] at h
  rw [associator_eq, associator_eq, associator_eq]
  simp only [eqToIso.inv]
  rw [show (braidIso (X ⊗ Y) Z).hom =
    classOf (Word.braid (X.rank + Y.rank) Z.rank) from rfl, h]
  simp
  rfl

/-- Classes of words are braided by the crossings of blocks. -/
abbrev braidedCategory : BraidedCategory (Rank R) where
  braiding := braidIso
  braiding_naturality_right := braidIso_naturality_right
  braiding_naturality_left := braidIso_naturality_left
  hexagon_forward := hexagon_forward
  hexagon_reverse := hexagon_reverse

end Rank

/-- Tensor powers of the generator with the classes of words between them, juxtaposition and the
crossings of blocks, in one package. -/
abbrev bundle (R : ∀ a b : ℕ, Word G a b → Word G a b → Prop) :
    Σ' (C : Type) (_ : Category.{u} C) (_ : MonoidalCategory C), BraidedCategory C :=
  ⟨Rank R, Rank.category, Rank.monoidalCategory, Rank.braidedCategory⟩

end Presented

/-- The strict braided monoidal category generated by one object subject to the operations `G` and
the relations `R`, as the package `Presented.bundle R`: an object is a tensor power of the
generator, given by its number of factors, a morphism a class of words in operations, identities
and crossings modulo `Congr R`, composition is that of words, tensor is juxtaposition, which adds
ranks, and the braiding crosses blocks.  The type is that of the objects, the three instances
after it being the other components of the package.

See more: bbrp-algebraic-presentation-4 p.20
Convention: stated for any operations and relations on one generator, of which the free category on a BP Hopf algebra is the case of `FreeBPHopfCat.Relation`; objects are given by rank. -/
abbrev Presented (R : ∀ a b : ℕ, Word G a b → Word G a b → Prop) : Type :=
  (Presented.bundle R).1

namespace Presented

variable {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}

/-- The object of a given rank. -/
@[match_pattern] abbrev mk (a : ℕ) : Presented R :=
  Rank.mk (R := R) a

/-- The number of tensor factors of an object. -/
abbrev rank (X : Presented R) : ℕ :=
  Rank.rank (R := R) X

theorem ext {X Y : Presented R} (h : X.rank = Y.rank) : X = Y :=
  Rank.ext (R := R) h

/-- The category presented by the operations and the relations `R`: a morphism is a class of
words modulo `Congr R`, composed by composing words.

See more: bbrp-algebraic-presentation-4 p.20 -/
instance category : Category (Presented R) :=
  (bundle R).2.1

/-- The strict monoidal structure of juxtaposition: ranks add, and the associators and unitors are
the identities between equal sums.

See more: bbrp-algebraic-presentation-4 p.20 -/
instance monoidalCategory : MonoidalCategory (Presented R) :=
  (bundle R).2.2.1

/-- The strict braided monoidal category generated by one object subject to the operations `G` and
the relations `R`: the objects are the tensor powers of the generator, the morphisms the classes
of words modulo the relations and the axioms, and the braiding the crossings of blocks.

See more: bbrp-algebraic-presentation-4 p.20
Convention: objects are given by rank; stated for any operations and relations on one generator, of which the free category on a BP Hopf algebra is the case of `FreeBPHopfCat.Relation`. -/
instance braidedCategory : BraidedCategory (Presented R) :=
  (bundle R).2.2.2

/-- The morphism presented by a word. -/
def homMk {a b : ℕ} (f : Word G a b) : (mk a : Presented R) ⟶ mk b :=
  Rank.classOf f

theorem homMk_comp {a b c : ℕ} (f : Word G a b) (g : Word G b c) :
    (homMk (f.comp g) : (mk a : Presented R) ⟶ mk c) = homMk f ≫ homMk g :=
  rfl

theorem homMk_id (a : ℕ) : homMk (Word.id a) = 𝟙 (mk a : Presented R) :=
  rfl

theorem homMk_surjective {a b : ℕ} :
    Function.Surjective (homMk : Word G a b → ((mk a : Presented R) ⟶ mk b)) :=
  Rank.classOf_surjective

theorem homMk_sound {a b : ℕ} {f g : Word G a b} (h : Congr R f g) :
    (homMk f : (mk a : Presented R) ⟶ mk b) = homMk g :=
  Rank.classOf_sound h

theorem homMk_eq_iff {a b : ℕ} {f g : Word G a b} :
    (homMk f : (mk a : Presented R) ⟶ mk b) = homMk g ↔ Congr R f g :=
  ⟨Quotient.exact, homMk_sound⟩

theorem homMk_cast {a b : ℕ} (h : a = b) :
    (homMk (Word.cast h) : (mk a : Presented R) ⟶ mk b) = eqToHom (congrArg mk h) :=
  Rank.classOf_cast h

open MonoidalCategory

theorem tensorHom_homMk {a b c d : ℕ} (f : Word G a b) (g : Word G c d) :
    ((homMk f : (mk a : Presented R) ⟶ mk b) ⊗ₘ (homMk g : (mk c : Presented R) ⟶ mk d)) =
      homMk (f.tensor g) :=
  rfl

theorem associator_eq (X Y Z : Presented R) :
    α_ X Y Z = eqToIso (congrArg mk (Nat.add_assoc X.rank Y.rank Z.rank)) :=
  rfl

theorem leftUnitor_eq (X : Presented R) :
    λ_ X = eqToIso (congrArg mk (Nat.zero_add X.rank)) :=
  rfl

theorem rightUnitor_eq (X : Presented R) :
    ρ_ X = eqToIso (congrArg mk (Nat.add_zero X.rank)) :=
  rfl

end Presented

end CategoryTheory.PROB
