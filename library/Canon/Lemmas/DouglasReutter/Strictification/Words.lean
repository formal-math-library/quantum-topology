import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The strict monoidal category of signed words

For a monoidal category `C` with right duals, a signed word is a list of objects of `C`, each
with a sign.  A letter `(X, true)` stands for `X` and a letter `(X, false)` for `Xᘁ`; a word
stands for the tensor product of its letters.  The morphisms between two words are the morphisms
of the tensor products.  The concatenation of words is a tensor product for which the associator
and the unitors are identities, and the functor to `C` is monoidal and an equivalence.

## Main definitions

* `DouglasReutter.SignedWord C`: the signed words, with their strict monoidal structure.
* `DouglasReutter.SignedWord.forget C`: the monoidal functor to `C`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace DouglasReutter

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A signed word: a list of objects with signs. -/
@[ext]
structure SignedWord where
  /-- The list of the letters. -/
  letters : List (C × Bool)

namespace SignedWord

variable {C}

/-- The object of a letter: `X` for a positive and `Xᘁ` for a negative one. -/
def letterObj : C × Bool → C
  | (X, true) => X
  | (X, false) => (Xᘁ : C)

/-- The tensor product of the letters of a list. -/
def listObj : List (C × Bool) → C
  | [] => 𝟙_ C
  | a :: l => letterObj a ⊗ listObj l

/-- The object for which a word stands. -/
abbrev obj (w : SignedWord C) : C :=
  listObj w.letters

/-- A morphism of words: a morphism of the objects for which they stand. -/
@[ext]
structure Hom (w w' : SignedWord C) where
  /-- The underlying morphism. -/
  hom : w.obj ⟶ w'.obj

instance : Category.{v} (SignedWord C) where
  Hom := Hom
  id w := ⟨𝟙 w.obj⟩
  comp f g := ⟨f.hom ≫ g.hom⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- Two morphisms of words with the same underlying morphism are equal. -/
@[ext]
theorem hom_ext {w w' : SignedWord C} {f g : w ⟶ w'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying morphism of an identity. -/
@[simp]
theorem id_hom (w : SignedWord C) : Hom.hom (𝟙 w) = 𝟙 w.obj :=
  rfl

/-- The underlying morphism of a composite. -/
@[simp]
theorem comp_hom {w w' w'' : SignedWord C} (f : w ⟶ w') (g : w' ⟶ w'') :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

variable (C) in
/-- The functor that sends a word to the object for which it stands. -/
@[simps]
def forget : SignedWord C ⥤ C where
  obj w := w.obj
  map f := f.hom

/-- The functor to the category is fully faithful. -/
def fullyFaithfulForget : (forget C).FullyFaithful where
  preimage f := ⟨f⟩

instance : (forget C).Full :=
  fullyFaithfulForget.full

instance : (forget C).Faithful :=
  fullyFaithfulForget.faithful

instance : (forget C).EssSurj :=
  ⟨fun X => ⟨⟨[(X, true)]⟩, ⟨ρ_ X⟩⟩⟩

instance : (forget C).IsEquivalence where

/-- The isomorphism from the tensor product of two lists to their concatenation. -/
def mergeIso : ∀ l l' : List (C × Bool), listObj l ⊗ listObj l' ≅ listObj (l ++ l')
  | [], l' => λ_ (listObj l')
  | a :: l, l' => α_ _ _ _ ≪≫ whiskerLeftIso (letterObj a) (mergeIso l l')

/-- The underlying morphism of an identity along an equality of words. -/
theorem eqToHom_hom {w w' : SignedWord C} (h : w = w') :
    Hom.hom (eqToHom h) = eqToHom (congrArg obj h) := by
  subst h
  rfl

omit [RightRigidCategory C] in
/-- The inductive step of the associativity of the merging isomorphisms. -/
theorem whiskerLeft_assoc_step (X A B D P Q R S : C) (m₁ : A ⊗ B ⟶ P) (m₂ : P ⊗ D ⟶ Q)
    (e : Q ⟶ R) (n₁ : B ⊗ D ⟶ S) (n₂ : A ⊗ S ⟶ R)
    (h : m₁ ▷ D ≫ m₂ ≫ e = (α_ A B D).hom ≫ A ◁ n₁ ≫ n₂) :
    ((α_ X A B).hom ≫ X ◁ m₁) ▷ D ≫ ((α_ X P D).hom ≫ X ◁ m₂) ≫ X ◁ e =
      (α_ (X ⊗ A) B D).hom ≫ (X ⊗ A) ◁ n₁ ≫ (α_ X A S).hom ≫ X ◁ n₂ := by
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, h]
  simp

omit [RightRigidCategory C] in
/-- The inductive step of the compatibility of merging with the right unitor. -/
theorem whiskerLeft_unit_step (X A P : C) (m : A ⊗ 𝟙_ C ⟶ P) (e : P ⟶ A)
    (h : m ≫ e = (ρ_ A).hom) :
    ((α_ X A (𝟙_ C)).hom ≫ X ◁ m) ≫ X ◁ e = (ρ_ (X ⊗ A)).hom := by
  rw [Category.assoc, ← whiskerLeft_comp, h]
  simp

/-- Tensoring with a letter on the left takes the identification of two equal lists to that of
the lists with this letter added. -/
theorem eqToHom_listObj_cons (a : C × Bool) {l l' : List (C × Bool)} (h : l = l') :
    eqToHom (congrArg listObj (congrArg (List.cons a) h)) =
      letterObj a ◁ eqToHom (congrArg listObj h) := by
  subst h
  exact (whiskerLeft_id _ _).symm

/-- The merging isomorphisms are associative. -/
theorem mergeIso_assoc : ∀ l l' l'' : List (C × Bool),
    (mergeIso l l').hom ▷ listObj l'' ≫ (mergeIso (l ++ l') l'').hom ≫
        eqToHom (congrArg listObj (List.append_assoc l l' l'')) =
      (α_ _ _ _).hom ≫ listObj l ◁ (mergeIso l' l'').hom ≫ (mergeIso l (l' ++ l'')).hom
  | [], l', l'' => by
    simp [mergeIso, listObj]
  | a :: l, l', l'' => by
    refine Eq.trans ?_ (whiskerLeft_assoc_step (letterObj a) (listObj l) (listObj l')
      (listObj l'') (listObj (l ++ l')) _ _ _ _ _ _ _ _ (mergeIso_assoc l l' l''))
    rw [← eqToHom_listObj_cons a (List.append_assoc l l' l'')]
    rfl

/-- Merging with the empty list on the right is the right unitor. -/
theorem mergeIso_nil : ∀ l : List (C × Bool),
    (mergeIso l []).hom ≫ eqToHom (congrArg listObj (List.append_nil l)) = (ρ_ (listObj l)).hom
  | [] => by
    simp [mergeIso, listObj, unitors_equal]
  | a :: l => by
    refine Eq.trans ?_ (whiskerLeft_unit_step (letterObj a) (listObj l) (listObj (l ++ [])) _ _
      (mergeIso_nil l))
    rw [← eqToHom_listObj_cons a (List.append_nil l)]
    rfl

instance : MonoidalCategoryStruct (SignedWord C) where
  tensorObj w w' := ⟨w.letters ++ w'.letters⟩
  whiskerLeft w _ _ f :=
    ⟨(mergeIso _ _).inv ≫ w.obj ◁ f.hom ≫ (mergeIso _ _).hom⟩
  whiskerRight f w :=
    ⟨(mergeIso _ _).inv ≫ f.hom ▷ w.obj ≫ (mergeIso _ _).hom⟩
  tensorHom f g :=
    ⟨(mergeIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (mergeIso _ _).hom⟩
  tensorUnit := ⟨[]⟩
  associator _ _ _ := eqToIso (SignedWord.ext (List.append_assoc _ _ _))
  leftUnitor _ := eqToIso (SignedWord.ext (List.nil_append _))
  rightUnitor _ := eqToIso (SignedWord.ext (List.append_nil _))

/-- The identification of the two bracketings of three merged lists. -/
theorem eqToHom_append_assoc (l l' l'' : List (C × Bool)) :
    eqToHom (congrArg listObj (List.append_assoc l l' l'')) =
      (((mergeIso (l ++ l') l'').symm ≪≫ ((mergeIso l l').symm ⊗ᵢ Iso.refl (listObj l''))) ≪≫
          α_ (listObj l) (listObj l') (listObj l'') ≪≫
          ((Iso.refl (listObj l) ⊗ᵢ mergeIso l' l'') ≪≫ mergeIso l (l' ++ l''))).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom, tensorHom_id,
    Category.assoc]
  rw [← mergeIso_assoc l l' l'']
  simp

/-- The identification of a list merged with the empty list with the list. -/
theorem eqToHom_append_nil (l : List (C × Bool)) :
    eqToHom (congrArg listObj (List.append_nil l)) =
      (((mergeIso l []).symm ≪≫ (Iso.refl (listObj l) ⊗ᵢ Iso.refl (𝟙_ C))) ≪≫
          ρ_ (listObj l)).hom := by
  have h : (Iso.refl (listObj l) ⊗ᵢ Iso.refl (𝟙_ C)).hom = 𝟙 _ := id_tensorHom_id _ _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  refine Eq.trans ?_ (congrArg ((mergeIso l []).inv ≫ ·)
    ((Category.id_comp _).symm.trans (congrArg (· ≫ (ρ_ (listObj l)).hom) h.symm)))
  rw [← mergeIso_nil l, Iso.inv_hom_id_assoc]

/-- The data which make the functor to the category monoidal. -/
def inducingData : Monoidal.InducingFunctorData (forget C) where
  μIso w w' := mergeIso w.letters w'.letters
  εIso := Iso.refl _
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq u v w :=
    (eqToHom_hom _).trans (eqToHom_append_assoc u.letters v.letters w.letters)
  leftUnitor_eq w := by
    exact (eqToHom_hom _).trans
      (by simp : 𝟙 w.obj = ((λ_ w.obj).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 w.obj)) ≫ (λ_ w.obj).hom)
  rightUnitor_eq w :=
    (eqToHom_hom _).trans (eqToHom_append_nil w.letters)

instance : MonoidalCategory (SignedWord C) :=
  Monoidal.induced (forget C) inducingData

instance : (forget C).Monoidal :=
  Monoidal.fromInducedMonoidal (forget C) inducingData

end SignedWord

end DouglasReutter
