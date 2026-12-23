/-
Tensor products of words of objects of a monoidal category, with coherent comparisons.
-/
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Tensor products of words

For a family `t : S → C` of objects of a monoidal category and a word `w` in the free monoid
on `S`, `BraidedDualizability.FreeTest.wordObj t w` is the tensor product of the letters of `w`.
The isomorphisms `wordIso t i j : wordObj t i ⊗ wordObj t j ≅ wordObj t (i + j)` are images of
morphisms of the free monoidal category, so the coherence theorem gives their associativity and
their unit laws.
-/

namespace BraidedDualizability.FreeTest

open CategoryTheory MonoidalCategory

universe v w u

variable {S : Type u}

/-- The bracketing `s₁ ⊗ (s₂ ⊗ (⋯ ⊗ 𝟙))` of a word in the free monoidal category. -/
def wordExpr : List S → FreeMonoidalCategory S
  | [] => 𝟙_ _
  | a :: l => FreeMonoidalCategory.of a ⊗ wordExpr l

/-- Concatenation of words is the tensor product of their bracketings. -/
def wordExprIso : ∀ l l' : List S, wordExpr l ⊗ wordExpr l' ≅ wordExpr (l ++ l')
  | [], l' => λ_ (wordExpr l')
  | a :: l, l' => α_ _ _ _ ≪≫ whiskerLeftIso (FreeMonoidalCategory.of a) (wordExprIso l l')

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] (t : S → C)

/-- The tensor product of the letters of a word. -/
def wordObj (i : FreeAddMonoid S) : C :=
  (FreeMonoidalCategory.project t).obj (wordExpr i.toList)

/-- The comparison of the tensor product of two words with their concatenation. -/
def wordIso (i j : FreeAddMonoid S) : wordObj t i ⊗ wordObj t j ≅ wordObj t (i + j) :=
  (FreeMonoidalCategory.project t).mapIso (wordExprIso i.toList j.toList)

/-- A word of one letter gives that letter. -/
def wordObjOfIso (s : S) : wordObj t (FreeAddMonoid.of s) ≅ t s :=
  ρ_ (t s)

/-- Parallel morphisms of the free monoidal category have the same image. -/
theorem project_map_eq {X Y : FreeMonoidalCategory S} (f g : X ⟶ Y) :
    (FreeMonoidalCategory.project t).map f = (FreeMonoidalCategory.project t).map g :=
  congrArg _ (Subsingleton.elim f g)

/-- The projection commutes with whiskering on the right. -/
theorem project_map_whiskerRight {X Y : FreeMonoidalCategory S} (f : X ⟶ Y)
    (Z : FreeMonoidalCategory S) :
    (FreeMonoidalCategory.project t).map (f ▷ Z) =
      (FreeMonoidalCategory.project t).map f ▷ (FreeMonoidalCategory.project t).obj Z := by
  induction f using Quotient.inductionOn
  rfl

/-- The projection commutes with whiskering on the left. -/
theorem project_map_whiskerLeft (Z : FreeMonoidalCategory S) {X Y : FreeMonoidalCategory S}
    (f : X ⟶ Y) :
    (FreeMonoidalCategory.project t).map (Z ◁ f) =
      (FreeMonoidalCategory.project t).obj Z ◁ (FreeMonoidalCategory.project t).map f := by
  induction f using Quotient.inductionOn
  rfl

/-- The comparisons of words are associative. -/
theorem wordIso_assoc (i j l : FreeAddMonoid S) :
    (wordIso t i j).hom ▷ wordObj t l ≫ (wordIso t (i + j) l).hom ≫
        eqToHom (congrArg (wordObj t) (add_assoc i j l)) =
      (α_ (wordObj t i) (wordObj t j) (wordObj t l)).hom ≫
        wordObj t i ◁ (wordIso t j l).hom ≫ (wordIso t i (j + l)).hom := by
  have h := project_map_eq t
    ((wordExprIso i.toList j.toList).hom ▷ wordExpr l.toList ≫
      (wordExprIso _ l.toList).hom ≫
        eqToHom (congrArg wordExpr (List.append_assoc i.toList j.toList l.toList)))
    ((α_ _ _ _).hom ≫ wordExpr i.toList ◁ (wordExprIso j.toList l.toList).hom ≫
      (wordExprIso i.toList _).hom)
  simp only [Functor.map_comp, eqToHom_map, project_map_whiskerRight,
    project_map_whiskerLeft] at h
  exact h

/-- The left unit law of the comparisons of words. -/
theorem wordIso_zero_left (i : FreeAddMonoid S) :
    (wordIso t 0 i).hom ≫ eqToHom (congrArg (wordObj t) (zero_add i)) =
      (λ_ (wordObj t i)).hom := by
  have h := project_map_eq t
    ((wordExprIso [] i.toList).hom ≫ eqToHom (congrArg wordExpr (List.nil_append i.toList)))
    (λ_ (wordExpr i.toList)).hom
  simp only [Functor.map_comp, eqToHom_map] at h
  exact h

/-- The right unit law of the comparisons of words. -/
theorem wordIso_zero_right (i : FreeAddMonoid S) :
    (wordIso t i 0).hom ≫ eqToHom (congrArg (wordObj t) (add_zero i)) =
      (ρ_ (wordObj t i)).hom := by
  have h := project_map_eq t
    ((wordExprIso i.toList []).hom ≫ eqToHom (congrArg wordExpr (List.append_nil i.toList)))
    (ρ_ (wordExpr i.toList)).hom
  simp only [Functor.map_comp, eqToHom_map] at h
  exact h

end BraidedDualizability.FreeTest
