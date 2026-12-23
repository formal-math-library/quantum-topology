import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Canon.Lemmas.Bicategory.GradedWords.Deloop

/-!
# The semistrict monoidal 2-category of words of graded finite sets

A bicharacter makes the strict 2-category of words of graded finite sets a semistrict monoidal
2-category: the tensor product with the object is the identity 2-functor and the interchange
2-isomorphism of two words is their braiding.

## Main definitions

* `GradedWords.semistrict c`: the semistrict monoidal structure for a bicharacter `c`.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

variable (c : Bichar G k)

/-- The semistrict monoidal structure of the 2-category of words for the bicharacter `c`: the
tensor product with the object is the identity, and the interchange 2-isomorphism of the
1-morphisms `f` and `g`, from `g ≫ f` to `f ≫ g`, is the braiding of the words `g` and `f`. -/
def semistrict : SemistrictMonoidal (Deloop G k) where
  tensorObj _ _ := MonoidalSingleObj.star _
  tensorUnit := MonoidalSingleObj.star _
  tensorLeft _ {_ _} := 𝟭 _
  tensorRight _ {_ _} := 𝟭 _
  tensorLeft_id _ _ := rfl
  tensorLeft_comp := by
    intros
    rfl
  tensorLeft_whiskerLeft := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorLeft_whiskerRight := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorRight_id _ _ := rfl
  tensorRight_comp := by
    intros
    rfl
  tensorRight_whiskerLeft := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorRight_whiskerRight := by
    intros
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  tensorObj_assoc _ _ _ := rfl
  tensorLeft_unit _ _ := HEq.rfl
  tensorRight_unit _ _ := HEq.rfl
  tensorLeft_tensorLeft _ _ _ _ := HEq.rfl
  tensorRight_tensorRight _ _ _ _ := HEq.rfl
  tensorLeft_tensorRight _ _ _ _ := HEq.rfl
  interchange f g := swapIso c g f
  interchange_id_left := by
    intro A X X' g
    apply hom_ext
    rw [eqToHom_toFun]
    exact swap_nil_right_toFun c g
  interchange_id_right := by
    intro A A' f X
    apply hom_ext
    rw [eqToHom_toFun]
    exact swap_nil_left_toFun c f
  interchange_comp_left := by
    intro A A' A'' X X' f f' g
    exact swap_append_right c g f f' rfl (Word.append_assoc g f f').symm
      (Word.append_assoc f g f') (Word.append_assoc f f' g).symm rfl
  interchange_comp_right := by
    intro A A' X X' X'' f g g'
    exact swap_append_left c g g' f rfl (Word.append_assoc g g' f)
      (Word.append_assoc g f g').symm (Word.append_assoc f g g') rfl
  interchange_naturality_left := by
    intro A A' X X' f f' α g
    exact swap_naturality_right c g α
  interchange_naturality_right := by
    intro A A' X X' f g g' β
    exact swap_naturality_left c β f
  interchange_tensorLeft := by
    intros
    exact HEq.rfl
  interchange_tensorRight_tensorLeft := by
    intros
    exact HEq.rfl
  interchange_tensorRight := by
    intros
    exact HEq.rfl

end GradedWords
