import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.GradedWords.Copies

/-!
# The semistrict monoidal 2-category of copies of the 2-category of words

Let `φ : Q →* R` be a homomorphism of monoids and `b` a bicharacter of the group of degrees.
The 2-category of copies of the 2-category of words along `φ` is a semistrict monoidal
2-category: the tensor product of two objects is their product in `Q`, a 1-morphism or a
2-morphism tensored with an object keeps its word or its matrix, and the interchange
2-isomorphism of two 1-morphisms is the braiding of their words for `b`.

## Main definitions

* `GradedWords.Copies.semistrict φ b`: the semistrict monoidal structure.
-/

universe u v w w'

open CategoryTheory Bicategory

namespace GradedWords.Copies

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  {Q : Type w} {R : Type w'} [Monoid Q] [MulOneClass R] (φ : Q →* R) (b : Bichar G k)

include φ in
/-- A homomorphism of monoids that identifies two elements identifies their left multiples. -/
theorem map_mul_left_eq (a : Q) {x y : Q} (h : φ x = φ y) : φ (a * x) = φ (a * y) := by
  rw [map_mul, map_mul, h]

include φ in
/-- A homomorphism of monoids that identifies two elements identifies their right multiples. -/
theorem map_mul_right_eq (a : Q) {x y : Q} (h : φ x = φ y) : φ (x * a) = φ (y * a) := by
  rw [map_mul, map_mul, h]

/-- The semistrict monoidal structure of the 2-category of copies of the 2-category of words
along a homomorphism `φ` of monoids, for the bicharacter `b`: objects are multiplied in `Q`,
tensoring with an object keeps the word of a 1-morphism and the matrix of a 2-morphism, and
the interchange 2-isomorphism of the 1-morphisms `f` and `g` is the braiding of the words of
`g` and `f`. -/
def semistrict : SemistrictMonoidal (Copies G k φ) where
  tensorObj x y := ⟨x.as * y.as⟩
  tensorUnit := ⟨1⟩
  tensorLeft A {_ _} := relabel (map_mul_left_eq φ A.as)
  tensorRight A {_ _} := relabel (map_mul_right_eq φ A.as)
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
  tensorObj_unit_left A := Copies.ext (one_mul A.as)
  tensorObj_unit_right A := Copies.ext (mul_one A.as)
  tensorObj_assoc A X Y := Copies.ext (mul_assoc A.as X.as Y.as)
  tensorLeft_unit X Y :=
    relabel_heq_id (map_mul_left_eq φ 1) (Copies.ext (one_mul X.as)) (Copies.ext (one_mul Y.as))
  tensorRight_unit X Y :=
    relabel_heq_id (map_mul_right_eq φ 1) (Copies.ext (mul_one X.as)) (Copies.ext (mul_one Y.as))
  tensorLeft_tensorLeft A A' X Y :=
    relabel_heq (fun h => map_mul_left_eq φ A.as (map_mul_left_eq φ A'.as h))
      (map_mul_left_eq φ (A.as * A'.as)) (Copies.ext (mul_assoc A.as A'.as X.as).symm)
      (Copies.ext (mul_assoc A.as A'.as Y.as).symm)
  tensorRight_tensorRight A A' X Y :=
    relabel_heq (fun h => map_mul_right_eq φ A'.as (map_mul_right_eq φ A.as h))
      (map_mul_right_eq φ (A.as * A'.as)) (Copies.ext (mul_assoc X.as A.as A'.as))
      (Copies.ext (mul_assoc Y.as A.as A'.as))
  tensorLeft_tensorRight A A' X Y :=
    relabel_heq (fun h => map_mul_left_eq φ A.as (map_mul_right_eq φ A'.as h))
      (fun h => map_mul_right_eq φ A'.as (map_mul_left_eq φ A.as h))
      (Copies.ext (mul_assoc A.as X.as A'.as).symm) (Copies.ext (mul_assoc A.as Y.as A'.as).symm)
  interchange f g := isoMk (swapIso b g.obj f.obj)
  interchange_id_left := by
    intro A X X' g
    rw [eqToHom_eq]
    apply hom_ext
    rw [eqToHom_toFun]
    exact swap_nil_right_toFun b g.obj
  interchange_id_right := by
    intro A A' f X
    rw [eqToHom_eq]
    apply hom_ext
    rw [eqToHom_toFun]
    exact swap_nil_left_toFun b f.obj
  interchange_comp_left := by
    intro A A' A'' X X' f f' g
    rw [eqToHom_eq, eqToHom_eq]
    exact swap_append_right b g.obj f.obj f'.obj rfl (Word.append_assoc g.obj f.obj f'.obj).symm
      (Word.append_assoc f.obj g.obj f'.obj) (Word.append_assoc f.obj f'.obj g.obj).symm rfl
  interchange_comp_right := by
    intro A A' X X' X'' f g g'
    rw [eqToHom_eq, eqToHom_eq]
    exact swap_append_left b g.obj g'.obj f.obj rfl (Word.append_assoc g.obj g'.obj f.obj)
      (Word.append_assoc g.obj f.obj g'.obj).symm (Word.append_assoc f.obj g.obj g'.obj) rfl
  interchange_naturality_left := by
    intro A A' X X' f f' α g
    exact swap_naturality_right b g.obj α
  interchange_naturality_right := by
    intro A A' X X' f g g' β
    exact swap_naturality_left b β f.obj
  interchange_tensorLeft A {X X' Y Y'} g h :=
    hom₂_heq _ _ (Copies.ext (mul_assoc A.as X.as Y.as)) (Copies.ext (mul_assoc A.as X'.as Y'.as))
      rfl rfl rfl
  interchange_tensorRight_tensorLeft X {A A' Y Y'} f h :=
    hom₂_heq _ _ (Copies.ext (mul_assoc A.as X.as Y.as)) (Copies.ext (mul_assoc A'.as X.as Y'.as))
      rfl rfl rfl
  interchange_tensorRight C {A A' X X'} f g :=
    hom₂_heq _ _ (Copies.ext (mul_assoc A.as X.as C.as).symm)
      (Copies.ext (mul_assoc A'.as X'.as C.as).symm) rfl rfl rfl

end GradedWords.Copies
