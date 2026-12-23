import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Basic

/-!
# The semistrict monoidal 2-category of words with two Pauli involutions

The tensor product of two objects is their sum, a 1-morphism tensored with an object keeps its
word and its involutions, a 2-morphism keeps its matrix, and the interchange 2-isomorphism of two
1-morphisms is the braiding of their words for a bicharacter, which is natural and so commutes
with the involutions.

## Main definitions

* `GradedWords.Pauli.semistrict b`: the semistrict monoidal structure.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords.Pauli

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- A 1-morphism read between two other objects with the same difference: the same word, the same
involutions and the same matrices. -/
abbrev relabel {x y x' y' : Pauli G k} (h : y'.as - x'.as = y.as - x.as) :
    (x ⟶ y) ⥤ (x' ⟶ y') where
  obj V := ⟨V.X, V.fst, V.snd, V.fst_sq, V.snd_sq, by rw [h]; exact V.comm⟩
  map {V W} f := ⟨(show InvolutionPair.Hom V W from f).hom,
    (show InvolutionPair.Hom V W from f).fst_comm, (show InvolutionPair.Hom V W from f).snd_comm⟩

/-- Reading a 1-morphism between the same two objects is the identity. -/
theorem relabel_heq_id {x y x' y' : Pauli G k} (h : y'.as - x'.as = y.as - x.as)
    (hx : x' = x) (hy : y' = y) : HEq (relabel h) (𝟭 (x ⟶ y)) := by
  subst hx hy
  rfl

/-- Reading a 1-morphism between two pairs of equal objects gives the same functor. -/
theorem relabel_heq {x y x' y' x'' y'' : Pauli G k} (h : y'.as - x'.as = y.as - x.as)
    (h' : y''.as - x''.as = y.as - x.as) (hx : x' = x'') (hy : y' = y'') :
    HEq (relabel h) (relabel h') := by
  subst hx hy
  rfl

/-- Two 2-morphisms between pairs of equal objects are equal when their 1-morphisms have the
same data and their matrices agree. -/
theorem hom₂_heq {x y x' y' : Pauli G k} {V W : x ⟶ y} {V' W' : x' ⟶ y'} (f : V ⟶ W)
    (f' : V' ⟶ W') (hx : x = x') (hy : y = y') (hV : data V = data V') (hW : data W = data W')
    (hf : mat f = mat f') : HEq f f' := by
  subst hx hy
  obtain rfl : V = V' := hom₁_ext hV
  obtain rfl : W = W' := hom₁_ext hW
  exact heq_of_eq (hom₂_ext hf)

variable (b : Bichar G k)

/-- The braiding commutes with the Kronecker products of two morphisms. -/
theorem swap_tensorHom {l l' : Word G k} (S : l ⟶ l) (T : l' ⟶ l') :
    tensorHom T S ≫ swap b l' l = swap b l' l ≫ tensorHom S T := by
  have h1 : tensorHom T S = tensorHom T (𝟙 l) ≫ tensorHom (𝟙 l') S := by
    rw [tensorHom_comp, Category.comp_id, Category.id_comp]
  have h2 : tensorHom S T = tensorHom (𝟙 l) T ≫ tensorHom S (𝟙 l') := by
    rw [tensorHom_comp, Category.comp_id, Category.id_comp]
  rw [h1, h2, Category.assoc, swap_naturality_right, ← Category.assoc, swap_naturality_left,
    Category.assoc]

/-- The semistrict monoidal structure: objects are added, tensoring with an object keeps the
data of a 1-morphism and the matrix of a 2-morphism, and the interchange 2-isomorphism of the
1-morphisms `f` and `g` is the braiding of the words of `g` and `f`. -/
def semistrict : SemistrictMonoidal (Pauli G k) where
  tensorObj x y := ⟨x.as + y.as⟩
  tensorUnit := ⟨0⟩
  tensorLeft A {_ _} := relabel (add_sub_add_left_eq_sub _ _ A.as)
  tensorRight A {_ _} := relabel (add_sub_add_right_eq_sub _ _ A.as)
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
  tensorObj_unit_left A := Pauli.ext (zero_add A.as)
  tensorObj_unit_right A := Pauli.ext (add_zero A.as)
  tensorObj_assoc A X Y := Pauli.ext (add_assoc A.as X.as Y.as)
  tensorLeft_unit X Y :=
    relabel_heq_id _ (Pauli.ext (zero_add X.as)) (Pauli.ext (zero_add Y.as))
  tensorRight_unit X Y :=
    relabel_heq_id _ (Pauli.ext (add_zero X.as)) (Pauli.ext (add_zero Y.as))
  tensorLeft_tensorLeft A A' X Y :=
    relabel_heq (x := X) (y := Y) (x' := ⟨A.as + (A'.as + X.as)⟩) (y' := ⟨A.as + (A'.as + Y.as)⟩)
      (by simp) (add_sub_add_left_eq_sub _ _ _) (Pauli.ext (add_assoc A.as A'.as X.as).symm)
      (Pauli.ext (add_assoc A.as A'.as Y.as).symm)
  tensorRight_tensorRight A A' X Y :=
    relabel_heq (x := X) (y := Y) (x' := ⟨X.as + A.as + A'.as⟩) (y' := ⟨Y.as + A.as + A'.as⟩)
      (by simp) (add_sub_add_right_eq_sub _ _ _) (Pauli.ext (add_assoc X.as A.as A'.as))
      (Pauli.ext (add_assoc Y.as A.as A'.as))
  tensorLeft_tensorRight A A' X Y :=
    relabel_heq (x := X) (y := Y) (x' := ⟨A.as + (X.as + A'.as)⟩) (y' := ⟨A.as + (Y.as + A'.as)⟩)
      (x'' := ⟨A.as + X.as + A'.as⟩) (y'' := ⟨A.as + Y.as + A'.as⟩) (by simp) (by simp)
      (Pauli.ext (add_assoc A.as X.as A'.as).symm) (Pauli.ext (add_assoc A.as Y.as A'.as).symm)
  interchange f g := InvolutionPair.isoMk (swapIso b g.X f.X) (swap_tensorHom b f.fst g.fst)
    (swap_tensorHom b f.snd g.snd)
  interchange_id_left := by
    intro A X X' g
    apply hom₂_ext
    rw [mat_eqToHom]
    exact swap_nil_right_toFun b g.X
  interchange_id_right := by
    intro A A' f X
    apply hom₂_ext
    rw [mat_eqToHom]
    exact swap_nil_left_toFun b f.X
  interchange_comp_left := by
    intro A A' A'' X X' f f' g
    apply InvolutionPair.hom_ext
    exact swap_append_right b g.X f.X f'.X rfl (Word.append_assoc g.X f.X f'.X).symm
      (Word.append_assoc f.X g.X f'.X) (Word.append_assoc f.X f'.X g.X).symm rfl
  interchange_comp_right := by
    intro A A' X X' X'' f g g'
    apply InvolutionPair.hom_ext
    exact swap_append_left b g.X g'.X f.X rfl (Word.append_assoc g.X g'.X f.X)
      (Word.append_assoc g.X f.X g'.X).symm (Word.append_assoc f.X g.X g'.X) rfl
  interchange_naturality_left := by
    intro A A' X X' f f' α g
    exact InvolutionPair.hom_ext (swap_naturality_right b g.X (InvolutionPair.Hom.hom α))
  interchange_naturality_right := by
    intro A A' X X' f g g' β
    exact InvolutionPair.hom_ext (swap_naturality_left b (InvolutionPair.Hom.hom β) f.X)
  interchange_tensorLeft A {X X' Y Y'} g h :=
    hom₂_heq _ _ (Pauli.ext (add_assoc A.as X.as Y.as)) (Pauli.ext (add_assoc A.as X'.as Y'.as))
      rfl rfl rfl
  interchange_tensorRight_tensorLeft X {A A' Y Y'} f h :=
    hom₂_heq _ _ (Pauli.ext (add_assoc A.as X.as Y.as)) (Pauli.ext (add_assoc A'.as X.as Y'.as))
      rfl rfl rfl
  interchange_tensorRight C {A A' X X'} f g :=
    hom₂_heq _ _ (Pauli.ext (add_assoc A.as X.as C.as).symm)
      (Pauli.ext (add_assoc A'.as X'.as C.as).symm) rfl rfl rfl

variable {x y : Pauli G k}

/-- Tensoring with an object on the left keeps the data of a 1-morphism. -/
theorem data_tensorLeft (A : Pauli G k) (V : x ⟶ y) :
    data (((semistrict b).tensorLeft A).obj V) = data V :=
  rfl

/-- Tensoring with an object on the right keeps the data of a 1-morphism. -/
theorem data_tensorRight (A : Pauli G k) (V : x ⟶ y) :
    data (((semistrict b).tensorRight A).obj V) = data V :=
  rfl

/-- Tensoring with an object on the left keeps the letters of a 1-morphism. -/
theorem letters_tensorLeft (A : Pauli G k) (V : x ⟶ y) :
    letters (((semistrict b).tensorLeft A).obj V) = letters V :=
  rfl

/-- Tensoring with an object on the right keeps the letters of a 1-morphism. -/
theorem letters_tensorRight (A : Pauli G k) (V : x ⟶ y) :
    letters (((semistrict b).tensorRight A).obj V) = letters V :=
  rfl

/-- Tensoring with an object on the left keeps the matrix of a 2-morphism. -/
theorem mat_tensorLeft (A : Pauli G k) {V W : x ⟶ y} (α : V ⟶ W) :
    mat (((semistrict b).tensorLeft A).map α) = mat α :=
  rfl

/-- Tensoring with an object on the right keeps the matrix of a 2-morphism. -/
theorem mat_tensorRight (A : Pauli G k) {V W : x ⟶ y} (α : V ⟶ W) :
    mat (((semistrict b).tensorRight A).map α) = mat α :=
  rfl

/-- The matrix of the interchange 2-isomorphism is that of the braiding. -/
theorem mat_interchange_hom {A A' X X' : Pauli G k} (f : A ⟶ A') (g : X ⟶ X') :
    mat ((semistrict b).interchange f g).hom = swapMat b (letters g) (letters f) :=
  rfl

/-- The matrix of the inverse of the interchange 2-isomorphism. -/
theorem mat_interchange_inv {A A' X X' : Pauli G k} (f : A ⟶ A') (g : X ⟶ X') :
    mat ((semistrict b).interchange f g).inv = swapInvMat b (letters g) (letters f) :=
  rfl

end GradedWords.Pauli
