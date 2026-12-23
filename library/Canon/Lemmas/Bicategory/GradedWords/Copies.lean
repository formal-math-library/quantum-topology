import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Copies of the 2-category of words, glued along a labelling

Let `φ : Q → R` be a function.  The elements of `Q` are the objects of a strict 2-category in
which a 1-morphism from `x` to `y` is a word of graded finite sets that is a zero object of the
category of words unless `φ x = φ y`; the 1-morphisms are composed by concatenation and the
2-morphisms are the matrices.  So the category of 1-morphisms from `x` to `y` is the category
of words when `φ x = φ y`, and all its objects are zero objects otherwise.

* For `Q` a point this is the 2-category of words with one object.
* For `φ` injective it is a disjoint union of copies of that 2-category, one for each element
  of `Q`; over the trivial group of degrees, where a word stands for a finite-dimensional vector
  space, this is the 2-category of 2-vector spaces graded by `Q`, without its direct sums of
  objects.
* For `φ` constant all its objects are equivalent.

## Main definitions

* `GradedWords.Copies G k φ`: the objects, with the structure of a strict 2-category whose
  categories of 1-morphisms are linear over `k`.
* `GradedWords.Copies.relabel`: a 1-morphism between two objects, read between two other ones.
-/

universe u v w w'

open CategoryTheory Limits MonoidalCategory

namespace GradedWords

/-- An object of the 2-category of copies of the 2-category of words along a function `φ` on
`Q`: an element of `Q`. -/
@[ext]
structure Copies (G : Type u) (k : Type v) {Q : Type w} {R : Type w'} (φ : Q → R) : Type w where
  /-- The element of `Q`. -/
  as : Q

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The concatenation of a zero word with a word is a zero word. -/
theorem isZero_append_left {V : Word G k} (W : Word G k) (h : IsZero V) :
    IsZero (V.append W) := by
  rw [IsZero.iff_id_eq_zero] at h
  change IsZero (V ⊗ W)
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id, h, MonoidalPreadditive.zero_tensor]

/-- The concatenation of a word with a zero word is a zero word. -/
theorem isZero_append_right (V : Word G k) {W : Word G k} (h : IsZero W) :
    IsZero (V.append W) := by
  rw [IsZero.iff_id_eq_zero] at h
  change IsZero (V ⊗ W)
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id, h, MonoidalPreadditive.tensor_zero]

namespace Copies

variable {Q : Type w} {R : Type w'} {φ : Q → R}

/-- A 1-morphism from `x` to `y`: a word, which is a zero object of the category of words
unless `φ x = φ y`. -/
@[ext]
structure Hom₁ (x y : Copies G k φ) : Type u where
  /-- The word. -/
  obj : Word G k
  /-- The word is zero unless the two objects have the same label. -/
  isZero : φ x.as ≠ φ y.as → IsZero obj

/-- The 2-morphisms are the matrices between the words. -/
instance (x y : Copies G k φ) : Category (Hom₁ x y) where
  Hom V W := V.obj ⟶ W.obj
  id V := 𝟙 V.obj
  comp f g := f ≫ g

/-- An isomorphism of words is an isomorphism of 1-morphisms. -/
abbrev isoMk {x y : Copies G k φ} {V W : Hom₁ x y} (e : V.obj ≅ W.obj) : V ≅ W :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

/-- The identity 1-morphism: the empty word. -/
abbrev id₁ (x : Copies G k φ) : Hom₁ x x :=
  ⟨Word.nil, fun h => absurd rfl h⟩

/-- The composite of two 1-morphisms: the concatenation of the words. -/
abbrev comp₁ {x y z : Copies G k φ} (V : Hom₁ x y) (W : Hom₁ y z) : Hom₁ x z :=
  ⟨V.obj.append W.obj, fun h => by
    by_cases h₁ : φ x.as = φ y.as
    · exact isZero_append_right _ (W.isZero fun h₂ => h (h₁.trans h₂))
    · exact isZero_append_left _ (V.isZero h₁)⟩

/-- Whiskering on the left: the Kronecker product with the identity matrix of a word. -/
abbrev whiskerLeft₁ {x y z : Copies G k φ} (V : Hom₁ x y) {W W' : Hom₁ y z} (f : W ⟶ W') :
    comp₁ V W ⟶ comp₁ V W' :=
  V.obj ◁ (show W.obj ⟶ W'.obj from f)

/-- Whiskering on the right: the Kronecker product with the identity matrix of a word. -/
abbrev whiskerRight₁ {x y z : Copies G k φ} {V V' : Hom₁ x y} (f : V ⟶ V') (W : Hom₁ y z) :
    comp₁ V W ⟶ comp₁ V' W :=
  (show V.obj ⟶ V'.obj from f) ▷ W.obj

/-- The associator: the isomorphism of the associativity of concatenation. -/
abbrev associator₁ {x y z t : Copies G k φ} (V : Hom₁ x y) (W : Hom₁ y z) (U : Hom₁ z t) :
    comp₁ (comp₁ V W) U ≅ comp₁ V (comp₁ W U) :=
  isoMk (α_ V.obj W.obj U.obj)

/-- The left unitor. -/
abbrev leftUnitor₁ {x y : Copies G k φ} (V : Hom₁ x y) : comp₁ (id₁ x) V ≅ V :=
  isoMk (λ_ V.obj)

/-- The right unitor. -/
abbrev rightUnitor₁ {x y : Copies G k φ} (V : Hom₁ x y) : comp₁ V (id₁ y) ≅ V :=
  isoMk (ρ_ V.obj)

/-- The strict 2-category of copies of the 2-category of words. -/
instance instBicategory : Bicategory (Copies G k φ) where
  Hom x y := Hom₁ x y
  id x := id₁ x
  comp V W := comp₁ V W
  whiskerLeft V _ _ f := whiskerLeft₁ V f
  whiskerRight f W := whiskerRight₁ f W
  associator V W U := associator₁ V W U
  leftUnitor V := leftUnitor₁ V
  rightUnitor V := rightUnitor₁ V
  whiskerLeft_id f g := MonoidalCategory.whiskerLeft_id (C := Word G k) f.obj g.obj
  whiskerLeft_comp f _ _ _ η θ := MonoidalCategory.whiskerLeft_comp (C := Word G k) f.obj η θ
  id_whiskerLeft η := MonoidalCategory.id_whiskerLeft (C := Word G k) η
  comp_whiskerLeft f g h h' η :=
    MonoidalCategory.tensor_whiskerLeft (C := Word G k) f.obj g.obj (Z := h.obj) (Z' := h'.obj) η
  id_whiskerRight f g := MonoidalCategory.id_whiskerRight (C := Word G k) f.obj g.obj
  comp_whiskerRight η θ i := MonoidalCategory.comp_whiskerRight (C := Word G k) η θ i.obj
  whiskerRight_id η := MonoidalCategory.whiskerRight_id (C := Word G k) η
  whiskerRight_comp {_ _ _ _ f f'} η g h :=
    MonoidalCategory.whiskerRight_tensor (C := Word G k) (X := f.obj) (X' := f'.obj) η g.obj
      h.obj
  whisker_assoc f g g' η h :=
    MonoidalCategory.whisker_assoc (C := Word G k) f.obj (Y := g.obj) (Y' := g'.obj) η h.obj
  whisker_exchange η θ := MonoidalCategory.whisker_exchange (C := Word G k) η θ
  pentagon f g h i := MonoidalCategory.pentagon (C := Word G k) f.obj g.obj h.obj i.obj
  triangle f g := MonoidalCategory.triangle (C := Word G k) f.obj g.obj

/-- The word of an identity 1-morphism is the empty word. -/
@[simp]
theorem id_obj (x : Copies G k φ) : (𝟙 x : x ⟶ x).obj = Word.nil :=
  rfl

/-- The word of a composite of 1-morphisms is the concatenation of the words. -/
@[simp]
theorem comp_obj {x y z : Copies G k φ} (V : x ⟶ y) (W : y ⟶ z) :
    (V ≫ W).obj = V.obj.append W.obj :=
  rfl

/-- The word of the 1-morphism of an equality of objects is the empty word. -/
@[simp]
theorem eqToHom_obj {x y : Copies G k φ} (h : x = y) : (eqToHom h : x ⟶ y).obj = Word.nil := by
  subst h
  rfl

/-- The 2-morphism of an equality of 1-morphisms is the morphism of the equality of their
words. -/
theorem eqToHom_eq {x y : Copies G k φ} {V W : x ⟶ y} (h : V = W) :
    (eqToHom h : V ⟶ W) = (eqToHom (congrArg Hom₁.obj h) : V.obj ⟶ W.obj) := by
  subst h
  rfl

/-- Whiskering a 2-morphism on the left by a 1-morphism is the Kronecker product with the
identity of its word. -/
theorem whiskerLeft_eq {x y z : Copies G k φ} (V : x ⟶ y) {W W' : y ⟶ z} (f : W ⟶ W') :
    Bicategory.whiskerLeft V f = tensorHom (𝟙 V.obj) f :=
  rfl

/-- Whiskering a 2-morphism on the right by a 1-morphism is the Kronecker product with the
identity of its word. -/
theorem whiskerRight_eq {x y z : Copies G k φ} {V V' : x ⟶ y} (f : V ⟶ V') (W : y ⟶ z) :
    Bicategory.whiskerRight f W = tensorHom f (𝟙 W.obj) :=
  rfl

instance : Bicategory.Strict (Copies G k φ) where
  id_comp f := Hom₁.ext (Word.nil_append f.obj)
  comp_id f := Hom₁.ext (Word.append_nil f.obj)
  assoc f g h := Hom₁.ext (Word.append_assoc f.obj g.obj h.obj)
  leftUnitor_eqToIso f := by
    ext
    rw [eqToIso.hom, eqToHom_eq]
    rfl
  rightUnitor_eqToIso f := by
    ext
    rw [eqToIso.hom, eqToHom_eq]
    rfl
  associator_eqToIso f g h := by
    ext
    rw [eqToIso.hom, eqToHom_eq]
    rfl

/-- The 2-morphisms between two 1-morphisms are the matrices, so the categories of 1-morphisms
are preadditive. -/
instance instPreadditive (x y : Copies G k φ) : Preadditive (x ⟶ y) where
  homGroup V W := inferInstanceAs (AddCommGroup (V.obj ⟶ W.obj))
  add_comp _ _ _ f g h := Preadditive.add_comp (C := Word G k) _ _ _ f g h
  comp_add _ _ _ f g h := Preadditive.comp_add (C := Word G k) _ _ _ f g h

/-- The categories of 1-morphisms are linear over `k`. -/
instance instLinear (x y : Copies G k φ) : Linear k (x ⟶ y) where
  homModule V W := inferInstanceAs (Module k (V.obj ⟶ W.obj))
  smul_comp _ _ _ c f g := Linear.smul_comp (C := Word G k) _ _ _ c f g
  comp_smul _ _ _ f c g := Linear.comp_smul (C := Word G k) _ _ _ f c g

/-- A 1-morphism from `x` to `y`, read as a 1-morphism from `x'` to `y'`, where `x'` and `y'`
have the same label whenever `x` and `y` do: the same word, and the same matrices. -/
abbrev relabel {x y x' y' : Copies G k φ} (h : φ x.as = φ y.as → φ x'.as = φ y'.as) :
    (x ⟶ y) ⥤ (x' ⟶ y') where
  obj V := ⟨V.obj, fun hn => V.isZero fun h' => hn (h h')⟩
  map f := f

/-- Reading a 1-morphism between the same two objects is the identity. -/
theorem relabel_heq_id {x y x' y' : Copies G k φ}
    (h : φ x.as = φ y.as → φ x'.as = φ y'.as) (hx : x' = x) (hy : y' = y) :
    HEq (relabel (G := G) (k := k) h) (𝟭 (x ⟶ y)) := by
  subst hx hy
  rfl

/-- Reading a 1-morphism between two pairs of equal objects gives the same functor. -/
theorem relabel_heq {x y x' y' x'' y'' : Copies G k φ}
    (h : φ x.as = φ y.as → φ x'.as = φ y'.as) (h' : φ x.as = φ y.as → φ x''.as = φ y''.as)
    (hx : x' = x'') (hy : y' = y'') :
    HEq (relabel (G := G) (k := k) h) (relabel (G := G) (k := k) h') := by
  subst hx hy
  rfl

/-- Two 2-morphisms between pairs of equal objects are equal when their 1-morphisms have the
same words and their matrices agree. -/
theorem hom₂_heq {x y x' y' : Copies G k φ} {V W : x ⟶ y} {V' W' : x' ⟶ y'} (f : V ⟶ W)
    (f' : V' ⟶ W') (hx : x = x') (hy : y = y') (hV : V.obj = V'.obj) (hW : W.obj = W'.obj)
    (hf : f.toFun = f'.toFun) : HEq f f' := by
  subst hx hy
  obtain rfl : V = V' := Hom₁.ext hV
  obtain rfl : W = W' := Hom₁.ext hW
  exact heq_of_eq (hom_ext hf)

end Copies

end GradedWords
