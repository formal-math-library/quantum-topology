import Canon.Lemmas.Bicategory.GradedWords.Category
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The strict monoidal category of words of graded finite sets

The tensor product of two words is their concatenation, and the tensor product of two matrices
is their Kronecker product: a multi-index of a concatenation is a concatenation of multi-indices.
The concatenation of lists is associative and has the empty list as a unit, and the associator
and the unitors are the morphisms `eqToHom` of these equalities: the monoidal category is
strict.

## Main definitions

* `GradedWords.tensorHom`: the Kronecker product of two matrices.
* `GradedWords.instMonoidalCategoryWord`: the strict monoidal structure, which is additive and
  linear over `k`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace GradedWords

section Words

variable {G : Type u} {k : Type v}

/-- The concatenation of two words. -/
def Word.append (l l' : Word G k) : Word G k :=
  Word.of (l.letters ++ l'.letters)

/-- The empty word. -/
def Word.nil : Word G k :=
  Word.of []

/-- The letters of a concatenation of words are the letters of the first followed by those of the
second. -/
@[simp]
theorem Word.letters_append (l l' : Word G k) :
    (l.append l').letters = l.letters ++ l'.letters :=
  rfl

/-- The empty word has no letters. -/
@[simp]
theorem Word.letters_nil : (Word.nil : Word G k).letters = [] :=
  rfl

/-- The concatenation of words is associative. -/
theorem Word.append_assoc (l l' l'' : Word G k) :
    (l.append l').append l'' = l.append (l'.append l'') :=
  List.append_assoc _ _ _

/-- Concatenating the empty word on the left changes nothing. -/
theorem Word.nil_append (l : Word G k) : Word.nil.append l = l :=
  rfl

/-- Concatenating the empty word on the right changes nothing. -/
theorem Word.append_nil (l : Word G k) : l.append Word.nil = l :=
  List.append_nil _

end Words

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The Kronecker product of two matrices: its entry at the concatenations `x ++ y` and
`x' ++ y'` of multi-indices is the product of the entries at `x`, `x'` and at `y`, `y'`. -/
def tensorHom {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂') :
    l₁.append l₂ ⟶ l₁'.append l₂' where
  toFun u v := S.toFun (u.take l₁.letters.length) (v.take l₁'.letters.length) *
    T.toFun (u.drop l₁.letters.length) (v.drop l₁'.letters.length)
  supp u v h := by
    have h1 := S.supp _ _ (left_ne_zero_of_mul h)
    have h2 := T.supp _ _ (right_ne_zero_of_mul h)
    refine ⟨?_, ?_, ?_⟩
    · have := append_mem_Ix_append h1.1 h2.1
      rwa [List.take_append_drop] at this
    · have := append_mem_Ix_append h1.2.1 h2.2.1
      rwa [List.take_append_drop] at this
    · rw [← List.take_append_drop l₁.letters.length u, ← List.take_append_drop l₁'.letters.length v,
        deg_append, deg_append, h1.2.2, h2.2.2]

/-- The entry of the Kronecker product of two matrices at `u` and `v` is the product of the entry
of the first at the first parts of `u` and `v` with the entry of the second at the rests. -/
theorem tensorHom_toFun {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂')
    (u v : List (G × ℕ)) :
    (tensorHom S T).toFun u v = S.toFun (u.take l₁.letters.length) (v.take l₁'.letters.length) *
      T.toFun (u.drop l₁.letters.length) (v.drop l₁'.letters.length) :=
  rfl

/-- The entries of a Kronecker product at concatenations of multi-indices. -/
theorem tensorHom_toFun_append {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂')
    {x x' : List (G × ℕ)} (y y' : List (G × ℕ)) (hx : x.length = l₁.letters.length)
    (hx' : x'.length = l₁'.letters.length) :
    (tensorHom S T).toFun (x ++ y) (x' ++ y') = S.toFun x x' * T.toFun y y' := by
  rw [tensorHom_toFun, List.take_left' hx, List.take_left' hx', List.drop_left' hx,
    List.drop_left' hx']

/-- The Kronecker product of two identities is the identity of the concatenation. -/
theorem tensorHom_id_id (l₁ l₂ : Word G k) :
    tensorHom (𝟙 l₁) (𝟙 l₂) = 𝟙 (l₁.append l₂) := by
  apply hom_ext_valid
  intro u hu v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_Ix_append.1 hv
  rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx')]
  have hlen : x.length = x'.length :=
    (length_eq_of_mem_Ix hx).trans (length_eq_of_mem_Ix hx').symm
  simp only [id_toFun, hx, hy, and_true, Word.letters_append, append_mem_Ix_append hx hy,
    ← ite_and, mul_ite, mul_one, mul_zero]
  by_cases h : y = y' ∧ x = x'
  · rw [if_pos h, if_pos (by rw [h.1, h.2])]
  · rw [if_neg h, if_neg fun h' => h (List.append_inj h' hlen).symm]

/-- The Kronecker product takes composites to composites. -/
theorem tensorHom_comp {l₁ l₁' l₁'' l₂ l₂' l₂'' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂')
    (S' : l₁' ⟶ l₁'') (T' : l₂' ⟶ l₂'') :
    tensorHom S T ≫ tensorHom S' T' = tensorHom (S ≫ S') (T ≫ T') := by
  apply hom_ext_valid
  intro u hu v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_Ix_append.1 hv
  rw [comp_toFun, Word.letters_append, sum_Ix_append,
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx'),
    comp_toFun, comp_toFun, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix ha),
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix ha) (length_eq_of_mem_Ix hx')]
  ring

/-- The Kronecker product of the morphisms of two equalities of words is the morphism of the
equality of the concatenations. -/
theorem tensorHom_eqToHom {l₁ l₁' l₂ l₂' : Word G k} (h : l₁ = l₁') (h' : l₂ = l₂') :
    tensorHom (eqToHom h) (eqToHom h') = eqToHom (by rw [h, h']) := by
  subst h h'
  exact tensorHom_id_id _ _

/-- The Kronecker products `(S ⊗ T) ⊗ U` and `S ⊗ (T ⊗ U)` have the same matrix. -/
theorem tensorHom_assoc_toFun {l₁ l₁' l₂ l₂' l₃ l₃' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂')
    (U : l₃ ⟶ l₃') :
    (tensorHom (tensorHom S T) U).toFun = (tensorHom S (tensorHom T U)).toFun := by
  refine toFun_eq_of_valid _ _ (Word.append_assoc _ _ _) (Word.append_assoc _ _ _) ?_
  intro u hu v hv
  obtain ⟨xy, hxy, z, hz, rfl⟩ := mem_Ix_append.1 hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hxy
  obtain ⟨xy', hxy', z', hz', rfl⟩ := mem_Ix_append.1 hv
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_Ix_append.1 hxy'
  rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hxy) (length_eq_of_mem_Ix hxy'),
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx'),
    List.append_assoc, List.append_assoc,
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx'),
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hy) (length_eq_of_mem_Ix hy'), mul_assoc]

/-- The Kronecker product with the identity of the empty word on the left has the matrix of the
other factor. -/
theorem tensorHom_id_nil_toFun {l l' : Word G k} (S : l ⟶ l') :
    (tensorHom (𝟙 (Word.nil : Word G k)) S).toFun = S.toFun := by
  funext u v
  simp [tensorHom_toFun]

/-- The Kronecker product with the identity of the empty word on the right has the matrix of the
other factor. -/
theorem tensorHom_nil_id_toFun {l l' : Word G k} (S : l ⟶ l') :
    (tensorHom S (𝟙 (Word.nil : Word G k))).toFun = S.toFun := by
  refine toFun_eq_of_valid _ _ (Word.append_nil _) (Word.append_nil _) ?_
  intro u hu v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  obtain ⟨x', hx', y', hy', rfl⟩ := mem_Ix_append.1 hv
  rw [Word.letters_nil, mem_Ix_nil] at hy hy'
  subst hy hy'
  rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx')]
  simp

instance : MonoidalCategoryStruct (Word G k) where
  tensorObj := Word.append
  whiskerLeft l _ _ T := tensorHom (𝟙 l) T
  whiskerRight S l := tensorHom S (𝟙 l)
  tensorHom := tensorHom
  tensorUnit := Word.nil
  associator l l' l'' := eqToIso (Word.append_assoc l l' l'')
  leftUnitor l := eqToIso (Word.nil_append l)
  rightUnitor l := eqToIso (Word.append_nil l)

/-- The tensor product of two words is their concatenation. -/
theorem tensorObj_eq (l l' : Word G k) : l ⊗ l' = l.append l' :=
  rfl

/-- The unit object of the category of words is the empty word. -/
theorem tensorUnit_eq : 𝟙_ (Word G k) = Word.nil :=
  rfl

/-- The tensor product of two morphisms of words is the Kronecker product of their matrices. -/
theorem tensorHom_eq {l₁ l₁' l₂ l₂' : Word G k} (S : l₁ ⟶ l₁') (T : l₂ ⟶ l₂') :
    S ⊗ₘ T = tensorHom S T :=
  rfl

/-- Whiskering a morphism on the left by a word is the Kronecker product with the identity of the
word. -/
theorem whiskerLeft_eq (l : Word G k) {l₁ l₂ : Word G k} (T : l₁ ⟶ l₂) :
    l ◁ T = tensorHom (𝟙 l) T :=
  rfl

/-- Whiskering a morphism on the right by a word is the Kronecker product with the identity of the
word. -/
theorem whiskerRight_eq {l₁ l₂ : Word G k} (S : l₁ ⟶ l₂) (l : Word G k) :
    S ▷ l = tensorHom S (𝟙 l) :=
  rfl

/-- The associator of the category of words is the isomorphism of the associativity of
concatenation. -/
theorem associator_eq (l l' l'' : Word G k) :
    α_ l l' l'' = eqToIso (Word.append_assoc l l' l'') :=
  rfl

/-- The left unitor of the category of words is the isomorphism of the equality `nil ++ l = l`. -/
theorem leftUnitor_eq (l : Word G k) : λ_ l = eqToIso (Word.nil_append l) :=
  rfl

/-- The right unitor of the category of words is the isomorphism of the equality `l ++ nil = l`. -/
theorem rightUnitor_eq (l : Word G k) : ρ_ l = eqToIso (Word.append_nil l) :=
  rfl

/-- The associator of the category of words is the morphism of the associativity of concatenation.
-/
theorem associator_hom_eq (l l' l'' : Word G k) :
    (α_ l l' l'').hom = eqToHom (Word.append_assoc l l' l'') :=
  rfl

/-- The left unitor of the category of words is the morphism of the equality `nil ++ l = l`. -/
theorem leftUnitor_hom_eq (l : Word G k) : (λ_ l).hom = eqToHom (Word.nil_append l) :=
  rfl

/-- The right unitor of the category of words is the morphism of the equality `l ++ nil = l`. -/
theorem rightUnitor_hom_eq (l : Word G k) : (ρ_ l).hom = eqToHom (Word.append_nil l) :=
  rfl

/-- The strict monoidal category of words: the tensor product is the concatenation of words and
the Kronecker product of matrices, and the associator and the unitors are the morphisms of the
equalities of words. -/
instance instMonoidalCategoryWord : MonoidalCategory (Word G k) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp)
    (associator_naturality := fun S T U => hom_ext <| by
      rw [associator_hom_eq, associator_hom_eq, comp_eqToHom_toFun, eqToHom_comp_toFun]
      exact tensorHom_assoc_toFun S T U)
    (leftUnitor_naturality := fun S => hom_ext <| by
      rw [leftUnitor_hom_eq, leftUnitor_hom_eq, comp_eqToHom_toFun, eqToHom_comp_toFun]
      exact tensorHom_id_nil_toFun S)
    (rightUnitor_naturality := fun S => hom_ext <| by
      rw [rightUnitor_hom_eq, rightUnitor_hom_eq, comp_eqToHom_toFun, eqToHom_comp_toFun]
      exact tensorHom_nil_id_toFun S)
    (pentagon := fun W X Y Z => by
      rw [associator_hom_eq, associator_hom_eq, associator_hom_eq, associator_hom_eq,
        associator_hom_eq, ← eqToHom_refl Z rfl, ← eqToHom_refl W rfl]
      rw [tensorHom_eq, tensorHom_eq, tensorHom_eqToHom, tensorHom_eqToHom, eqToHom_trans,
        eqToHom_trans, eqToHom_trans])
    (triangle := fun X Y => by
      rw [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, ← eqToHom_refl X rfl,
        ← eqToHom_refl Y rfl]
      rw [tensorHom_eq, tensorHom_eq, tensorHom_eqToHom, tensorHom_eqToHom, eqToHom_trans])

instance : MonoidalPreadditive (Word G k) where
  whiskerLeft_zero := hom_ext <| by
    funext u v
    simp [whiskerLeft_eq, tensorHom_toFun]
  zero_whiskerRight := hom_ext <| by
    funext u v
    simp [whiskerRight_eq, tensorHom_toFun]
  whiskerLeft_add _ _ := hom_ext <| by
    funext u v
    simp only [whiskerLeft_eq, tensorHom_toFun, add_toFun, mul_add]
  add_whiskerRight _ _ := hom_ext <| by
    funext u v
    simp only [whiskerRight_eq, tensorHom_toFun, add_toFun, add_mul]

instance : MonoidalLinear k (Word G k) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext <| by
    funext u v
    simp only [whiskerLeft_eq, tensorHom_toFun, smul_toFun, mul_left_comm]
  smul_whiskerRight _ _ _ _ _ := hom_ext <| by
    funext u v
    simp only [whiskerRight_eq, tensorHom_toFun, smul_toFun, mul_assoc]

end GradedWords
