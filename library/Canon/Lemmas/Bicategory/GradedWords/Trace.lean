import Canon.Lemmas.Bicategory.GradedWords.Dual

/-!
# The trace of an endomorphism of a word

An endomorphism of a word of graded finite sets is a square matrix indexed by the multi-indices
of the word.  Its trace is the sum of its diagonal entries.  The composite of the coevaluation
of a word, of the endomorphism tensored with the identity of the dual word, and of the
evaluation is the trace, in both orders of the two words.

## Main definitions

* `GradedWords.Hom.trace`: the trace of an endomorphism of a word.

## Main results

* `GradedWords.trace_comp_comm`, `GradedWords.trace_tensorHom`: the trace of a composite does
  not depend on the order, and the trace of a Kronecker product is the product of the traces.
* `GradedWords.cup_dual_comp_whiskerLeft_comp_cap`,
  `GradedWords.cup_comp_whiskerRight_comp_cap_dual`: the two planar traces of an endomorphism
  are its trace.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace GradedWords

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

variable {l l' : Word G k}

/-- The trace of an endomorphism of a word: the sum of the diagonal entries of its matrix. -/
def Hom.trace (α : l ⟶ l) : k :=
  ∑ x ∈ Ix l.letters, α.toFun x x

/-- The trace of the identity of a word is the number of its multi-indices. -/
theorem trace_id (l : Word G k) : Hom.trace (𝟙 l) = ((Ix l.letters).card : k) := by
  rw [Hom.trace, Finset.sum_congr rfl fun x hx => by rw [id_toFun, if_pos ⟨rfl, hx⟩],
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The trace of the zero endomorphism is zero. -/
theorem trace_zero : Hom.trace (0 : l ⟶ l) = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- The trace of a sum of endomorphisms is the sum of the traces. -/
theorem trace_add (α β : l ⟶ l) : Hom.trace (α + β) = Hom.trace α + Hom.trace β := by
  simp only [Hom.trace, add_toFun, Finset.sum_add_distrib]

/-- The trace of a scalar multiple of an endomorphism is the scalar multiple of the trace. -/
theorem trace_smul (r : k) (α : l ⟶ l) : Hom.trace (r • α) = r * Hom.trace α := by
  simp only [Hom.trace, smul_toFun, Finset.mul_sum]

/-- The trace of a composite does not depend on the order of the two morphisms. -/
theorem trace_comp_comm (α : l ⟶ l') (β : l' ⟶ l) :
    Hom.trace (α ≫ β) = Hom.trace (β ≫ α) := by
  simp only [Hom.trace, comp_toFun]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The trace of an endomorphism of the empty word is its only entry. -/
theorem trace_nil (φ : (Word.nil : Word G k) ⟶ Word.nil) : Hom.trace φ = φ.toFun [] [] := by
  rw [Hom.trace, Word.letters_nil, sum_Ix_nil]

/-- An endomorphism of the empty word is the multiple of the identity by its only entry. -/
theorem eq_trace_smul_id (φ : (Word.nil : Word G k) ⟶ Word.nil) : φ = Hom.trace φ • 𝟙 _ := by
  apply hom_ext_valid
  intro x hx y hy
  rw [Word.letters_nil, mem_Ix_nil] at hx hy
  subst hx hy
  rw [smul_toFun, id_toFun, if_pos ⟨rfl, by rw [Word.letters_nil, mem_Ix_nil]⟩, mul_one,
    trace_nil]

/-- The trace of a Kronecker product is the product of the traces. -/
theorem trace_tensorHom {l₁ l₂ : Word G k} (α : l₁ ⟶ l₁) (β : l₂ ⟶ l₂) :
    Hom.trace (α ⊗ₘ β) = Hom.trace α * Hom.trace β := by
  rw [Hom.trace, tensorHom_eq]
  change ∑ x ∈ Ix (l₁.letters ++ l₂.letters), (tensorHom α β).toFun x x = _
  rw [sum_Ix_append, Hom.trace, Hom.trace, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => ?_
  rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx)]

/-- The trace of an endomorphism whiskered on the right by a word is its trace times the number of
multi-indices of the word. -/
theorem trace_whiskerRight (α : l ⟶ l) (m : Word G k) :
    Hom.trace (α ▷ m) = Hom.trace α * ((Ix m.letters).card : k) := by
  rw [← tensorHom_id, trace_tensorHom, trace_id]

/-- The trace of an endomorphism whiskered on the left by a word is the number of multi-indices of
the word times its trace. -/
theorem trace_whiskerLeft (m : Word G k) (α : l ⟶ l) :
    Hom.trace (m ◁ α) = ((Ix m.letters).card : k) * Hom.trace α := by
  rw [← id_tensorHom, trace_tensorHom, trace_id]

/-- The trace of an endomorphism whiskered with the empty word. -/
theorem trace_whiskerRight_nil (α : l ⟶ l) :
    Hom.trace (α ▷ (Word.nil : Word G k)) = Hom.trace α := by
  rw [trace_whiskerRight, Word.letters_nil]
  simp [Ix]

/-- The trace of an endomorphism whiskered with the empty word. -/
theorem trace_whiskerLeft_nil (α : l ⟶ l) :
    Hom.trace ((Word.nil : Word G k) ◁ α) = Hom.trace α := by
  rw [trace_whiskerLeft, Word.letters_nil]
  simp [Ix]

/-- The trace of an endomorphism carried along an equality of words. -/
theorem trace_eqToHom_comp {m : Word G k} (h : m = l) (α : l ⟶ l) :
    Hom.trace (eqToHom h ≫ α ≫ eqToHom h.symm) = Hom.trace α := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The planar trace of an endomorphism `α` of a word `l` formed with the dual word on the
left: the composite of the coevaluation of the dual word, of `α` whiskered with the dual word,
and of the evaluation of `l` has the trace of `α` as its entry. -/
theorem cup_dual_comp_whiskerLeft_comp_cap (l : Word G k) (α : l ⟶ l)
    (h : l.dual.append l.dual.dual = l.dual.append l) :
    (cup l.dual ≫ eqToHom h ≫ l.dual ◁ α ≫ cap l).toFun [] [] = Hom.trace α := by
  have h2 : ∀ y ∈ Ix l.dual.letters,
      (l.dual ◁ α ≫ cap l).toFun (y ++ dualIx y) [] = α.toFun (dualIx y) (dualIx y) := by
    intro y hy
    have hy' : dualIx y ∈ Ix l.letters := dualIx_mem_Ix_of_mem_dual hy
    rw [comp_toFun]
    change ∑ w ∈ Ix (l.dual.letters ++ l.letters), _ = _
    rw [sum_Ix_append, Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single (dualIx y)]
      · rw [whiskerLeft_eq,
          tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hy) (length_eq_of_mem_Ix hy),
          id_toFun, if_pos ⟨rfl, hy⟩, one_mul, cap_toFun_append hy hy',
          if_pos (dualIx_dualIx y).symm, Pi.single_eq_same, mul_one]
      · intro x hx hne
        rw [cap_toFun_append hy hx, if_neg fun h' => hne (by rw [h', dualIx_dualIx]),
          Pi.zero_apply, mul_zero]
      · intro h'
        exact absurd hy' h'
    · intro y' hy' hne
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [whiskerLeft_eq,
        tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hy) (length_eq_of_mem_Ix hy'),
        id_toFun, if_neg fun h' => hne h'.1.symm, zero_mul, zero_mul]
    · intro h'
      exact absurd hy h'
  rw [comp_toFun_eq_app, cup_toFun_nil, map_sum, Finset.sum_apply,
    Finset.sum_congr rfl fun y hy => by
      rw [app_single, eqToHom_comp_toFun, h2 y hy],
    sum_Ix_dual, Hom.trace]
  exact Finset.sum_congr rfl fun x _ => by rw [dualIx_dualIx]

/-- The planar trace of an endomorphism `α` of a word `l` formed with the dual word on the
right: the composite of the coevaluation of `l`, of `α` whiskered with the dual word, and of
the evaluation of the dual word has the trace of `α` as its entry. -/
theorem cup_comp_whiskerRight_comp_cap_dual (l : Word G k) (α : l ⟶ l)
    (h : l.append l.dual = l.dual.dual.append l.dual) :
    (cup l ≫ α ▷ l.dual ≫ eqToHom h ≫ cap l.dual).toFun [] [] = Hom.trace α := by
  have h2 : ∀ x ∈ Ix l.letters,
      (α ▷ l.dual ≫ eqToHom h ≫ cap l.dual).toFun (x ++ dualIx x) [] = α.toFun x x := by
    intro x hx
    have hx' : dualIx x ∈ Ix l.dual.letters := dualIx_mem_Ix_dual hx
    rw [comp_toFun]
    change ∑ w ∈ Ix (l.letters ++ l.dual.letters), _ = _
    rw [sum_Ix_append, Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (dualIx x)]
      · rw [whiskerRight_eq,
          tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx),
          id_toFun, if_pos ⟨rfl, hx'⟩, mul_one, eqToHom_comp_toFun,
          cap_toFun_append (l := l.dual) (by rwa [Word.dual_dual]) hx',
          if_pos (dualIx_dualIx x).symm, Pi.single_eq_same, mul_one]
      · intro y hy hne
        rw [whiskerRight_eq,
          tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx),
          id_toFun, if_neg fun h' => hne h'.1.symm, mul_zero, zero_mul]
      · intro h'
        exact absurd hx' h'
    · intro x' hx'' hne
      refine Finset.sum_eq_zero fun y hy => ?_
      by_cases hd : dualIx x = y
      · subst hd
        rw [eqToHom_comp_toFun,
          cap_toFun_append (l := l.dual) (by rwa [Word.dual_dual]) hx',
          if_neg fun h' => hne (by rw [h', dualIx_dualIx]), Pi.zero_apply, mul_zero]
      · rw [whiskerRight_eq,
          tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx) (length_eq_of_mem_Ix hx''),
          id_toFun, if_neg fun h' => hd h'.1, mul_zero, zero_mul]
    · intro h'
      exact absurd hx h'
  rw [comp_toFun_eq_app, cup_toFun_nil, map_sum, Finset.sum_apply, Hom.trace]
  exact Finset.sum_congr rfl fun x hx => by rw [app_single, h2 x hx]

end GradedWords
