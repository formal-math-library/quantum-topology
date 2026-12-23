import Canon.DouglasReutter.Pentagon
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.Simple

/-!
# The pentagonator endomorphisms of the 2-category of words

In the semistrict monoidal 2-category of words of graded finite sets, for a bicharacter `c`,
the matrix of the pentagonator endomorphism of ten words is a sum over the multi-indices of the
words of products of the entries of its five 2-morphisms and of a value of `c`, which comes
from the interchanger.  For words with exactly one multi-index each it has one entry.

## Main results

* `GradedWords.toFun_pentagonPos`, `GradedWords.toFun_pentagonNeg`: the rows of the
  pentagonator endomorphisms.
* `GradedWords.toFun_pentagonPos_of_Ix_eq_singleton`,
  `GradedWords.toFun_pentagonNeg_of_Ix_eq_singleton`: the entry for words with one multi-index.
* `GradedWords.endUnitEquiv_backTrace_pentagonPos`,
  `GradedWords.endUnitEquiv_backTrace_pentagonNeg`: the trace of the pentagonator endomorphisms
  for words with one multi-index, as a scalar.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

open SemistrictMonoidal DouglasReutter

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

variable {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : Deloop G k}
  (t₀₁₂ : (semistrict c).tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : (semistrict c).tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : (semistrict c).tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : (semistrict c).tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : (semistrict c).tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : (semistrict c).tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : (semistrict c).tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : (semistrict c).tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : (semistrict c).tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : (semistrict c).tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- In the 2-category of words the composite `t ∘ (s □ C)` is the concatenation of `s` and
`t`. -/
theorem letters_assocLeft {A X C D E : Deloop G k} (s : (semistrict c).tensorObj A X ⟶ D)
    (t : (semistrict c).tensorObj D C ⟶ E) :
    Word.letters (assocLeft (semistrict c) s t) = Word.letters s ++ Word.letters t :=
  rfl

/-- In the 2-category of words the composite `t ∘ (A □ s)` is the concatenation of `s` and
`t`. -/
theorem letters_assocRight {A X C D E : Deloop G k} (s : (semistrict c).tensorObj X C ⟶ D)
    (t : (semistrict c).tensorObj A D ⟶ E) :
    Word.letters (assocRight (semistrict c) s t) = Word.letters s ++ Word.letters t :=
  rfl

/-- In the 2-category of words the source of the pentagonator endomorphisms is the
concatenation of its three words. -/
theorem letters_pentagonSource :
    Word.letters (pentagonSource (semistrict c) t₀₁₂ t₀₂₃ t₀₃₄) =
      Word.letters t₀₁₂ ++ (Word.letters t₀₂₃ ++ Word.letters t₀₃₄) :=
  List.append_assoc (Word.letters t₀₁₂) (Word.letters t₀₂₃) (Word.letters t₀₃₄)

/-- The rows of the pentagonator endomorphism of a positive 4-simplex in the 2-category of
words: a sum over the multi-indices of the ten words of the product of the entries of the five
matrices and of the value of the bicharacter at the degrees of the multi-indices of `t₂₃₄` and
`t₀₁₂`. -/
theorem toFun_pentagonPos
    (a₄ : assocLeft (semistrict c) t₀₁₂ t₀₂₃ ⟶ assocRight (semistrict c) t₁₂₃ t₀₁₃)
    (a₂ : assocLeft (semistrict c) t₀₁₃ t₀₃₄ ⟶ assocRight (semistrict c) t₁₃₄ t₀₁₄)
    (a₀ : assocLeft (semistrict c) t₁₂₃ t₁₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₁₂₄)
    (b₃ : assocRight (semistrict c) t₁₂₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₄)
    (b₁ : assocRight (semistrict c) t₂₃₄ t₀₂₄ ⟶ assocLeft (semistrict c) t₀₂₃ t₀₃₄)
    (x₀₁₂ : ↥(Ix (Word.letters t₀₁₂))) (x₀₂₃ : ↥(Ix (Word.letters t₀₂₃)))
    (x₀₃₄ : ↥(Ix (Word.letters t₀₃₄))) :
    Hom.toFun (pentagonPos (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      ((semistrict c).interchange t₀₁₂ t₂₃₄).hom
      a₄ a₂ a₀ b₃ b₁) ((x₀₁₂ : List (G × ℕ)) ++ ((x₀₂₃ : List (G × ℕ)) ++ ↑x₀₃₄)) =
    ∑ x₁₂₃ : ↥(Ix (Word.letters t₁₂₃)), ∑ x₀₁₃ : ↥(Ix (Word.letters t₀₁₃)),
      ∑ x₁₃₄ : ↥(Ix (Word.letters t₁₃₄)), ∑ x₀₁₄ : ↥(Ix (Word.letters t₀₁₄)),
      ∑ x₂₃₄ : ↥(Ix (Word.letters t₂₃₄)), ∑ x₁₂₄ : ↥(Ix (Word.letters t₁₂₄)),
      ∑ y₀₁₂ : ↥(Ix (Word.letters t₀₁₂)), ∑ x₀₂₄ : ↥(Ix (Word.letters t₀₂₄)),
      ∑ y₀₂₃ : ↥(Ix (Word.letters t₀₂₃)), ∑ y₀₃₄ : ↥(Ix (Word.letters t₀₃₄)),
        (Hom.entry a₄ ((x₀₁₂ : List (G × ℕ)) ++ ↑x₀₂₃) ((x₁₂₃ : List (G × ℕ)) ++ ↑x₀₁₃) *
          Hom.entry a₂ ((x₀₁₃ : List (G × ℕ)) ++ ↑x₀₃₄) ((x₁₃₄ : List (G × ℕ)) ++ ↑x₀₁₄) *
          Hom.entry a₀ ((x₁₂₃ : List (G × ℕ)) ++ ↑x₁₃₄) ((x₂₃₄ : List (G × ℕ)) ++ ↑x₁₂₄) *
          Hom.entry b₃ ((x₁₂₄ : List (G × ℕ)) ++ ↑x₀₁₄) ((y₀₁₂ : List (G × ℕ)) ++ ↑x₀₂₄) *
          c (deg (x₂₃₄ : List (G × ℕ))) (deg (y₀₁₂ : List (G × ℕ))) *
          Hom.entry b₁ ((x₂₃₄ : List (G × ℕ)) ++ ↑x₀₂₄) ((y₀₂₃ : List (G × ℕ)) ++ ↑y₀₃₄)) •
        (Pi.single ((y₀₁₂ : List (G × ℕ)) ++ ((y₀₂₃ : List (G × ℕ)) ++ ↑y₀₃₄)) 1 :
          List (G × ℕ) → k) := by
  have e₄ := toFun_eq_sum_append a₄ (letters_assocRight c t₁₂₃ t₀₁₃)
  have e₂ := toFun_eq_sum_append a₂ (letters_assocRight c t₁₃₄ t₀₁₄)
  have e₀ := toFun_eq_sum_append a₀ (letters_assocRight c t₂₃₄ t₁₂₄)
  have e₃ := toFun_eq_sum_append b₃ (letters_assocLeft c t₀₁₂ t₀₂₄)
  have e₁ := toFun_eq_sum_append b₁ (letters_assocLeft c t₀₂₃ t₀₃₄)
  simp only [pentagonPos]
  simp only [toFun_vcomp, letters_comp, letters_tensorRight_obj, letters_assocRight,
    List.append_assoc, toFun_whiskerRight, letters_assocLeft, List.length_append,
    toFun_tensorRight_map, ↓toFun_eqToHom_vcomp, letters_tensorLeft_obj, letters_eqToHom,
    List.nil_append, toFun_whiskerLeft, List.length_nil, kronMat_idMat_nil, toFun_tensorLeft_map,
    toFun_interchange_hom, ↓toFun_vcomp_eqToHom, mulMat_row, rowMap_mulMat]
  simp only [kronMat_apply, take_coe_append_add, take_coe_append, e₄, map_sum, map_smul,
    drop_coe_append_add, drop_coe_append, Finset.coe_mem, idMat_row, LinearMap.sum_apply,
    LinearMap.smul_apply, List.length_append, length_coe_Ix, conc_single_single, List.append_assoc,
    coe_append_mem_Ix_append, rowMap_single, e₂, Finset.smul_sum, smul_smul, e₀, e₃, swapMat_row,
    e₁]

/-- The rows of the pentagonator endomorphism of a negative 4-simplex in the 2-category of
words. -/
theorem toFun_pentagonNeg
    (a₁ : assocLeft (semistrict c) t₀₂₃ t₀₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₀₂₄)
    (a₃ : assocLeft (semistrict c) t₀₁₂ t₀₂₄ ⟶ assocRight (semistrict c) t₁₂₄ t₀₁₄)
    (b₀ : assocRight (semistrict c) t₂₃₄ t₁₂₄ ⟶ assocLeft (semistrict c) t₁₂₃ t₁₃₄)
    (b₂ : assocRight (semistrict c) t₁₃₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₃ t₀₃₄)
    (b₄ : assocRight (semistrict c) t₁₂₃ t₀₁₃ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₃)
    (x₀₁₂ : ↥(Ix (Word.letters t₀₁₂))) (x₀₂₃ : ↥(Ix (Word.letters t₀₂₃)))
    (x₀₃₄ : ↥(Ix (Word.letters t₀₃₄))) :
    Hom.toFun (pentagonNeg (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      ((semistrict c).interchange t₀₁₂ t₂₃₄).inv
      a₁ a₃ b₀ b₂ b₄) ((x₀₁₂ : List (G × ℕ)) ++ ((x₀₂₃ : List (G × ℕ)) ++ ↑x₀₃₄)) =
    ∑ x₂₃₄ : ↥(Ix (Word.letters t₂₃₄)), ∑ x₀₂₄ : ↥(Ix (Word.letters t₀₂₄)),
      ∑ x₁₂₄ : ↥(Ix (Word.letters t₁₂₄)), ∑ x₀₁₄ : ↥(Ix (Word.letters t₀₁₄)),
      ∑ x₁₂₃ : ↥(Ix (Word.letters t₁₂₃)), ∑ x₁₃₄ : ↥(Ix (Word.letters t₁₃₄)),
      ∑ x₀₁₃ : ↥(Ix (Word.letters t₀₁₃)), ∑ y₀₃₄ : ↥(Ix (Word.letters t₀₃₄)),
      ∑ y₀₁₂ : ↥(Ix (Word.letters t₀₁₂)), ∑ y₀₂₃ : ↥(Ix (Word.letters t₀₂₃)),
        (Hom.entry a₁ ((x₀₂₃ : List (G × ℕ)) ++ ↑x₀₃₄) ((x₂₃₄ : List (G × ℕ)) ++ ↑x₀₂₄) *
          (c (deg (x₂₃₄ : List (G × ℕ))) (deg (x₀₁₂ : List (G × ℕ))))⁻¹ *
          Hom.entry a₃ ((x₀₁₂ : List (G × ℕ)) ++ ↑x₀₂₄) ((x₁₂₄ : List (G × ℕ)) ++ ↑x₀₁₄) *
          Hom.entry b₀ ((x₂₃₄ : List (G × ℕ)) ++ ↑x₁₂₄) ((x₁₂₃ : List (G × ℕ)) ++ ↑x₁₃₄) *
          Hom.entry b₂ ((x₁₃₄ : List (G × ℕ)) ++ ↑x₀₁₄) ((x₀₁₃ : List (G × ℕ)) ++ ↑y₀₃₄) *
          Hom.entry b₄ ((x₁₂₃ : List (G × ℕ)) ++ ↑x₀₁₃) ((y₀₁₂ : List (G × ℕ)) ++ ↑y₀₂₃)) •
        (Pi.single ((y₀₁₂ : List (G × ℕ)) ++ ((y₀₂₃ : List (G × ℕ)) ++ ↑y₀₃₄)) 1 :
          List (G × ℕ) → k) := by
  have e₁ := toFun_eq_sum_append a₁ (letters_assocRight c t₂₃₄ t₀₂₄)
  have e₃ := toFun_eq_sum_append a₃ (letters_assocRight c t₁₂₄ t₀₁₄)
  have e₀ := toFun_eq_sum_append b₀ (letters_assocLeft c t₁₂₃ t₁₃₄)
  have e₂ := toFun_eq_sum_append b₂ (letters_assocLeft c t₀₁₃ t₀₃₄)
  have e₄ := toFun_eq_sum_append b₄ (letters_assocLeft c t₀₁₂ t₀₂₃)
  simp only [pentagonNeg]
  simp only [↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp, letters_eqToHom,
    letters_tensorRight_obj, letters_assocRight, List.nil_append, toFun_whiskerLeft,
    List.length_nil, kronMat_idMat_nil, letters_tensorLeft_obj, List.append_assoc,
    toFun_whiskerRight, List.length_append, toFun_interchange_inv, letters_assocLeft,
    toFun_tensorLeft_map, toFun_tensorRight_map, mulMat_row, rowMap_mulMat]
  simp only [kronMat_apply, take_coe_append, Finset.coe_mem, idMat_row, drop_coe_append, e₁,
    map_sum, map_smul, length_coe_Ix, conc_single_single, coe_append_mem_Ix_append, rowMap_single,
    take_coe_append_add, swapInvMat_row, drop_coe_append_add, LinearMap.smul_apply,
    List.length_append, List.append_assoc, smul_smul, e₃, Finset.smul_sum, e₀, LinearMap.sum_apply,
    e₂, e₄]

section Singleton

variable {x₀₁₂ x₁₂₃ x₂₃₄ x₀₁₃ x₀₂₃ x₁₂₄ x₁₃₄ x₀₁₄ x₀₂₄ x₀₃₄ : List (G × ℕ)}
  (h₀₁₂ : Ix (Word.letters t₀₁₂) = {x₀₁₂}) (h₁₂₃ : Ix (Word.letters t₁₂₃) = {x₁₂₃})
  (h₂₃₄ : Ix (Word.letters t₂₃₄) = {x₂₃₄}) (h₀₁₃ : Ix (Word.letters t₀₁₃) = {x₀₁₃})
  (h₀₂₃ : Ix (Word.letters t₀₂₃) = {x₀₂₃}) (h₁₂₄ : Ix (Word.letters t₁₂₄) = {x₁₂₄})
  (h₁₃₄ : Ix (Word.letters t₁₃₄) = {x₁₃₄}) (h₀₁₄ : Ix (Word.letters t₀₁₄) = {x₀₁₄})
  (h₀₂₄ : Ix (Word.letters t₀₂₄) = {x₀₂₄}) (h₀₃₄ : Ix (Word.letters t₀₃₄) = {x₀₃₄})

include h₀₁₂ h₁₂₃ h₂₃₄ h₀₁₃ h₀₂₃ h₁₂₄ h₁₃₄ h₀₁₄ h₀₂₄ h₀₃₄

/-- The entry of the pentagonator endomorphism of a positive 4-simplex for ten words with
exactly one multi-index each: the product of the entries of the five matrices and of the value
of the bicharacter at the degrees of `t₂₃₄` and `t₀₁₂`. -/
theorem toFun_pentagonPos_of_Ix_eq_singleton
    (a₄ : assocLeft (semistrict c) t₀₁₂ t₀₂₃ ⟶ assocRight (semistrict c) t₁₂₃ t₀₁₃)
    (a₂ : assocLeft (semistrict c) t₀₁₃ t₀₃₄ ⟶ assocRight (semistrict c) t₁₃₄ t₀₁₄)
    (a₀ : assocLeft (semistrict c) t₁₂₃ t₁₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₁₂₄)
    (b₃ : assocRight (semistrict c) t₁₂₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₄)
    (b₁ : assocRight (semistrict c) t₂₃₄ t₀₂₄ ⟶ assocLeft (semistrict c) t₀₂₃ t₀₃₄) :
    Hom.toFun (pentagonPos (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      ((semistrict c).interchange t₀₁₂ t₂₃₄).hom
      a₄ a₂ a₀ b₃ b₁) (x₀₁₂ ++ (x₀₂₃ ++ x₀₃₄)) (x₀₁₂ ++ (x₀₂₃ ++ x₀₃₄)) =
    Hom.toFun a₄ (x₀₁₂ ++ x₀₂₃) (x₁₂₃ ++ x₀₁₃) * Hom.toFun a₂ (x₀₁₃ ++ x₀₃₄) (x₁₃₄ ++ x₀₁₄) *
      Hom.toFun a₀ (x₁₂₃ ++ x₁₃₄) (x₂₃₄ ++ x₁₂₄) * Hom.toFun b₃ (x₁₂₄ ++ x₀₁₄) (x₀₁₂ ++ x₀₂₄) *
      c (deg x₂₃₄) (deg x₀₁₂) * Hom.toFun b₁ (x₂₃₄ ++ x₀₂₄) (x₀₂₃ ++ x₀₃₄) := by
  have hrow := congrFun (toFun_pentagonPos c t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
    a₄ a₂ a₀ b₃ b₁ ⟨x₀₁₂, h₀₁₂ ▸ Finset.mem_singleton_self _⟩
    ⟨x₀₂₃, h₀₂₃ ▸ Finset.mem_singleton_self _⟩ ⟨x₀₃₄, h₀₃₄ ▸ Finset.mem_singleton_self _⟩)
    (x₀₁₂ ++ (x₀₂₃ ++ x₀₃₄))
  simp only [sum_subtype_of_Ix_eq_singleton h₀₁₂, sum_subtype_of_Ix_eq_singleton h₁₂₃,
    sum_subtype_of_Ix_eq_singleton h₂₃₄, sum_subtype_of_Ix_eq_singleton h₀₁₃,
    sum_subtype_of_Ix_eq_singleton h₀₂₃, sum_subtype_of_Ix_eq_singleton h₁₂₄,
    sum_subtype_of_Ix_eq_singleton h₁₃₄, sum_subtype_of_Ix_eq_singleton h₀₁₄,
    sum_subtype_of_Ix_eq_singleton h₀₂₄, sum_subtype_of_Ix_eq_singleton h₀₃₄, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hrow
  exact hrow

/-- The entry of the pentagonator endomorphism of a negative 4-simplex for ten words with
exactly one multi-index each: the product of the entries of the five matrices and of the
inverse of the value of the bicharacter at the degrees of `t₂₃₄` and `t₀₁₂`. -/
theorem toFun_pentagonNeg_of_Ix_eq_singleton
    (a₁ : assocLeft (semistrict c) t₀₂₃ t₀₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₀₂₄)
    (a₃ : assocLeft (semistrict c) t₀₁₂ t₀₂₄ ⟶ assocRight (semistrict c) t₁₂₄ t₀₁₄)
    (b₀ : assocRight (semistrict c) t₂₃₄ t₁₂₄ ⟶ assocLeft (semistrict c) t₁₂₃ t₁₃₄)
    (b₂ : assocRight (semistrict c) t₁₃₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₃ t₀₃₄)
    (b₄ : assocRight (semistrict c) t₁₂₃ t₀₁₃ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₃) :
    Hom.toFun (pentagonNeg (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      ((semistrict c).interchange t₀₁₂ t₂₃₄).inv
      a₁ a₃ b₀ b₂ b₄) (x₀₁₂ ++ (x₀₂₃ ++ x₀₃₄)) (x₀₁₂ ++ (x₀₂₃ ++ x₀₃₄)) =
    Hom.toFun a₁ (x₀₂₃ ++ x₀₃₄) (x₂₃₄ ++ x₀₂₄) * (c (deg x₂₃₄) (deg x₀₁₂))⁻¹ *
      Hom.toFun a₃ (x₀₁₂ ++ x₀₂₄) (x₁₂₄ ++ x₀₁₄) * Hom.toFun b₀ (x₂₃₄ ++ x₁₂₄) (x₁₂₃ ++ x₁₃₄) *
      Hom.toFun b₂ (x₁₃₄ ++ x₀₁₄) (x₀₁₃ ++ x₀₃₄) * Hom.toFun b₄ (x₁₂₃ ++ x₀₁₃) (x₀₁₂ ++ x₀₂₃) := by
  have hrow := congrFun (toFun_pentagonNeg c t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
    a₁ a₃ b₀ b₂ b₄ ⟨x₀₁₂, h₀₁₂ ▸ Finset.mem_singleton_self _⟩
    ⟨x₀₂₃, h₀₂₃ ▸ Finset.mem_singleton_self _⟩ ⟨x₀₃₄, h₀₃₄ ▸ Finset.mem_singleton_self _⟩)
    (x₀₁₂ ++ (x₀₂₃ ++ x₀₃₄))
  simp only [sum_subtype_of_Ix_eq_singleton h₀₁₂, sum_subtype_of_Ix_eq_singleton h₁₂₃,
    sum_subtype_of_Ix_eq_singleton h₂₃₄, sum_subtype_of_Ix_eq_singleton h₀₁₃,
    sum_subtype_of_Ix_eq_singleton h₀₂₃, sum_subtype_of_Ix_eq_singleton h₁₂₄,
    sum_subtype_of_Ix_eq_singleton h₁₃₄, sum_subtype_of_Ix_eq_singleton h₀₁₄,
    sum_subtype_of_Ix_eq_singleton h₀₂₄, sum_subtype_of_Ix_eq_singleton h₀₃₄, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one] at hrow
  exact hrow

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- The 2-spherical trace of the pentagonator endomorphism of a positive 4-simplex for ten
words with exactly one multi-index each, as a scalar: the product of the entries of the five
matrices and of the value of the bicharacter at the degrees of `t₂₃₄` and `t₀₁₂`. -/
theorem endUnitEquiv_backTrace_pentagonPos
    (a₄ : assocLeft (semistrict c) t₀₁₂ t₀₂₃ ⟶ assocRight (semistrict c) t₁₂₃ t₀₁₃)
    (a₂ : assocLeft (semistrict c) t₀₁₃ t₀₃₄ ⟶ assocRight (semistrict c) t₁₃₄ t₀₁₄)
    (a₀ : assocLeft (semistrict c) t₁₂₃ t₁₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₁₂₄)
    (b₃ : assocRight (semistrict c) t₁₂₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₄)
    (b₁ : assocRight (semistrict c) t₂₃₄ t₀₂₄ ⟶ assocLeft (semistrict c) t₀₂₃ t₀₃₄) :
    h.endUnitEquiv ((pivotal c).backTrace
      (pentagonPos (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      ((semistrict c).interchange t₀₁₂ t₂₃₄).hom
        a₄ a₂ a₀ b₃ b₁)) =
    Hom.toFun a₄ (x₀₁₂ ++ x₀₂₃) (x₁₂₃ ++ x₀₁₃) * Hom.toFun a₂ (x₀₁₃ ++ x₀₃₄) (x₁₃₄ ++ x₀₁₄) *
      Hom.toFun a₀ (x₁₂₃ ++ x₁₃₄) (x₂₃₄ ++ x₁₂₄) * Hom.toFun b₃ (x₁₂₄ ++ x₀₁₄) (x₀₁₂ ++ x₀₂₄) *
      c (deg x₂₃₄) (deg x₀₁₂) * Hom.toFun b₁ (x₂₃₄ ++ x₀₂₄) (x₀₂₃ ++ x₀₃₄) := by
  rw [endUnitEquiv_apply, toFun_backTrace_apply, letters_pentagonSource,
    Ix_append_eq_singleton h₀₁₂ (Ix_append_eq_singleton h₀₂₃ h₀₃₄), Finset.sum_singleton]
  exact toFun_pentagonPos_of_Ix_eq_singleton c t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
    h₀₁₂ h₁₂₃ h₂₃₄ h₀₁₃ h₀₂₃ h₁₂₄ h₁₃₄ h₀₁₄ h₀₂₄ h₀₃₄ a₄ a₂ a₀ b₃ b₁

/-- The 2-spherical trace of the pentagonator endomorphism of a negative 4-simplex for ten
words with exactly one multi-index each, as a scalar: the product of the entries of the five
matrices and of the inverse of the value of the bicharacter at the degrees of `t₂₃₄` and
`t₀₁₂`. -/
theorem endUnitEquiv_backTrace_pentagonNeg
    (a₁ : assocLeft (semistrict c) t₀₂₃ t₀₃₄ ⟶ assocRight (semistrict c) t₂₃₄ t₀₂₄)
    (a₃ : assocLeft (semistrict c) t₀₁₂ t₀₂₄ ⟶ assocRight (semistrict c) t₁₂₄ t₀₁₄)
    (b₀ : assocRight (semistrict c) t₂₃₄ t₁₂₄ ⟶ assocLeft (semistrict c) t₁₂₃ t₁₃₄)
    (b₂ : assocRight (semistrict c) t₁₃₄ t₀₁₄ ⟶ assocLeft (semistrict c) t₀₁₃ t₀₃₄)
    (b₄ : assocRight (semistrict c) t₁₂₃ t₀₁₃ ⟶ assocLeft (semistrict c) t₀₁₂ t₀₂₃) :
    h.endUnitEquiv ((pivotal c).backTrace
      (pentagonNeg (semistrict c) t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
      ((semistrict c).interchange t₀₁₂ t₂₃₄).inv
        a₁ a₃ b₀ b₂ b₄)) =
    Hom.toFun a₁ (x₀₂₃ ++ x₀₃₄) (x₂₃₄ ++ x₀₂₄) * (c (deg x₂₃₄) (deg x₀₁₂))⁻¹ *
      Hom.toFun a₃ (x₀₁₂ ++ x₀₂₄) (x₁₂₄ ++ x₀₁₄) * Hom.toFun b₀ (x₂₃₄ ++ x₁₂₄) (x₁₂₃ ++ x₁₃₄) *
      Hom.toFun b₂ (x₁₃₄ ++ x₀₁₄) (x₀₁₃ ++ x₀₃₄) * Hom.toFun b₄ (x₁₂₃ ++ x₀₁₃) (x₀₁₂ ++ x₀₂₃) := by
  rw [endUnitEquiv_apply, toFun_backTrace_apply, letters_pentagonSource,
    Ix_append_eq_singleton h₀₁₂ (Ix_append_eq_singleton h₀₂₃ h₀₃₄), Finset.sum_singleton]
  exact toFun_pentagonNeg_of_Ix_eq_singleton c t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
    h₀₁₂ h₁₂₃ h₂₃₄ h₀₁₃ h₀₂₃ h₁₂₄ h₁₃₄ h₀₁₄ h₀₂₄ h₀₃₄ a₁ a₃ b₀ b₂ b₄

end Singleton

end GradedWords
