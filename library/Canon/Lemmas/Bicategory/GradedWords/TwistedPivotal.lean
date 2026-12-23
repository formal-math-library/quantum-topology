import Canon.Lemmas.Bicategory.GradedWords.TwistedPlanar

/-!
# The pivotal structure of the 2-category of words twisted by a character

The monoidal planar pivotal 2-category of words of graded finite sets twisted by a character
`χ`, with the semistrict monoidal structure of a bicharacter `c`, has the folds and cusps of
the pivotal structure `GradedWords.pivotal c`: the dual of the object is the object, the
folds are empty words and the cusps are identities.  The right-over twist of a word is the
diagonal matrix with the entries `χ (-deg x) ^ 2 * c (deg x) (deg x)` at the multi-indices `x`
of the word, and that of its dual has the entries `χ (deg x) ^ 2 * c (deg x) (deg x)` at the
dual multi-indices.  So these data are a pivotal structure when the fourth power of `χ` is
`1`.

## Main definitions and results

* `GradedWords.toFun_conjugateEquivT_apply`: the matrix of the mate of a 2-morphism is the
  transpose of its matrix.
* `GradedWords.exists_isRightOverTwistT`, `GradedWords.toFun_of_isRightOverTwistT_apply`: the
  right-over twist of a word for folds without letters, and its matrix.
* `GradedWords.pivotalT c χ hχ`: the pivotal structure twisted by `χ`.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

open SemistrictMonoidal

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The matrix of the mate of a 2-morphism under the adjunctions of words and their duals is
the transpose of its matrix. -/
theorem toFun_conjugateEquivT_apply {χ : AddChar G k} {a b : Deloop G k} {f g : a ⟶ b}
    (α : f ⟶ g) (u v : List (G × ℕ)) :
    Hom.toFun (conjugateEquiv (adjunctionT χ g) (adjunctionT χ f) α) u v =
      Hom.toFun α (dualIx v) (dualIx u) := by
  by_cases hu : dualIx u ∈ Ix (Word.letters g)
  · have h := congrFun (toFun_conjugateEquivT χ α ⟨dualIx u, hu⟩) v
    simp only [dualIx_dualIx, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] at h
    rw [h]
    by_cases hv : dualIx v ∈ Ix (Word.letters f)
    · rw [Finset.sum_eq_single ⟨dualIx v, hv⟩]
      · rw [if_pos (dualIx_dualIx v).symm]
        rfl
      · intro x _ hx
        rw [if_neg]
        rintro rfl
        exact hx (Subtype.ext (dualIx_dualIx _).symm)
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [Hom.eq_zero_of_not_mem_left α hv]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      rintro rfl
      exact hv (by rw [dualIx_dualIx]; exact x.2)
  · have hu' : u ∉ Ix (Word.letters (Word.dual g)) := fun h' =>
      hu (dualIx_mem_Ix_of_mem_dual h')
    rw [Hom.eq_zero_of_not_mem_right α _ hu]
    exact Hom.eq_zero_of_not_mem_left _ hu' v

variable (c : Bichar G k) (χ : AddChar G k)

/-- The letters of the chosen adjoint of a word are those of its dual. -/
theorem letters_planarMonoidalT_dual {a b : Deloop G k} (f : a ⟶ b) :
    Word.letters ((planarMonoidalT c χ).dual f) = dualLetters (Word.letters f) :=
  rfl

/-- The matrix of the chosen unit of a word is that of the coevaluation. -/
theorem toFun_planarMonoidalT_adj_unit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planarMonoidalT c χ).adj f).unit = cupTMat χ (Word.letters f) :=
  rfl

/-- The matrix of the chosen counit of a word is that of the evaluation. -/
theorem toFun_planarMonoidalT_adj_counit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planarMonoidalT c χ).adj f).counit = capTMat χ (Word.letters f) :=
  rfl

section Folds

variable (d : Deloop G k → Deloop G k)
  (i : ∀ A : Deloop G k, (semistrict c).tensorUnit ⟶ (semistrict c).tensorObj (d A) A)
  (e : ∀ A : Deloop G k, (semistrict c).tensorObj A (d A) ⟶ (semistrict c).tensorUnit)
  (hi : ∀ A, Word.letters (i A) = []) (he : ∀ A, Word.letters (e A) = [])

include hi he

variable (dd : ∀ A, d (d A) = A) (cC : ∀ A : Deloop G k, snake (semistrict c) d i e A ≅ 𝟙 A)
  (cD : ∀ A : Deloop G k, 𝟙 (d A) ≅ dualSnake (semistrict c) d i e A)

/-- Every 1-morphism of the 2-category of words has a right-over twist, for folds without
letters. -/
theorem exists_isRightOverTwistT {A X : Deloop G k} (f : A ⟶ X) :
    ∃ θ, IsRightOverTwist (semistrict c) d i e dd (planarMonoidalT c χ) cC cD f θ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    apply hom_eq_of_letters_eq
    simp only [letters_comp, letters_id, letters_eqToHom, letters_tensorLeft_obj,
      letters_tensorRight_obj, letters_planarMonoidalT_dual, letters_snake c d i e hi he,
      letters_dualSnake c d i e hi he, letters_rightMate c d i e hi he,
      letters_leftMate c d i e hi he dd, hi, he, dualLetters_dualLetters, List.append_nil,
      List.nil_append, List.append_assoc]

/-- The rows of the right-over twist of a word for the twisted planar pivotal structure, for
folds without letters and cusps with identity matrices: the basis vector of a multi-index `x`
is multiplied by `χ (-deg x)` twice and by the value of the bicharacter at the degree of `x`,
twice. -/
theorem toFun_of_isRightOverTwistT (hCi : ∀ A, Hom.toFun (cC A).inv = idMat (Ix []))
    (hD : ∀ A, Hom.toFun (cD A).hom = idMat (Ix [])) {A X : Deloop G k} (f : A ⟶ X)
    {θ : leftMate (semistrict c) d i e dd f ⟶ rightMate (semistrict c) d i e f}
    (h : IsRightOverTwist (semistrict c) d i e dd (planarMonoidalT c χ) cC cD f θ)
    (x : ↥(Ix (Word.letters f))) :
    Hom.toFun θ ↑x = (χ (-deg (x : List (G × ℕ))) * χ (-deg (x : List (G × ℕ))) *
        c (deg (x : List (G × ℕ))) (deg (x : List (G × ℕ)))) •
      (Pi.single (x : List (G × ℕ)) 1 : List (G × ℕ) → k) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := h
  simp only [↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp, letters_dualSnake c d i e hi he,
    letters_leftMate c d i e hi he dd, List.nil_append, toFun_whiskerRight, letters_id,
    List.length_nil, hD, kronMat_idMat_nil, letters_rightMate c d i e hi he,
    letters_planarMonoidalT_dual, dualLetters_dualLetters, List.append_assoc, List.length_append,
    length_dualLetters, toFun_rightMateMap c d i e hi he, toFun_planarMonoidalT_adj_unit,
    letters_snake c d i e hi he, toFun_whiskerLeft, hCi, letters_eqToHom, letters_tensorRight_obj,
    letters_tensorLeft_obj, hi, he, List.append_nil, toFun_tensorRight_map, toFun_interchange_inv,
    swapInvMat_nil_left, ↓toFun_whiskerRight_of_letters_eq_nil, toFun_interchange_hom,
    ↓toFun_vcomp_eqToHom, toFun_planarMonoidalT_adj_counit, mulMat_row, rowMap_mulMat]
  simp only [Finset.coe_mem, idMat_row, rowMap_single, kronMat_apply, List.take_zero,
    cupTMat_dual_row, map_sum, List.drop_zero, LinearMap.sum_apply, List.length_append,
    length_dualIx_coe, length_coe_Ix, conc_single_single, List.append_assoc,
    dualIx_coe_append_mem_Ix_append, coe_append_mem_Ix_append, take_dualIx_coe_append_add,
    take_coe_append, take_dualIx_coe_append, dualIx_coe_mem_Ix_dualLetters, drop_dualIx_coe_append,
    drop_dualIx_coe_append_add, drop_coe_append, swapMat_row, map_smul, LinearMap.smul_apply,
    capTMat_row, conc_ite_left, List.length_nil, List.nil_append, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  rw [mul_right_comm]

/-- The matrix of the right-over twist of a word for the twisted planar pivotal structure, for
folds without letters and cusps with identity matrices: the diagonal matrix with the entry
`χ (-deg x) * χ (-deg x) * c (deg x) (deg x)` at a multi-index `x`. -/
theorem toFun_of_isRightOverTwistT_apply (hCi : ∀ A, Hom.toFun (cC A).inv = idMat (Ix []))
    (hD : ∀ A, Hom.toFun (cD A).hom = idMat (Ix [])) {A X : Deloop G k} (f : A ⟶ X)
    {θ : leftMate (semistrict c) d i e dd f ⟶ rightMate (semistrict c) d i e f}
    (h : IsRightOverTwist (semistrict c) d i e dd (planarMonoidalT c χ) cC cD f θ)
    (u v : List (G × ℕ)) :
    Hom.toFun θ u v = if u ∈ Ix (Word.letters f) ∧ v = u then
      χ (-deg u) * χ (-deg u) * c (deg u) (deg u) else 0 := by
  by_cases hu : u ∈ Ix (Word.letters f)
  · have h' := congrFun (toFun_of_isRightOverTwistT c χ d i e hi he dd cC cD hCi hD f h ⟨u, hu⟩) v
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h'
    rw [h']
    simp only [hu, true_and]
  · rw [Hom.eq_zero_of_not_mem_left θ (by rwa [letters_leftMate c d i e hi he dd]), if_neg]
    exact fun h' => hu h'.1

end Folds

section Pivotal

/-- The matrix of the mate of a 2-morphism under the chosen adjunctions is the transpose of its
matrix. -/
theorem toFun_planarMonoidalT_conjugateEquiv_apply {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (u v : List (G × ℕ)) :
    Hom.toFun (conjugateEquiv ((planarMonoidalT c χ).adj g) ((planarMonoidalT c χ).adj f) α) u v =
      Hom.toFun α (dualIx v) (dualIx u) :=
  toFun_conjugateEquivT_apply α u v

omit [DecidableEq G] in
/-- The value of a character with fourth power `1` at the negative of an element, twice, is
its value at the element, twice. -/
theorem char_neg_mul_char_neg_of_pow_four {χ : AddChar G k} (hχ : ∀ g, χ g ^ 4 = 1)
    (g : G) : χ (-g) * χ (-g) = χ g * χ g := by
  have h2 : χ g * χ g * (χ g * χ g) = 1 := by
    rw [← hχ g]
    ring
  have h1 : χ g * χ g * (χ (-g) * χ (-g)) = 1 := by
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
      mul_one]
  exact (eq_inv_of_mul_eq_one_right h1).trans (eq_inv_of_mul_eq_one_right h2).symm

/-- The pivotal structure of the 2-category of words for a bicharacter `c`, on the planar
pivotal structure twisted by a character `χ` whose fourth power is `1`: the dual of the object
is the object, the folds are empty words and the cusps are identities, as in the pivotal
structure `GradedWords.pivotal c`. -/
def pivotalT (hχ : ∀ g, χ g ^ 4 = 1) : Pivotal (planarMonoidalT c χ) where
  dualObj A := A
  coev _ := fold _ _
  ev _ := fold _ _
  cuspC := cuspC c
  cuspD := cuspD c
  swallowtail_ev := (pivotal c).swallowtail_ev
  swallowtail_coev := (pivotal c).swallowtail_coev
  dualObj_unit := obj_eq _ _
  dualObj_tensorObj _ _ := obj_eq _ _
  coev_unit := hom_eq_of_letters_eq rfl
  ev_unit := hom_eq_of_letters_eq rfl
  coev_tensorObj _ _ := hom_eq_of_letters_eq rfl
  ev_tensorObj _ _ := hom_eq_of_letters_eq rfl
  cuspC_unit := ⟨hom_eq_of_letters_eq rfl, rfl⟩
  cuspD_unit := ⟨hom_eq_of_letters_eq rfl, rfl⟩
  cuspC_tensorObj := (pivotal c).cuspC_tensorObj
  cuspD_tensorObj := (pivotal c).cuspD_tensorObj
  dualObj_dualObj _ := obj_eq _ _
  dual_ev _ := hom_eq_of_letters_eq rfl
  mate_cuspD A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    apply Hom.ext
    funext u v
    rw [toFun_planarMonoidalT_conjugateEquiv_apply, toFun_eqToHom_vcomp, toFun_vcomp_eqToHom,
      toFun_cuspC_hom, toFun_cuspD_hom, idMat_nil_dualIx]
  twist_eq {A X} f := by
    obtain ⟨θ, hθ⟩ := exists_isRightOverTwistT c χ (fun A => A) (fun _ => fold _ _)
      (fun _ => fold _ _) (fun _ => letters_fold _ _) (fun _ => letters_fold _ _)
      (fun _ => obj_eq _ _) (cuspC c) (cuspD c) f
    obtain ⟨θ', hθ'⟩ := exists_isRightOverTwistT c χ (fun A => A) (fun _ => fold _ _)
      (fun _ => fold _ _) (fun _ => letters_fold _ _) (fun _ => letters_fold _ _)
      (fun _ => obj_eq _ _) (cuspC c) (cuspD c) ((planarMonoidalT c χ).dual f)
    refine ⟨θ, θ', hom_eq_of_letters_eq ?_, hom_eq_of_letters_eq ?_, hθ, hθ', ?_⟩
    · rw [letters_leftMate_fold, letters_planarMonoidalT_dual, letters_rightMate_fold,
        letters_planarMonoidalT_dual, dualLetters_dualLetters]
    · rw [letters_rightMate_fold, letters_planarMonoidalT_dual, letters_leftMate_fold,
        letters_planarMonoidalT_dual, dualLetters_dualLetters]
    · apply Hom.ext
      funext u v
      rw [toFun_eqToHom_vcomp, toFun_vcomp_eqToHom, toFun_planarMonoidalT_conjugateEquiv_apply,
        toFun_of_isRightOverTwistT_apply c χ _ _ _ (fun _ => letters_fold _ _)
          (fun _ => letters_fold _ _) _ _ _ (toFun_cuspC_inv c) (toFun_cuspD_hom c) f hθ,
        toFun_of_isRightOverTwistT_apply c χ _ _ _ (fun _ => letters_fold _ _)
          (fun _ => letters_fold _ _) _ _ _ (toFun_cuspC_inv c) (toFun_cuspD_hom c) _ hθ']
      by_cases huv : v = u
      · subst huv
        rw [deg_dualIx, Bichar.map_neg_neg, neg_neg,
          char_neg_mul_char_neg_of_pow_four hχ]
        exact if_congr (and_congr (dualIx_mem_Ix_dual_iff (l := f)).symm (iff_of_true rfl rfl))
          rfl rfl
      · rw [if_neg fun h => huv h.2, if_neg fun h => huv (dualIx_injective h.2).symm]

end Pivotal

end GradedWords
