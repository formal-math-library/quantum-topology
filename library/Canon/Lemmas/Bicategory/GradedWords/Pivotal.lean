import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.GradedWords.Planar

/-!
# The pivotal structure of the 2-category of words

The monoidal planar pivotal 2-category of words of graded finite sets, with the semistrict
monoidal structure of a bicharacter `c`, has a pivotal structure in which the dual of the
object is the object, the folds are empty words and the cusps are identities.  The right-over
twist of a word is the diagonal matrix with the entries `c (deg x) (deg x)` at the
multi-indices `x` of the word.

## Main definitions and results

* `GradedWords.toFun_conjugateEquiv_apply`: the matrix of the mate of a 2-morphism is the
  transpose of its matrix.
* `GradedWords.exists_isRightOverTwist`, `GradedWords.toFun_of_isRightOverTwist_apply`: the
  right-over twist of a word for folds without letters, and its matrix.
* `GradedWords.pivotal c`: the pivotal structure.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

open SemistrictMonoidal

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- Two 1-morphisms of the 2-category of words with the same letters are equal. -/
theorem hom_eq_of_letters_eq {a b : Deloop G k} {f g : a ⟶ b}
    (h : Word.letters f = Word.letters g) : f = g :=
  h

/-- The matrix of the mate of a 2-morphism under the adjunctions of words and their duals is
the transpose of its matrix. -/
theorem toFun_conjugateEquiv_apply {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (u v : List (G × ℕ)) :
    Hom.toFun (conjugateEquiv (adjunction g) (adjunction f) α) u v =
      Hom.toFun α (dualIx v) (dualIx u) := by
  by_cases hu : dualIx u ∈ Ix (Word.letters g)
  · have h := congrFun (toFun_conjugateEquiv α ⟨dualIx u, hu⟩) v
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

variable (c : Bichar G k)

/-- The letters of the chosen adjoint of a word are those of its dual. -/
theorem letters_planarMonoidal_dual {a b : Deloop G k} (f : a ⟶ b) :
    Word.letters ((planarMonoidal c).dual f) = dualLetters (Word.letters f) :=
  rfl

/-- The matrix of the chosen unit of a word is that of the coevaluation. -/
theorem toFun_planarMonoidal_adj_unit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planarMonoidal c).adj f).unit = cupMat (Word.letters f) :=
  rfl

/-- The matrix of the chosen counit of a word is that of the evaluation. -/
theorem toFun_planarMonoidal_adj_counit {a b : Deloop G k} (f : a ⟶ b) :
    Hom.toFun ((planarMonoidal c).adj f).counit = capMat (Word.letters f) :=
  rfl

section Folds

variable (d : Deloop G k → Deloop G k)
  (i : ∀ A : Deloop G k, (semistrict c).tensorUnit ⟶ (semistrict c).tensorObj (d A) A)
  (e : ∀ A : Deloop G k, (semistrict c).tensorObj A (d A) ⟶ (semistrict c).tensorUnit)
  (hi : ∀ A, Word.letters (i A) = []) (he : ∀ A, Word.letters (e A) = [])

include hi he

/-- The snake of folds without letters has no letters. -/
theorem letters_snake (A : Deloop G k) : Word.letters (snake (semistrict c) d i e A) = [] := by
  simp only [snake, letters_comp, letters_eqToHom, letters_tensorLeft_obj,
    letters_tensorRight_obj, hi, he, List.append_nil]

/-- The dual snake of folds without letters has no letters. -/
theorem letters_dualSnake (A : Deloop G k) :
    Word.letters (dualSnake (semistrict c) d i e A) = [] := by
  simp only [dualSnake, letters_comp, letters_eqToHom, letters_tensorLeft_obj,
    letters_tensorRight_obj, hi, he, List.append_nil]

/-- The right mate of a word for folds without letters has the letters of the word. -/
theorem letters_rightMate {A X : Deloop G k} (f : A ⟶ X) :
    Word.letters (rightMate (semistrict c) d i e f) = Word.letters f := by
  simp only [rightMate, letters_comp, letters_eqToHom, letters_tensorLeft_obj,
    letters_tensorRight_obj, hi, he, List.append_nil, List.nil_append]

/-- The left mate of a word for folds without letters has the letters of the word. -/
theorem letters_leftMate (dd : ∀ A, d (d A) = A) {A X : Deloop G k} (f : A ⟶ X) :
    Word.letters (leftMate (semistrict c) d i e dd f) = Word.letters f := by
  simp only [leftMate, letters_comp, letters_eqToHom, letters_tensorLeft_obj,
    letters_tensorRight_obj, hi, he, List.append_nil, List.nil_append]

/-- The right mate of a 2-morphism for folds without letters has the matrix of the
2-morphism. -/
theorem toFun_rightMateMap {A X : Deloop G k} {g h : A ⟶ X} (α : g ⟶ h) :
    Hom.toFun (rightMateMap (semistrict c) d i e α) = Hom.toFun α := by
  simp only [rightMateMap]
  simp only [toFun_whiskerLeft, letters_eqToHom, List.length_nil, letters_tensorRight_obj, hi,
    letters_comp, letters_tensorLeft_obj, he, List.append_nil,
    ↓toFun_whiskerRight_of_letters_eq_nil, toFun_tensorLeft_map, toFun_tensorRight_map,
    kronMat_idMat_nil]

variable (dd : ∀ A, d (d A) = A) (cC : ∀ A : Deloop G k, snake (semistrict c) d i e A ≅ 𝟙 A)
  (cD : ∀ A : Deloop G k, 𝟙 (d A) ≅ dualSnake (semistrict c) d i e A)

/-- Every 1-morphism of the 2-category of words has a right-over twist, for folds without
letters. -/
theorem exists_isRightOverTwist {A X : Deloop G k} (f : A ⟶ X) :
    ∃ θ, IsRightOverTwist (semistrict c) d i e dd (planarMonoidal c) cC cD f θ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    apply hom_eq_of_letters_eq
    simp only [letters_comp, letters_id, letters_eqToHom, letters_tensorLeft_obj,
      letters_tensorRight_obj, letters_planarMonoidal_dual, letters_snake c d i e hi he,
      letters_dualSnake c d i e hi he, letters_rightMate c d i e hi he,
      letters_leftMate c d i e hi he dd, hi, he, dualLetters_dualLetters, List.append_nil,
      List.nil_append, List.append_assoc]

/-- The rows of the right-over twist of a word, for folds without letters and cusps with
identity matrices: the basis vector of a multi-index `x` is multiplied by the value of the
bicharacter at the degree of `x`, twice. -/
theorem toFun_of_isRightOverTwist (hCi : ∀ A, Hom.toFun (cC A).inv = idMat (Ix []))
    (hD : ∀ A, Hom.toFun (cD A).hom = idMat (Ix [])) {A X : Deloop G k} (f : A ⟶ X)
    {θ : leftMate (semistrict c) d i e dd f ⟶ rightMate (semistrict c) d i e f}
    (h : IsRightOverTwist (semistrict c) d i e dd (planarMonoidal c) cC cD f θ)
    (x : ↥(Ix (Word.letters f))) :
    Hom.toFun θ ↑x = c (deg (x : List (G × ℕ))) (deg (x : List (G × ℕ))) •
      (Pi.single (x : List (G × ℕ)) 1 : List (G × ℕ) → k) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := h
  simp only [↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp, letters_dualSnake c d i e hi he,
    letters_leftMate c d i e hi he dd, List.nil_append, toFun_whiskerRight, letters_id,
    List.length_nil, hD, kronMat_idMat_nil, letters_rightMate c d i e hi he,
    letters_planarMonoidal_dual, dualLetters_dualLetters, List.append_assoc, List.length_append,
    length_dualLetters, toFun_rightMateMap c d i e hi he, toFun_planarMonoidal_adj_unit,
    letters_snake c d i e hi he, toFun_whiskerLeft, hCi, letters_eqToHom, letters_tensorRight_obj,
    letters_tensorLeft_obj, hi, he, List.append_nil, toFun_tensorRight_map, toFun_interchange_inv,
    swapInvMat_nil_left, ↓toFun_whiskerRight_of_letters_eq_nil, toFun_interchange_hom,
    ↓toFun_vcomp_eqToHom, toFun_planarMonoidal_adj_counit, mulMat_row, rowMap_mulMat]
  simp only [Finset.coe_mem, idMat_row, rowMap_single, kronMat_apply, List.take_zero,
    cupMat_dual_row, map_sum, List.drop_zero, LinearMap.sum_apply, List.length_append,
    length_dualIx_coe, length_coe_Ix, conc_single_single, List.append_assoc,
    dualIx_coe_append_mem_Ix_append, coe_append_mem_Ix_append, take_dualIx_coe_append_add,
    take_coe_append, take_dualIx_coe_append, dualIx_coe_mem_Ix_dualLetters, drop_dualIx_coe_append,
    drop_dualIx_coe_append_add, drop_coe_append, swapMat_row, map_smul, capMat_row, conc_ite_left,
    List.length_nil, List.nil_append, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- The matrix of the right-over twist of a word, for folds without letters and cusps with
identity matrices: the diagonal matrix of the values of the bicharacter at the degrees of the
multi-indices, twice. -/
theorem toFun_of_isRightOverTwist_apply (hCi : ∀ A, Hom.toFun (cC A).inv = idMat (Ix []))
    (hD : ∀ A, Hom.toFun (cD A).hom = idMat (Ix [])) {A X : Deloop G k} (f : A ⟶ X)
    {θ : leftMate (semistrict c) d i e dd f ⟶ rightMate (semistrict c) d i e f}
    (h : IsRightOverTwist (semistrict c) d i e dd (planarMonoidal c) cC cD f θ)
    (u v : List (G × ℕ)) :
    Hom.toFun θ u v = if u ∈ Ix (Word.letters f) ∧ v = u then c (deg u) (deg u) else 0 := by
  by_cases hu : u ∈ Ix (Word.letters f)
  · have h' := congrFun (toFun_of_isRightOverTwist c d i e hi he dd cC cD hCi hD f h ⟨u, hu⟩) v
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h'
    rw [h']
    simp only [hu, true_and]
  · rw [Hom.eq_zero_of_not_mem_left θ (by rwa [letters_leftMate c d i e hi he dd]), if_neg]
    exact fun h' => hu h'.1

end Folds

section Pivotal

/-- Two objects of the 2-category of words are equal. -/
theorem obj_eq (A X : Deloop G k) : A = X :=
  rfl

/-- The fold 1-morphisms of the pivotal structure of the 2-category of words: empty words. -/
def fold (A X : Deloop G k) : A ⟶ X :=
  𝟙 _

/-- The folds have no letters. -/
theorem letters_fold (A X : Deloop G k) : Word.letters (fold A X) = [] :=
  rfl

/-- The snake of the folds has no letters. -/
theorem letters_snake_fold (A : Deloop G k) :
    Word.letters (snake (semistrict c) (fun A => A) (fun _ => fold _ _) (fun _ => fold _ _) A) =
      [] :=
  rfl

/-- The dual snake of the folds has no letters. -/
theorem letters_dualSnake_fold (A : Deloop G k) :
    Word.letters
      (dualSnake (semistrict c) (fun A => A) (fun _ => fold _ _) (fun _ => fold _ _) A) = [] :=
  rfl

/-- The right mate of a word for the folds has the letters of the word. -/
theorem letters_rightMate_fold {A X : Deloop G k} (f : A ⟶ X) :
    Word.letters
      (rightMate (semistrict c) (fun A => A) (fun _ => fold _ _) (fun _ => fold _ _) f) =
        Word.letters f :=
  letters_rightMate c _ _ _ (fun _ => letters_fold _ _) (fun _ => letters_fold _ _) f

/-- The left mate of a word for the folds has the letters of the word. -/
theorem letters_leftMate_fold {A X : Deloop G k} (f : A ⟶ X) :
    Word.letters
      (leftMate (semistrict c) (fun A => A) (fun _ => fold _ _) (fun _ => fold _ _)
        (fun _ => obj_eq _ _) f) = Word.letters f :=
  letters_leftMate c _ _ _ (fun _ => letters_fold _ _) (fun _ => letters_fold _ _) _ f

/-- The cusp `C` of the pivotal structure of the 2-category of words: an identity. -/
def cuspC (A : Deloop G k) :
    snake (semistrict c) (fun A => A) (fun _ => fold _ _) (fun _ => fold _ _) A ≅ 𝟙 A :=
  eqToIso (hom_eq_of_letters_eq rfl)

/-- The cusp `D` of the pivotal structure of the 2-category of words: an identity. -/
def cuspD (A : Deloop G k) :
    𝟙 A ≅ dualSnake (semistrict c) (fun A => A) (fun _ => fold _ _) (fun _ => fold _ _) A :=
  eqToIso (hom_eq_of_letters_eq rfl)

/-- The matrix of the cusp `C` is the identity matrix of the empty word. -/
theorem toFun_cuspC_hom (A : Deloop G k) : Hom.toFun (cuspC c A).hom = idMat (Ix []) := by
  rw [cuspC, eqToIso.hom, toFun_eqToHom₂, letters_snake_fold]

/-- The matrix of the inverse of the cusp `C` is the identity matrix of the empty word. -/
theorem toFun_cuspC_inv (A : Deloop G k) : Hom.toFun (cuspC c A).inv = idMat (Ix []) := by
  rw [cuspC, eqToIso.inv, toFun_eqToHom₂, letters_id]

/-- The matrix of the cusp `D` is the identity matrix of the empty word. -/
theorem toFun_cuspD_hom (A : Deloop G k) : Hom.toFun (cuspD c A).hom = idMat (Ix []) := by
  rw [cuspD, eqToIso.hom, toFun_eqToHom₂, letters_id]

/-- The matrix of the mate of a 2-morphism under the chosen adjunctions is the transpose of its
matrix. -/
theorem toFun_planarMonoidal_conjugateEquiv_apply {a b : Deloop G k} {f g : a ⟶ b} (α : f ⟶ g)
    (u v : List (G × ℕ)) :
    Hom.toFun (conjugateEquiv ((planarMonoidal c).adj g) ((planarMonoidal c).adj f) α) u v =
      Hom.toFun α (dualIx v) (dualIx u) :=
  toFun_conjugateEquiv_apply α u v

/-- The identity matrix of the empty word is its own transpose along duals of
multi-indices. -/
theorem idMat_nil_dualIx (u v : List (G × ℕ)) :
    (idMat (Ix []) (dualIx v) (dualIx u) : k) = idMat (Ix []) u v := by
  refine if_congr ?_ rfl rfl
  rw [mem_Ix_nil, mem_Ix_nil, dualIx_inj, dualIx_eq_iff, dualIx_nil]
  constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- The pivotal structure of the 2-category of words for a bicharacter: the dual object is the
object, the folds are empty words and the cusps are identities. -/
def pivotal : Pivotal (planarMonoidal c) where
  dualObj A := A
  coev _ := fold _ _
  ev _ := fold _ _
  cuspC := cuspC c
  cuspD := cuspD c
  swallowtail_ev A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl,
      hom_eq_of_letters_eq rfl, ?_⟩
    apply hom_ext_row
    simp only [letters_fold, ↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp,
      letters_tensorLeft_obj, letters_dualSnake_fold, List.append_nil, toFun_whiskerRight,
      letters_id, List.length_nil, toFun_tensorLeft_map, toFun_cuspD_hom, kronMat_idMat_nil,
      letters_eqToHom, letters_tensorRight_obj, toFun_whiskerLeft,
      ↓toFun_whiskerRight_of_letters_eq_nil, toFun_interchange_hom, swapMat_nil_right,
      ↓toFun_vcomp_eqToHom, letters_snake_fold, toFun_tensorRight_map, toFun_cuspC_hom, mulMat_row,
      rowMap_mulMat, toFun_id₂]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  swallowtail_coev A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl,
      hom_eq_of_letters_eq rfl, ?_⟩
    apply hom_ext_row
    simp only [letters_fold, ↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp,
      letters_tensorRight_obj, letters_dualSnake_fold, List.append_nil, toFun_whiskerLeft,
      List.length_nil, toFun_tensorRight_map, toFun_cuspD_hom, kronMat_idMat_nil, letters_eqToHom,
      letters_tensorLeft_obj, ↓toFun_whiskerRight_of_letters_eq_nil, toFun_interchange_hom,
      swapMat_nil_right, ↓toFun_vcomp_eqToHom, toFun_tensorLeft_map, toFun_cuspC_hom, mulMat_row,
      rowMap_mulMat, toFun_id₂]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  dualObj_unit := obj_eq _ _
  dualObj_tensorObj _ _ := obj_eq _ _
  coev_unit := hom_eq_of_letters_eq rfl
  ev_unit := hom_eq_of_letters_eq rfl
  coev_tensorObj _ _ := hom_eq_of_letters_eq rfl
  ev_tensorObj _ _ := hom_eq_of_letters_eq rfl
  cuspC_unit := ⟨hom_eq_of_letters_eq rfl, rfl⟩
  cuspD_unit := ⟨hom_eq_of_letters_eq rfl, rfl⟩
  cuspC_tensorObj A X := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    apply hom_ext_row
    simp only [letters_snake_fold, toFun_cuspC_hom, ↓toFun_eqToHom_vcomp, toFun_vcomp, letters_comp,
      letters_eqToHom, letters_tensorLeft_obj, letters_fold, List.append_nil,
      letters_tensorRight_obj, toFun_whiskerLeft, List.length_nil,
      ↓toFun_whiskerRight_of_letters_eq_nil, toFun_tensorLeft_map, toFun_tensorRight_map,
      toFun_interchange_hom, swapMat_nil_right, kronMat_idMat_nil, letters_id, toFun_whiskerRight,
      ↓toFun_vcomp_eqToHom, mulMat_row, rowMap_mulMat]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  cuspD_tensorObj A X := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    apply hom_ext_row
    simp only [letters_comp, letters_eqToHom, letters_id, List.append_nil, toFun_whiskerLeft,
      List.length_nil, ↓toFun_whiskerRight_of_letters_eq_nil, toFun_cuspD_hom, kronMat_idMat_nil,
      ↓toFun_eqToHom_vcomp, toFun_vcomp, letters_tensorRight_obj, letters_dualSnake_fold,
      letters_tensorLeft_obj, toFun_whiskerRight, toFun_tensorRight_map, toFun_tensorLeft_map,
      ↓toFun_vcomp_eqToHom, letters_fold, toFun_interchange_hom, swapMat_nil_right, mulMat_row,
      rowMap_mulMat]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  dualObj_dualObj _ := obj_eq _ _
  dual_ev _ := hom_eq_of_letters_eq rfl
  mate_cuspD A := by
    refine ⟨hom_eq_of_letters_eq rfl, hom_eq_of_letters_eq rfl, ?_⟩
    apply Hom.ext
    funext u v
    rw [toFun_planarMonoidal_conjugateEquiv_apply, toFun_eqToHom_vcomp, toFun_vcomp_eqToHom,
      toFun_cuspC_hom, toFun_cuspD_hom, idMat_nil_dualIx]
  twist_eq {A X} f := by
    obtain ⟨θ, hθ⟩ := exists_isRightOverTwist c (fun A => A) (fun _ => fold _ _)
      (fun _ => fold _ _) (fun _ => letters_fold _ _) (fun _ => letters_fold _ _)
      (fun _ => obj_eq _ _) (cuspC c) (cuspD c) f
    obtain ⟨θ', hθ'⟩ := exists_isRightOverTwist c (fun A => A) (fun _ => fold _ _)
      (fun _ => fold _ _) (fun _ => letters_fold _ _) (fun _ => letters_fold _ _)
      (fun _ => obj_eq _ _) (cuspC c) (cuspD c) ((planarMonoidal c).dual f)
    refine ⟨θ, θ', hom_eq_of_letters_eq ?_, hom_eq_of_letters_eq ?_, hθ, hθ', ?_⟩
    · rw [letters_leftMate_fold, letters_planarMonoidal_dual, letters_rightMate_fold,
        letters_planarMonoidal_dual, dualLetters_dualLetters]
    · rw [letters_rightMate_fold, letters_planarMonoidal_dual, letters_leftMate_fold,
        letters_planarMonoidal_dual, dualLetters_dualLetters]
    · apply Hom.ext
      funext u v
      rw [toFun_eqToHom_vcomp, toFun_vcomp_eqToHom, toFun_planarMonoidal_conjugateEquiv_apply,
        toFun_of_isRightOverTwist_apply c _ _ _ (fun _ => letters_fold _ _)
          (fun _ => letters_fold _ _) _ _ _ (toFun_cuspC_inv c) (toFun_cuspD_hom c) f hθ,
        toFun_of_isRightOverTwist_apply c _ _ _ (fun _ => letters_fold _ _)
          (fun _ => letters_fold _ _) _ _ _ (toFun_cuspC_inv c) (toFun_cuspD_hom c) _ hθ']
      by_cases huv : v = u
      · subst huv
        rw [deg_dualIx, Bichar.map_neg_neg]
        exact if_congr (and_congr (dualIx_mem_Ix_dual_iff (l := f)).symm (iff_of_true rfl rfl))
          rfl rfl
      · rw [if_neg fun h => huv h.2, if_neg fun h => huv (dualIx_injective h.2).symm]

end Pivotal

end GradedWords
