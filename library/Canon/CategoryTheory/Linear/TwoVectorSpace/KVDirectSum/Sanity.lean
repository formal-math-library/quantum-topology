import Canon.CategoryTheory.Linear.TwoVectorSpace.KVDirectSum
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVLinear
import Canon.Lemmas.TwoVectorSpace.MatrixCalculus
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory

universe u

namespace KV2Vect.DirectSumSanity

variable {k : Type u} [Field k]

/-- The sum of the objects `2` and `3` is the object `5`. -/
theorem directSum_rank : (directSum (⟨2⟩ : KV2Vect ℚ) ⟨3⟩).rank = 5 := rfl

/-- The sum with the zero object on the right has the same rank. -/
theorem directSum_zero_rank (X : KV2Vect k) : (directSum X zeroObj).rank = X.rank := rfl

/-- The zero object has rank `0`. -/
theorem zeroObj_rank : (zeroObj : KV2Vect k).rank = 0 := rfl

/-- The dimension of an entry of a matrix of zeros and ones: `1` where the condition holds, `0`
where it fails. -/
theorem finrank_deltaEntry (p : Prop) [Decidable p] :
    Module.finrank k (deltaEntry k p) = if p then 1 else 0 := by
  unfold deltaEntry
  by_cases h : p
  · rw [if_pos h, if_pos h]
    exact Module.finrank_self k
  · rw [if_neg h, if_neg h]
    exact Module.finrank_zero_of_subsingleton

/-- An index of the first block is never an index of the second block. -/
theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h => by
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

/-! ### The matrices of the four 1-morphisms, read off from the functors -/

/-- The functor `ι₁` has the block matrix `(1 0)`: the component of index `j` of its value on
the `i`-th simple module is one-dimensional if `j` is the `i`-th index of the first block, and
zero otherwise. -/
theorem finrank_matrix_sumInl (X Y : KV2Vect k) (i : Fin X.rank) (j : Fin (X.rank + Y.rank)) :
    Module.finrank k (Hom.matrix (sumInl X Y) i j) = if j = Fin.castAdd Y.rank i then 1 else 0 :=
  (finrank_matrix_ofMatrix _ i j).trans (finrank_deltaEntry _)

/-- The functor `ι₂` has the block matrix `(0 1)`: the component of index `j` of its value on
the `i`-th simple module is one-dimensional if `j` is the `i`-th index of the second block, and
zero otherwise. -/
theorem finrank_matrix_sumInr (X Y : KV2Vect k) (i : Fin Y.rank) (j : Fin (X.rank + Y.rank)) :
    Module.finrank k (Hom.matrix (sumInr X Y) i j) = if j = Fin.natAdd X.rank i then 1 else 0 :=
  (finrank_matrix_ofMatrix _ i j).trans (finrank_deltaEntry _)

/-- The functor `π₁` has the transposed block matrix of `ι₁`: it sends the `i`-th simple module
of the sum to the `j`-th simple module of `X` if `i` is the `j`-th index of the first block, and
kills the simple modules of the second block. -/
theorem finrank_matrix_sumFst (X Y : KV2Vect k) (i : Fin (X.rank + Y.rank)) (j : Fin X.rank) :
    Module.finrank k (Hom.matrix (sumFst X Y) i j) = if i = Fin.castAdd Y.rank j then 1 else 0 :=
  (finrank_matrix_ofMatrix _ i j).trans (finrank_deltaEntry _)

/-- The functor `π₂` has the transposed block matrix of `ι₂`: it sends the `i`-th simple module
of the sum to the `j`-th simple module of `Y` if `i` is the `j`-th index of the second block,
and kills the simple modules of the first block. -/
theorem finrank_matrix_sumSnd (X Y : KV2Vect k) (i : Fin (X.rank + Y.rank)) (j : Fin Y.rank) :
    Module.finrank k (Hom.matrix (sumSnd X Y) i j) = if i = Fin.natAdd X.rank j then 1 else 0 :=
  (finrank_matrix_ofMatrix _ i j).trans (finrank_deltaEntry _)

/-- Over `ℂ`, the inclusion `ι₁ : 1 ⟶ 1 ⊞ 2` has the matrix `(1 0 0)`. -/
theorem finrank_matrix_sumInl_one_two :
    Module.finrank ℂ (Hom.matrix (sumInl (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 1) (0 : Fin 3)) = 1 ∧
      Module.finrank ℂ (Hom.matrix (sumInl (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 1) (1 : Fin 3)) = 0 ∧
      Module.finrank ℂ (Hom.matrix (sumInl (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 1) (2 : Fin 3)) = 0 :=
  ⟨(finrank_matrix_sumInl _ _ _ _).trans (if_pos (by decide)),
    (finrank_matrix_sumInl _ _ _ _).trans (if_neg (by decide)),
    (finrank_matrix_sumInl _ _ _ _).trans (if_neg (by decide))⟩

/-- Over `ℂ`, the inclusion `ι₂ : 2 ⟶ 1 ⊞ 2` has the matrix with rows `(0 1 0)` and `(0 0 1)`:
its entries at `(0, 0)`, `(0, 1)`, `(1, 1)`, `(1, 2)` have dimensions `0, 1, 0, 1`. -/
theorem finrank_matrix_sumInr_one_two :
    Module.finrank ℂ (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 2) (0 : Fin 3)) = 0 ∧
      Module.finrank ℂ (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 2) (1 : Fin 3)) = 1 ∧
      Module.finrank ℂ (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (1 : Fin 2) (1 : Fin 3)) = 0 ∧
      Module.finrank ℂ (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (1 : Fin 2) (2 : Fin 3)) = 1 :=
  ⟨(finrank_matrix_sumInr _ _ _ _).trans (if_neg (by decide)),
    (finrank_matrix_sumInr _ _ _ _).trans (if_pos (by decide)),
    (finrank_matrix_sumInr _ _ _ _).trans (if_neg (by decide)),
    (finrank_matrix_sumInr _ _ _ _).trans (if_pos (by decide))⟩

/-- Over `ℂ`, the projection `π₁ : 1 ⊞ 2 ⟶ 1` has the column matrix `(1 0 0)ᵀ`. -/
theorem finrank_matrix_sumFst_one_two :
    Module.finrank ℂ (Hom.matrix (sumFst (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 3) (0 : Fin 1)) = 1 ∧
      Module.finrank ℂ (Hom.matrix (sumFst (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (1 : Fin 3) (0 : Fin 1)) = 0 ∧
      Module.finrank ℂ (Hom.matrix (sumFst (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (2 : Fin 3) (0 : Fin 1)) = 0 :=
  ⟨(finrank_matrix_sumFst _ _ _ _).trans (if_pos (by decide)),
    (finrank_matrix_sumFst _ _ _ _).trans (if_neg (by decide)),
    (finrank_matrix_sumFst _ _ _ _).trans (if_neg (by decide))⟩

/-- Over `ℂ`, the projection `π₂ : 1 ⊞ 2 ⟶ 2` has the matrix with rows `(0 0)`, `(1 0)`,
`(0 1)`: its entries at `(0, 0)`, `(1, 0)`, `(2, 0)`, `(2, 1)` have dimensions `0, 1, 0, 1`. -/
theorem finrank_matrix_sumSnd_one_two :
    Module.finrank ℂ (Hom.matrix (sumSnd (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (0 : Fin 3) (0 : Fin 2)) = 0 ∧
      Module.finrank ℂ (Hom.matrix (sumSnd (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (1 : Fin 3) (0 : Fin 2)) = 1 ∧
      Module.finrank ℂ (Hom.matrix (sumSnd (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (2 : Fin 3) (0 : Fin 2)) = 0 ∧
      Module.finrank ℂ (Hom.matrix (sumSnd (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) (2 : Fin 3) (1 : Fin 2)) = 1 :=
  ⟨(finrank_matrix_sumSnd _ _ _ _).trans (if_neg (by decide)),
    (finrank_matrix_sumSnd _ _ _ _).trans (if_pos (by decide)),
    (finrank_matrix_sumSnd _ _ _ _).trans (if_neg (by decide)),
    (finrank_matrix_sumSnd _ _ _ _).trans (if_pos (by decide))⟩

/-! ### The laws of a direct sum (Douglas–Reutter, Definition 1.1.2) -/

/-- **`π₁ ι₁` has the matrix of the identity of `X`**: every entry of the matrix of the
composite `X ⟶ X ⊞ Y ⟶ X` has the dimension of the same entry of the matrix of `𝟙 X`. -/
theorem finrank_matrix_sumInl_sumFst (X Y : KV2Vect k) (i j : Fin X.rank) :
    Module.finrank k (Hom.matrix (sumInl X Y ≫ sumFst X Y) i j) =
      Module.finrank k (Hom.matrix (𝟙 X : X ⟶ X) i j) := by
  rw [finrank_matrix_id]
  unfold sumInl sumFst
  rw [finrank_matrix_comp_ofMatrix]
  simp only [finrank_deltaEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.castAdd_inj]

/-- **`π₂ ι₂` has the matrix of the identity of `Y`**: every entry of the matrix of the
composite `Y ⟶ X ⊞ Y ⟶ Y` has the dimension of the same entry of the matrix of `𝟙 Y`. -/
theorem finrank_matrix_sumInr_sumSnd (X Y : KV2Vect k) (i j : Fin Y.rank) :
    Module.finrank k (Hom.matrix (sumInr X Y ≫ sumSnd X Y) i j) =
      Module.finrank k (Hom.matrix (𝟙 Y : Y ⟶ Y) i j) := by
  rw [finrank_matrix_id]
  unfold sumInr sumSnd
  rw [finrank_matrix_comp_ofMatrix]
  simp only [finrank_deltaEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.natAdd_inj]

open ModuleCat in
/-- `π₁ ι₁` keeps the dimension of every component of every module over `kᵐ`, not only of the
simple ones. -/
theorem finrank_component_sumInl_sumFst (X Y : KV2Vect k) (V : X.Carrier) (j : Fin X.rank) :
    Module.finrank k ((component X j).obj ((sumInl X Y ≫ sumFst X Y).functor.obj V)) =
      Module.finrank k ((component X j).obj V) := by
  unfold sumInl sumFst
  rw [finrank_component_comp_ofMatrix]
  simp only [finrank_deltaEntry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.castAdd_inj, Finset.sum_ite_eq]

open ModuleCat in
/-- `π₂ ι₂` keeps the dimension of every component of every module over `kⁿ`. -/
theorem finrank_component_sumInr_sumSnd (X Y : KV2Vect k) (V : Y.Carrier) (j : Fin Y.rank) :
    Module.finrank k ((component Y j).obj ((sumInr X Y ≫ sumSnd X Y).functor.obj V)) =
      Module.finrank k ((component Y j).obj V) := by
  unfold sumInr sumSnd
  rw [finrank_component_comp_ofMatrix]
  simp only [finrank_deltaEntry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fin.natAdd_inj, Finset.sum_ite_eq]

/-- Over `ℂ`, for `1 ⊞ 2`: the composite `π₁ ι₁` is the `1 × 1` matrix `(ℂ)`. -/
theorem finrank_matrix_sumInl_sumFst_one_two :
    Module.finrank ℂ
      (Hom.matrix (sumInl (⟨1⟩ : KV2Vect ℂ) ⟨2⟩ ≫ sumFst ⟨1⟩ ⟨2⟩) (0 : Fin 1) (0 : Fin 1)) = 1 :=
  (finrank_matrix_sumInl_sumFst _ _ _ _).trans
    ((finrank_matrix_id _ _ _).trans (if_pos rfl))

/-- Over `ℂ`, for `1 ⊞ 2`: the composite `π₂ ι₂` is the `2 × 2` identity matrix (entries
`(0, 0)`, `(0, 1)`, `(1, 1)` of dimensions `1, 0, 1`). -/
theorem finrank_matrix_sumInr_sumSnd_one_two :
    Module.finrank ℂ
        (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩ ≫ sumSnd ⟨1⟩ ⟨2⟩) (0 : Fin 2) (0 : Fin 2)) = 1 ∧
      Module.finrank ℂ
        (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩ ≫ sumSnd ⟨1⟩ ⟨2⟩) (0 : Fin 2) (1 : Fin 2)) = 0 ∧
      Module.finrank ℂ
        (Hom.matrix (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩ ≫ sumSnd ⟨1⟩ ⟨2⟩) (1 : Fin 2) (1 : Fin 2)) = 1 :=
  ⟨(finrank_matrix_sumInr_sumSnd _ _ _ _).trans
      ((finrank_matrix_id _ _ _).trans (if_pos rfl)),
    (finrank_matrix_sumInr_sumSnd _ _ _ _).trans
      ((finrank_matrix_id _ _ _).trans (if_neg (by decide))),
    (finrank_matrix_sumInr_sumSnd _ _ _ _).trans
      ((finrank_matrix_id _ _ _).trans (if_pos rfl))⟩

/-- **`ι₁ π₁ ⊕ ι₂ π₂` has the matrix of the identity of `X ⊞ Y`**: in every entry the dimensions
of the matrices of the two composites `X ⊞ Y ⟶ X ⟶ X ⊞ Y` and `X ⊞ Y ⟶ Y ⟶ X ⊞ Y` add up to the
dimension of the entry of the matrix of the identity. -/
theorem finrank_matrix_sumFst_sumInl_add (X Y : KV2Vect k) (i j : Fin (X.rank + Y.rank)) :
    Module.finrank k (Hom.matrix (sumFst X Y ≫ sumInl X Y) i j) +
        Module.finrank k (Hom.matrix (sumSnd X Y ≫ sumInr X Y) i j) =
      Module.finrank k
        (Hom.matrix (𝟙 (directSum X Y) : directSum X Y ⟶ directSum X Y) i j) := by
  rw [finrank_matrix_id]
  unfold sumInl sumFst sumInr sumSnd
  rw [finrank_matrix_comp_ofMatrix, finrank_matrix_comp_ofMatrix]
  simp only [finrank_deltaEntry]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.castAdd_inj, castAdd_ne_natAdd, if_false, zero_mul, Finset.sum_const_zero,
      add_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, eq_comm]
  | right i =>
    simp only [Fin.natAdd_inj, (castAdd_ne_natAdd _ _).symm, if_false, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, eq_comm]

/-- **`π₂ ι₁` is a zero 1-morphism**: the composite `X ⟶ X ⊞ Y ⟶ Y` is a zero object of the
hom-category `X ⟶ Y` (it sends every module to a zero module). -/
theorem isZero_sumInl_sumSnd (X Y : KV2Vect k) : Limits.IsZero (sumInl X Y ≫ sumSnd X Y) := by
  refine isZero_of_forall_isZero_obj _ fun V =>
    isZero_of_finrank_component_eq_zero _ _ fun j => ?_
  unfold sumInl sumSnd
  rw [finrank_component_comp_ofMatrix]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [finrank_deltaEntry]
  by_cases hl : l = Fin.natAdd X.rank j
  · subst hl
    simp only [(castAdd_ne_natAdd _ _).symm, if_false, mul_zero, Finset.sum_const_zero, zero_mul]
  · rw [if_neg hl, mul_zero]

/-- **`π₁ ι₂` is a zero 1-morphism**: the composite `Y ⟶ X ⊞ Y ⟶ X` is a zero object of the
hom-category `Y ⟶ X`. -/
theorem isZero_sumInr_sumFst (X Y : KV2Vect k) : Limits.IsZero (sumInr X Y ≫ sumFst X Y) := by
  refine isZero_of_forall_isZero_obj _ fun V =>
    isZero_of_finrank_component_eq_zero _ _ fun j => ?_
  unfold sumInr sumFst
  rw [finrank_component_comp_ofMatrix]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [finrank_deltaEntry]
  by_cases hl : l = Fin.castAdd Y.rank j
  · subst hl
    simp only [castAdd_ne_natAdd, if_false, mul_zero, Finset.sum_const_zero, zero_mul]
  · rw [if_neg hl, mul_zero]

/-- Non-degeneracy, over `ℂ` for `1 ⊞ 2`: the composite `π₁ ι₁` is not a zero 1-morphism, in
contrast with `π₂ ι₁` (`isZero_sumInl_sumSnd`). -/
theorem not_isZero_sumInl_sumFst_one_two :
    ¬ Limits.IsZero (sumInl (⟨1⟩ : KV2Vect ℂ) ⟨2⟩ ≫ sumFst ⟨1⟩ ⟨2⟩) := fun h =>
  one_ne_zero (finrank_matrix_sumInl_sumFst_one_two.symm.trans
    (finrank_matrix_eq_zero_of_isZero _ h _ _))

/-- Non-degeneracy, over `ℂ` for `1 ⊞ 2`: the two inclusions are not zero 1-morphisms and the
two projections are not zero 1-morphisms. -/
theorem not_isZero_inclusions_projections_one_two :
    ¬ Limits.IsZero (sumInl (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) ∧
      ¬ Limits.IsZero (sumInr (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) ∧
      ¬ Limits.IsZero (sumFst (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) ∧
      ¬ Limits.IsZero (sumSnd (⟨1⟩ : KV2Vect ℂ) ⟨2⟩) :=
  ⟨fun h => one_ne_zero (finrank_matrix_sumInl_one_two.1.symm.trans
      (finrank_matrix_eq_zero_of_isZero _ h _ _)),
    fun h => one_ne_zero (finrank_matrix_sumInr_one_two.2.1.symm.trans
      (finrank_matrix_eq_zero_of_isZero _ h _ _)),
    fun h => one_ne_zero (finrank_matrix_sumFst_one_two.1.symm.trans
      (finrank_matrix_eq_zero_of_isZero _ h _ _)),
    fun h => one_ne_zero (finrank_matrix_sumSnd_one_two.2.1.symm.trans
      (finrank_matrix_eq_zero_of_isZero _ h _ _))⟩

/-! ### The zero object -/

/-- Every module over `k⁰` is a zero object. -/
theorem isZero_carrier_zeroObj (M : (zeroObj : KV2Vect k).Carrier) : Limits.IsZero M := by
  have : Subsingleton M := Module.subsingleton (Fin 0 → k) M
  refine ⟨fun N => ⟨⟨0⟩, fun f => ?_⟩, fun N => ⟨⟨0⟩, fun f => ?_⟩⟩
  · ext x; simp [Subsingleton.elim x 0]
  · ext x; exact Subsingleton.elim (α := M) _ _

/-- **`zeroObj` is a zero object**: its identity 1-morphism is a zero object of the hom-category
`0 ⟶ 0` (the form `IsZero (𝟙 Z)` asked by `HasFiniteDirectSums.exists_isZero`). -/
theorem isZero_id_zeroObj : Limits.IsZero (𝟙 (zeroObj : KV2Vect k)) :=
  isZero_of_forall_isZero_obj _ isZero_carrier_zeroObj

/-- The object `2` of `Vect₂` over `ℚ`. -/
def two : KV2Vect ℚ := ⟨2⟩

/-- Non-degeneracy: the object `2` over `ℚ` is not a zero object (its identity 1-morphism is not
a zero object of the hom-category), in contrast with `isZero_id_zeroObj`. -/
theorem not_isZero_id_two : ¬ Limits.IsZero (𝟙 two) := fun h =>
  one_ne_zero (((finrank_matrix_id two (0 : Fin 2) (0 : Fin 2)).trans
    (if_pos rfl)).symm.trans (finrank_matrix_eq_zero_of_isZero _ h _ _))

end KV2Vect.DirectSumSanity
