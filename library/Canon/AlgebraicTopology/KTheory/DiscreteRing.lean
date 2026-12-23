import Canon.AlgebraicTopology.Spectrum.SModule.CellularChains
import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin

open CategoryTheory MonoidalCategory

universe u v w

namespace Matrix

/-- The category of matrices over `R` under block sum: objects `n ∈ ℕ`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
structure BlockCategory (R : Type u) : Type where
  /-- The object `n`, standing for the left `R`-module `Rⁿ` of row vectors. -/
  mk ::
  /-- The rank `n`. -/
  len : ℕ

variable (R : Type u) [Ring R]

/-- Morphisms `n → m` are `n × m` matrices, composition `f ≫ g = f * g`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : Category.{u} (BlockCategory R) where
  Hom m n := Matrix (Fin m.len) (Fin n.len) R
  id _ := 1
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

variable {R} in
/-- The block sum `A ⊕ B = [[A, 0], [0, B]]`, indexed by `Fin (a + b)`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def blockSum {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) :
    Matrix (Fin (a + b)) (Fin (c + d)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The sum `n ⊕ m = n + m` on objects.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def BlockCategory.sum (X Y : BlockCategory R) : BlockCategory R := ⟨X.len + Y.len⟩

namespace BlockCategory

variable {R}

/-- A morphism `X ⟶ Y` as the `X.len × Y.len` matrix it is.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def toMatrix {X Y : BlockCategory R} (f : X ⟶ Y) : Matrix (Fin X.len) (Fin Y.len) R := f

/-- An `X.len × Y.len` matrix as a morphism `X ⟶ Y`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def ofMatrix {X Y : BlockCategory R} (A : Matrix (Fin X.len) (Fin Y.len) R) : X ⟶ Y := A

/-- Morphisms `X ⟶ Y` are the `X.len × Y.len` matrices.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def homEquiv (X Y : BlockCategory R) : (X ⟶ Y) ≃ Matrix (Fin X.len) (Fin Y.len) R where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv _ := rfl
  right_inv _ := rfl

/-- Auxiliary lemma `toMatrix_ofMatrix`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem toMatrix_ofMatrix {X Y : BlockCategory R} (A : Matrix (Fin X.len) (Fin Y.len) R) :
    toMatrix (ofMatrix (X := X) (Y := Y) A) = A := rfl

/-- Lemma `ofMatrix_toMatrix`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem ofMatrix_toMatrix {X Y : BlockCategory R} (f : X ⟶ Y) : ofMatrix (toMatrix f) = f :=
  rfl

/-- Plumbing lemma `hom_ext`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[ext] theorem hom_ext {X Y : BlockCategory R} {f g : X ⟶ Y}
    (h : ∀ i j, toMatrix f i j = toMatrix g i j) : f = g :=
  Matrix.ext h

/-- The lemma `toMatrix_id`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem toMatrix_id (X : BlockCategory R) : toMatrix (𝟙 X) = 1 := rfl

/-- Plumbing lemma `toMatrix_comp`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem toMatrix_comp {X Y Z : BlockCategory R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toMatrix (f ≫ g) = toMatrix f * toMatrix g := rfl

/-- `toMatrix_eqToHom`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem toMatrix_eqToHom {X Y : BlockCategory R} (h : X = Y) :
    toMatrix (eqToHom h) = (finCongr (congrArg len h)).toPEquiv.toMatrix := by
  subst h
  simp only [eqToHom_refl, toMatrix_id, finCongr_refl, Equiv.toPEquiv_refl,
    PEquiv.toMatrix_refl]

end BlockCategory

section BlockSum

variable {R}

/-- The lemma `blockSum_apply`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_apply {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R)
    (i : Fin (a + b)) (j : Fin (c + d)) :
    blockSum A B i j = if hi : (i : ℕ) < a then (if hj : (j : ℕ) < c then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else (if hj : (j : ℕ) < c then 0 else B ⟨i - a, by omega⟩ ⟨j - c, by omega⟩) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [blockSum, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, zero_apply, Fin.val_castAdd, Fin.val_natAdd,
      Fin.is_lt, ↓reduceDIte, add_lt_iff_neg_left, not_lt_zero, add_tsub_cancel_left, Fin.eta]

/-- Plumbing lemma `blockSum_one_one`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_one_one (a b : ℕ) :
    blockSum (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  rw [blockSum, fromBlocks_one, submatrix_one_equiv]

/-- `blockSum_mul`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R)
    (A' : Matrix (Fin c) (Fin e) R) (B' : Matrix (Fin d) (Fin f) R) :
    blockSum A B * blockSum A' B' = blockSum (A * A') (B * B') := by
  rw [blockSum, blockSum, blockSum, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]

end BlockSum

namespace BlockCategory

/-- The symmetry `τ_{n,m} : n + m → m + n`, the permutation matrix of the shuffle
`χ_{n,m}` (`finAddFlip`, moving the first block past the second).
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def shuffle (X Y : BlockCategory R) : X.sum R Y ⟶ Y.sum R X :=
  (finAddFlip : Fin (X.len + Y.len) ≃ Fin (Y.len + X.len)).toPEquiv.toMatrix

/-- The strict sum on `BlockCategory R`: `n ⊕ m = n + m`, `A ⊕ B = blockSum A B`,
associator and unitors the identities (`eqToIso`).
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : MonoidalCategoryStruct (BlockCategory R) where
  tensorObj X Y := X.sum R Y
  whiskerLeft X _ _ f := blockSum (1 : Matrix (Fin X.len) (Fin X.len) R) f
  whiskerRight f Y := blockSum f (1 : Matrix (Fin Y.len) (Fin Y.len) R)
  tensorHom f g := blockSum f g
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (congrArg mk (Nat.add_assoc X.len Y.len Z.len))
  leftUnitor X := eqToIso (congrArg mk (Nat.zero_add X.len))
  rightUnitor X := eqToIso rfl

section StructurePlumbing

variable {R}

/-- The lemma `tensorObj_len`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem tensorObj_len (X Y : BlockCategory R) : (X ⊗ Y).len = X.len + Y.len := rfl

/-- The lemma `tensorUnit_len`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem tensorUnit_len : (𝟙_ (BlockCategory R)).len = 0 := rfl

/-- Lemma `toMatrix_tensorHom`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem toMatrix_tensorHom {X Y X' Y' : BlockCategory R} (f : X ⟶ Y) (g : X' ⟶ Y') :
    toMatrix (f ⊗ₘ g) = blockSum (toMatrix f) (toMatrix g) := rfl

/-- The lemma `toMatrix_whiskerLeft`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem toMatrix_whiskerLeft (X : BlockCategory R) {Y Y' : BlockCategory R} (f : Y ⟶ Y') :
    toMatrix (X ◁ f) = blockSum (1 : Matrix (Fin X.len) (Fin X.len) R) (toMatrix f) := rfl

/-- Helper (plumbing lemma) `toMatrix_whiskerRight`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
@[simp] theorem toMatrix_whiskerRight {X X' : BlockCategory R} (f : X ⟶ X') (Y : BlockCategory R) :
    toMatrix (f ▷ Y) = blockSum (toMatrix f) (1 : Matrix (Fin Y.len) (Fin Y.len) R) := rfl

/-- Helper (plumbing lemma) `tensor_assoc`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem tensor_assoc (X Y Z : BlockCategory R) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  congrArg mk (Nat.add_assoc X.len Y.len Z.len)

/-- The lemma `unit_tensor`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem unit_tensor (X : BlockCategory R) : 𝟙_ (BlockCategory R) ⊗ X = X :=
  congrArg mk (Nat.zero_add X.len)

/-- The lemma `tensor_unit`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem tensor_unit (X : BlockCategory R) : X ⊗ 𝟙_ (BlockCategory R) = X := rfl

/-- Lemma `associator_hom_eq`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem associator_hom_eq (X Y Z : BlockCategory R) :
    (α_ X Y Z).hom = eqToHom (tensor_assoc X Y Z) := rfl

/-- Plumbing lemma `associator_inv_eq`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem associator_inv_eq (X Y Z : BlockCategory R) :
    (α_ X Y Z).inv = eqToHom (tensor_assoc X Y Z).symm := rfl

/-- Plumbing lemma `leftUnitor_hom_eq`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem leftUnitor_hom_eq (X : BlockCategory R) : (λ_ X).hom = eqToHom (unit_tensor X) := rfl

/-- Plumbing lemma `leftUnitor_inv_eq`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem leftUnitor_inv_eq (X : BlockCategory R) :
    (λ_ X).inv = eqToHom (unit_tensor X).symm := rfl

/-- Auxiliary lemma `rightUnitor_hom_eq`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem rightUnitor_hom_eq (X : BlockCategory R) : (ρ_ X).hom = eqToHom (tensor_unit X) := rfl

/-- Plumbing lemma `rightUnitor_inv_eq`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem rightUnitor_inv_eq (X : BlockCategory R) :
    (ρ_ X).inv = eqToHom (tensor_unit X).symm := rfl

/-- Lemma `toMatrix_shuffle`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem toMatrix_shuffle (X Y : BlockCategory R) : toMatrix (shuffle R X Y) =
    (finAddFlip : Fin (X.len + Y.len) ≃ Fin (Y.len + X.len)).toPEquiv.toMatrix := rfl

end StructurePlumbing

end BlockCategory

section BlockSum

variable {R}

/-- Plumbing lemma `finAddFlip_val`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem finAddFlip_val {m n : ℕ} (x : Fin (m + n)) :
    ((finAddFlip x : Fin (n + m)) : ℕ) = if (x : ℕ) < m then n + x else x - m := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · simp only [finAddFlip_apply_castAdd, Fin.val_natAdd, Fin.val_castAdd, Fin.is_lt, ↓reduceIte]
  · simp only [finAddFlip_apply_natAdd, Fin.val_castAdd, Fin.val_natAdd, add_lt_iff_neg_left,
      not_lt_zero, ↓reduceIte, add_tsub_cancel_left]

/-- Lemma `finAddFlip_symm_val`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem finAddFlip_symm_val {m n : ℕ} (x : Fin (n + m)) :
    (((finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm x : Fin (m + n)) : ℕ) =
      if (x : ℕ) < n then m + x else x - n := by
  have h : (finAddFlip : Fin (m + n) ≃ Fin (n + m)).symm x = finAddFlip x :=
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp only [finAddFlip_val]; split_ifs <;> omega))
  rw [h, finAddFlip_val]

/-- Auxiliary lemma `blockSumEquiv_val`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSumEquiv_val {a b c d : ℕ} (σ : Fin a ≃ Fin c) (τ : Fin b ≃ Fin d) (x : Fin (a + b)) :
    ((finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv) x : Fin (c + d)) : ℕ) =
      if h : (x : ℕ) < a then (σ ⟨x, h⟩ : ℕ) else c + (τ ⟨x - a, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
      Fin.is_lt, ↓reduceDIte, add_lt_iff_neg_left, not_lt_zero, add_tsub_cancel_left,
      Fin.eta]

/-- `finSumFinEquiv_sumMap_val`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem finSumFinEquiv_sumMap_val {a b c d : ℕ} (σ : Fin a ≃ Fin c) (τ : Fin b ≃ Fin d)
    (x : Fin (a + b)) :
    ((finSumFinEquiv (Sum.map σ τ (finSumFinEquiv.symm x)) : Fin (c + d)) : ℕ) =
      if h : (x : ℕ) < a then (σ ⟨x, h⟩ : ℕ) else c + (τ ⟨x - a, by omega⟩ : ℕ) :=
  blockSumEquiv_val σ τ x

/-- Helper (plumbing lemma) `toPEquiv_toMatrix_apply'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem toPEquiv_toMatrix_apply' {m n : ℕ} (σ : Fin m ≃ Fin n) (i : Fin m) (j : Fin n) :
    (σ.toPEquiv.toMatrix : Matrix (Fin m) (Fin n) R) i j = if (σ i : ℕ) = j then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    Fin.ext_iff]

/-- Plumbing lemma `blockSum_toPEquiv`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_toPEquiv {a b c d : ℕ} (σ : Fin a ≃ Fin c) (τ : Fin b ≃ Fin d) :
    blockSum (σ.toPEquiv.toMatrix : Matrix _ _ R) τ.toPEquiv.toMatrix =
      (finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)).toPEquiv.toMatrix := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [blockSum_apply, toPEquiv_toMatrix_apply', blockSumEquiv_val]
  split_ifs <;> first | rfl | omega

/-- `one_eq_toPEquiv`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem one_eq_toPEquiv (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R) = (Equiv.refl (Fin n)).toPEquiv.toMatrix := by
  rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- The lemma `toPEquiv_mul_toPEquiv`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem toPEquiv_mul_toPEquiv {l m n : ℕ} (σ : Fin l ≃ Fin m) (τ : Fin m ≃ Fin n) :
    (σ.toPEquiv.toMatrix : Matrix _ _ R) * τ.toPEquiv.toMatrix = (σ.trans τ).toPEquiv.toMatrix := by
  rw [Equiv.toPEquiv_trans, PEquiv.toMatrix_trans]

/-- Lemma `blockSum_assoc_mul`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_assoc_mul {a b c a' b' c' : ℕ} (A : Matrix (Fin a) (Fin a') R)
    (B : Matrix (Fin b) (Fin b') R) (C : Matrix (Fin c) (Fin c') R) :
    blockSum (blockSum A B) C * (finCongr (Nat.add_assoc a' b' c')).toPEquiv.toMatrix =
      (finCongr (Nat.add_assoc a b c)).toPEquiv.toMatrix * blockSum A (blockSum B C) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id_eq,
    blockSum_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  split_ifs <;> first | rfl | omega |
    (congr 1 <;> apply Fin.ext <;> simp only <;> omega)

/-- The lemma `blockSum_zero_left_mul`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_zero_left_mul {a a' : ℕ} (A : Matrix (Fin a) (Fin a') R) :
    blockSum (1 : Matrix (Fin 0) (Fin 0) R) A * (finCongr (Nat.zero_add a')).toPEquiv.toMatrix =
      (finCongr (Nat.zero_add a)).toPEquiv.toMatrix * A := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id_eq,
    blockSum_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  split_ifs <;> first | rfl | omega

/-- Plumbing lemma `blockSum_zero_right_mul`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_zero_right_mul {a a' : ℕ} (A : Matrix (Fin a) (Fin a') R) :
    blockSum A (1 : Matrix (Fin 0) (Fin 0) R) * (finCongr (Nat.add_zero a')).toPEquiv.toMatrix =
      (finCongr (Nat.add_zero a)).toPEquiv.toMatrix * A := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id_eq,
    blockSum_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  split_ifs <;> first | rfl | omega

/-- Plumbing lemma `blockSum_flip`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem blockSum_flip {a b a' b' : ℕ} (A : Matrix (Fin a) (Fin a') R)
    (B : Matrix (Fin b) (Fin b') R) :
    blockSum A B * (finAddFlip : Fin (a' + b') ≃ Fin (b' + a')).toPEquiv.toMatrix =
      (finAddFlip : Fin (a + b) ≃ Fin (b + a)).toPEquiv.toMatrix * blockSum B A := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply, id_eq,
    blockSum_apply, finAddFlip_val, finAddFlip_symm_val]
  split_ifs <;> first | rfl | omega |
    (rw [dif_neg (by omega)]; congr 1 <;> apply Fin.ext <;> simp only [add_tsub_cancel_left]) |
    (rw [dif_pos (by omega)]; congr 1 <;> apply Fin.ext <;> simp only [add_tsub_cancel_left])

/-- The lemma `finAddFlip_mul_finAddFlip`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem finAddFlip_mul_finAddFlip (a b : ℕ) :
    ((finAddFlip : Fin (a + b) ≃ Fin (b + a)).toPEquiv.toMatrix : Matrix _ _ R) *
      ((finAddFlip : Fin (b + a) ≃ Fin (a + b)).toPEquiv.toMatrix : Matrix _ _ R) = 1 := by
  have h : (finAddFlip : Fin (a + b) ≃ Fin (b + a)).trans finAddFlip = Equiv.refl _ := by
    ext x
    simp only [Equiv.trans_apply, finAddFlip_val, Equiv.refl_apply]
    split_ifs <;> omega
  rw [toPEquiv_mul_toPEquiv, h, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- The lemma `hexagon_forward_matrix`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem hexagon_forward_matrix (a b c : ℕ) :
    ((finCongr (Nat.add_assoc a b c)).toPEquiv.toMatrix : Matrix _ _ R) *
      ((finAddFlip : Fin (a + (b + c)) ≃ Fin (b + c + a)).toPEquiv.toMatrix *
        (finCongr (Nat.add_assoc b c a)).toPEquiv.toMatrix) =
    blockSum (finAddFlip : Fin (a + b) ≃ Fin (b + a)).toPEquiv.toMatrix
        (1 : Matrix (Fin c) (Fin c) R) *
      ((finCongr (Nat.add_assoc b a c)).toPEquiv.toMatrix *
        blockSum (1 : Matrix (Fin b) (Fin b) R)
          (finAddFlip : Fin (a + c) ≃ Fin (c + a)).toPEquiv.toMatrix) := by
  rw [one_eq_toPEquiv, one_eq_toPEquiv, blockSum_toPEquiv, blockSum_toPEquiv,
    toPEquiv_mul_toPEquiv, toPEquiv_mul_toPEquiv, toPEquiv_mul_toPEquiv, toPEquiv_mul_toPEquiv]
  congr 2
  ext x
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finCongr_apply, Fin.val_cast,
    finAddFlip_val, finSumFinEquiv_sumMap_val, Equiv.refl_apply, Fin.val_mk]
  split_ifs <;> omega

/-- Auxiliary lemma `hexagon_reverse_matrix`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem hexagon_reverse_matrix (a b c : ℕ) :
    ((finCongr (Nat.add_assoc a b c).symm).toPEquiv.toMatrix : Matrix _ _ R) *
      ((finAddFlip : Fin (a + b + c) ≃ Fin (c + (a + b))).toPEquiv.toMatrix *
        (finCongr (Nat.add_assoc c a b).symm).toPEquiv.toMatrix) =
    blockSum (1 : Matrix (Fin a) (Fin a) R)
        (finAddFlip : Fin (b + c) ≃ Fin (c + b)).toPEquiv.toMatrix *
      ((finCongr (Nat.add_assoc a c b).symm).toPEquiv.toMatrix *
        blockSum (finAddFlip : Fin (a + c) ≃ Fin (c + a)).toPEquiv.toMatrix
          (1 : Matrix (Fin b) (Fin b) R)) := by
  rw [one_eq_toPEquiv, one_eq_toPEquiv, blockSum_toPEquiv, blockSum_toPEquiv,
    toPEquiv_mul_toPEquiv, toPEquiv_mul_toPEquiv, toPEquiv_mul_toPEquiv, toPEquiv_mul_toPEquiv]
  congr 2
  ext x
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finCongr_apply, Fin.val_cast,
    finAddFlip_val, finSumFinEquiv_sumMap_val, Equiv.refl_apply, Fin.val_mk]
  split_ifs <;> omega

end BlockSum

namespace BlockCategory

variable {R}

section WhiskerPlumbing

/-- Lemma `whiskerLeft_eqToHom'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem whiskerLeft_eqToHom' (X : BlockCategory R) {Y Y' : BlockCategory R} (h : Y = Y') :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by
  subst h; exact blockSum_one_one X.len Y.len

/-- Plumbing lemma `eqToHom_whiskerRight'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem eqToHom_whiskerRight' {X X' : BlockCategory R} (h : X = X') (Y : BlockCategory R) :
    eqToHom h ▷ Y = eqToHom (congrArg (· ⊗ Y) h) := by
  subst h; exact blockSum_one_one X.len Y.len

end WhiskerPlumbing

/-- `(BlockCategory R, ⊕)` is a monoidal category.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : MonoidalCategory (BlockCategory R) where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    have h := blockSum_mul (R := R) f (1 : Matrix (Fin X₂.len) (Fin X₂.len) R)
      (1 : Matrix (Fin Y₁.len) (Fin Y₁.len) R) g
    rw [Matrix.mul_one, Matrix.one_mul] at h
    exact h.symm
  id_tensorHom_id X Y := blockSum_one_one X.len Y.len
  tensorHom_comp_tensorHom f g f' g' := blockSum_mul f g f' g'
  whiskerLeft_id X Y := blockSum_one_one X.len Y.len
  id_whiskerRight X Y := blockSum_one_one X.len Y.len
  associator_naturality f g h := by
    rw [associator_hom_eq, associator_hom_eq]
    change _ * toMatrix (eqToHom _) = toMatrix (eqToHom _) * _
    rw [toMatrix_eqToHom, toMatrix_eqToHom]
    exact blockSum_assoc_mul f g h
  leftUnitor_naturality f := by
    rw [leftUnitor_hom_eq, leftUnitor_hom_eq]
    change _ * toMatrix (eqToHom _) = toMatrix (eqToHom _) * _
    rw [toMatrix_eqToHom, toMatrix_eqToHom]
    exact blockSum_zero_left_mul f
  rightUnitor_naturality f := by
    rw [rightUnitor_hom_eq, rightUnitor_hom_eq]
    change _ * toMatrix (eqToHom _) = toMatrix (eqToHom _) * _
    rw [toMatrix_eqToHom, toMatrix_eqToHom]
    exact blockSum_zero_right_mul f
  pentagon W X Y Z := by
    simp only [associator_hom_eq, whiskerLeft_eqToHom', eqToHom_whiskerRight', eqToHom_trans]
  triangle X Y := by
    simp only [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, whiskerLeft_eqToHom',
      eqToHom_whiskerRight', eqToHom_trans]

/-- The symmetry `τ_{X,Y} = shuffle X Y` of `BlockCategory R`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : SymmetricCategory (BlockCategory R) where
  braiding X Y := ⟨shuffle R X Y, shuffle R Y X, finAddFlip_mul_finAddFlip X.len Y.len,
    finAddFlip_mul_finAddFlip Y.len X.len⟩
  braiding_naturality_right X _ _ f := blockSum_flip (1 : Matrix (Fin X.len) (Fin X.len) R) f
  braiding_naturality_left f Z := blockSum_flip f (1 : Matrix (Fin Z.len) (Fin Z.len) R)
  hexagon_forward X Y Z := by
    rw [associator_hom_eq, associator_hom_eq, associator_hom_eq]
    change toMatrix (eqToHom _) * (_ * toMatrix (eqToHom _)) =
      _ * (toMatrix (eqToHom _) * _)
    rw [toMatrix_eqToHom, toMatrix_eqToHom, toMatrix_eqToHom]
    exact hexagon_forward_matrix X.len Y.len Z.len
  hexagon_reverse X Y Z := by
    rw [associator_inv_eq, associator_inv_eq, associator_inv_eq]
    change toMatrix (eqToHom _) * (_ * toMatrix (eqToHom _)) =
      _ * (toMatrix (eqToHom _) * _)
    rw [toMatrix_eqToHom, toMatrix_eqToHom, toMatrix_eqToHom]
    exact hexagon_reverse_matrix X.len Y.len Z.len
  symmetry X Y := finAddFlip_mul_finAddFlip X.len Y.len

/-- `BlockCategory R` is permutative (strictly associative and unital).
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : PermutativeCategory (BlockCategory R) where
  tensor_assoc := tensor_assoc
  associator_hom _ _ _ := rfl
  unit_tensor := unit_tensor
  leftUnitor_hom _ := rfl
  tensor_unit := tensor_unit
  rightUnitor_hom _ := rfl

end BlockCategory

/-- The morphisms of `Gl(R)`: invertible matrices `n → m` with `n = m`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
def GLCategory.prop : MorphismProperty (BlockCategory R) := fun X Y f => IsIso f ∧ X.len = Y.len

/-- `Gl(R)`'s morphisms contain the identities and are closed under composition.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : (GLCategory.prop R).IsMultiplicative where
  id_mem _ := ⟨inferInstance, rfl⟩
  comp_mem _ _ hf hg := ⟨have := hf.1; have := hg.1; inferInstance, hf.2.trans hg.2⟩

/-- `Gl(R)`'s morphisms are stable under `⊕`, associators, unitors and shuffles.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance : (GLCategory.prop R).IsStableUnderBraiding where
  whiskerLeft X _ _ _ hg := ⟨have := hg.1; inferInstance, congrArg (X.len + ·) hg.2⟩
  whiskerRight _ hf Y := ⟨have := hf.1; inferInstance, congrArg (· + Y.len) hf.2⟩
  associator_hom_mem X Y Z := ⟨inferInstance, Nat.add_assoc X.len Y.len Z.len⟩
  associator_inv_mem X Y Z := ⟨inferInstance, (Nat.add_assoc X.len Y.len Z.len).symm⟩
  leftUnitor_hom_mem X := ⟨inferInstance, Nat.zero_add X.len⟩
  leftUnitor_inv_mem X := ⟨inferInstance, (Nat.zero_add X.len).symm⟩
  rightUnitor_hom_mem _ := ⟨inferInstance, rfl⟩
  rightUnitor_inv_mem _ := ⟨inferInstance, rfl⟩
  braiding_hom_mem X Y := ⟨inferInstance, Nat.add_comm X.len Y.len⟩
  braiding_inv_mem X Y := ⟨inferInstance, Nat.add_comm Y.len X.len⟩

/-- The category `Gl(R)`: objects `n ≥ 0`, morphisms `Gl(n, n) = GLₙ(R)` (invertible `n × n`
matrices acting on row vectors, `f ≫ g = f * g`) and none between `n ≠ m`. It is permutative
(instances below): sum `n + m` and `blockSum A B`, symmetry `BlockCategory.shuffle`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
abbrev GLCategory : Type := WideSubcategory (GLCategory.prop R)

end Matrix

namespace CategoryTheory.PermutativeCategory

section WideSubcategoryPlumbing

/-- A wide subcategory of a permutative category closed under the symmetric monoidal
structure is permutative.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
theorem wideSubcategory {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [PermutativeCategory C] (P : MorphismProperty C) [P.IsStableUnderBraiding] :
    PermutativeCategory (WideSubcategory P) :=
  have e {X Y : WideSubcategory P} (h : X = Y) :
      (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by subst h; rfl
  { tensor_assoc X Y Z := congrArg WideSubcategory.mk (tensor_assoc X.obj Y.obj Z.obj)
    associator_hom X Y Z := by ext; exact (associator_hom _ _ _).trans (e _).symm
    unit_tensor X := congrArg WideSubcategory.mk (unit_tensor X.obj)
    leftUnitor_hom X := by ext; exact (leftUnitor_hom _).trans (e _).symm
    tensor_unit X := congrArg WideSubcategory.mk (tensor_unit X.obj)
    rightUnitor_hom X := by ext; exact (rightUnitor_hom _).trans (e _).symm }

end WideSubcategoryPlumbing

end CategoryTheory.PermutativeCategory

/-- `Gl(R)` is a permutative category: the structure of `BlockCategory R` restricted to `Gl(R)`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of Gl(R).
Catalogue: ht-con-permutative-category-gl-r-of-general-linear-groups-of-a-ring. -/
instance (R : Type u) [Ring R] : PermutativeCategory (Matrix.GLCategory R) :=
  PermutativeCategory.wideSubcategory _

namespace Matrix.BlockCategory

open Idempotents BraidedCategory

variable {R : Type u} [Ring R]

section TensorHomPlumbing

/-- The lemma `tensorHom_assoc'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem tensorHom_assoc' {X Y Z X' Y' Z' : BlockCategory R} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : ((f ⊗ₘ g) ⊗ₘ h) ≫ eqToHom (tensor_assoc X' Y' Z') =
      eqToHom (tensor_assoc X Y Z) ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  associator_naturality f g h

/-- Lemma `tensorHom_unit_left'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem tensorHom_unit_left' {X Y : BlockCategory R} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (BlockCategory R)) ⊗ₘ f) ≫ eqToHom (unit_tensor Y) = eqToHom (unit_tensor X) ≫ f := by
  rw [id_tensorHom]; exact leftUnitor_naturality f

/-- The lemma `tensorHom_unit_right'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem tensorHom_unit_right' {X Y : BlockCategory R} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (BlockCategory R))) ≫ eqToHom (tensor_unit Y) = eqToHom (tensor_unit X) ≫ f := by
  rw [tensorHom_id]; exact rightUnitor_naturality f

end TensorHomPlumbing

/-- Helper (plumbing).
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
instance : MonoidalCategoryStruct (Karoubi (BlockCategory R)) where
  tensorObj P Q := ⟨P.X ⊗ Q.X, P.p ⊗ₘ Q.p, by rw [tensorHom_comp_tensorHom, P.idem, Q.idem]⟩
  whiskerLeft P _ _ f := ⟨P.p ⊗ₘ f.f, by
    simp only [tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.comp_p, P.idem]⟩
  whiskerRight f Q := ⟨f.f ⊗ₘ Q.p, by
    simp only [tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.comp_p, Q.idem]⟩
  tensorHom f g := ⟨f.f ⊗ₘ g.f, by
    simp only [tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.comp_p]⟩
  tensorUnit := ⟨𝟙_ _, 𝟙 _, Category.id_comp _⟩
  associator P Q S := eqToIso (Karoubi.ext (tensor_assoc P.X Q.X S.X)
    (tensorHom_assoc' P.p Q.p S.p))
  leftUnitor P := eqToIso (Karoubi.ext (unit_tensor P.X) (tensorHom_unit_left' P.p))
  rightUnitor P := eqToIso (Karoubi.ext (tensor_unit P.X) (tensorHom_unit_right' P.p))

section KaroubiPlumbing

/-- Helper (plumbing lemma) `karoubi_tensor_assoc`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_tensor_assoc (P Q S : Karoubi (BlockCategory R)) : (P ⊗ Q) ⊗ S = P ⊗ (Q ⊗ S) :=
  Karoubi.ext (tensor_assoc P.X Q.X S.X) (tensorHom_assoc' P.p Q.p S.p)

/-- The lemma `karoubi_unit_tensor`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_unit_tensor (P : Karoubi (BlockCategory R)) : 𝟙_ _ ⊗ P = P :=
  Karoubi.ext (unit_tensor P.X) (tensorHom_unit_left' P.p)

/-- The lemma `karoubi_tensor_unit`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_tensor_unit (P : Karoubi (BlockCategory R)) : P ⊗ 𝟙_ _ = P :=
  Karoubi.ext (tensor_unit P.X) (tensorHom_unit_right' P.p)

/-- Lemma `karoubi_associator_hom`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_associator_hom (P Q S : Karoubi (BlockCategory R)) :
    (α_ P Q S).hom = eqToHom (karoubi_tensor_assoc P Q S) := rfl

/-- Plumbing lemma `karoubi_leftUnitor_hom`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_leftUnitor_hom (P : Karoubi (BlockCategory R)) :
    (λ_ P).hom = eqToHom (karoubi_unit_tensor P) := rfl

/-- Plumbing lemma `karoubi_rightUnitor_hom`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_rightUnitor_hom (P : Karoubi (BlockCategory R)) :
    (ρ_ P).hom = eqToHom (karoubi_tensor_unit P) := rfl

/-- Plumbing lemma `karoubi_tensorObj_X`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_tensorObj_X (P Q : Karoubi (BlockCategory R)) : (P ⊗ Q).X = P.X ⊗ Q.X := rfl

/-- Auxiliary lemma `karoubi_tensorObj_p`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_tensorObj_p (P Q : Karoubi (BlockCategory R)) : (P ⊗ Q).p = P.p ⊗ₘ Q.p := rfl

/-- Plumbing lemma `karoubi_tensorHom_f`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_tensorHom_f {P Q P' Q' : Karoubi (BlockCategory R)} (f : P ⟶ P') (g : Q ⟶ Q') :
    (f ⊗ₘ g).f = f.f ⊗ₘ g.f := rfl

/-- Lemma `karoubi_whiskerLeft_f`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_whiskerLeft_f (P : Karoubi (BlockCategory R)) {Q Q' : Karoubi (BlockCategory R)}
    (f : Q ⟶ Q') : (P ◁ f).f = P.p ⊗ₘ f.f := rfl

/-- Plumbing lemma `karoubi_whiskerRight_f`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_whiskerRight_f {P P' : Karoubi (BlockCategory R)} (f : P ⟶ P')
    (Q : Karoubi (BlockCategory R)) : (f ▷ Q).f = f.f ⊗ₘ Q.p := rfl

/-- Lemma `karoubi_whiskerLeft_eqToHom`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_whiskerLeft_eqToHom (P : Karoubi (BlockCategory R))
    {Q Q' : Karoubi (BlockCategory R)} (h : Q = Q') :
    P ◁ eqToHom h = eqToHom (congrArg (P ⊗ ·) h) := by
  subst h; rfl

/-- Auxiliary lemma `karoubi_eqToHom_whiskerRight`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_eqToHom_whiskerRight {P P' : Karoubi (BlockCategory R)} (h : P = P')
    (Q : Karoubi (BlockCategory R)) : eqToHom h ▷ Q = eqToHom (congrArg (· ⊗ Q) h) := by
  subst h; rfl

end KaroubiPlumbing

/-- Helper (plumbing).
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
instance : MonoidalCategory (Karoubi (BlockCategory R)) where
  tensorHom_def f g := Karoubi.hom_ext _ _ (by
    simp only [karoubi_tensorHom_f, karoubi_whiskerLeft_f, karoubi_whiskerRight_f, Karoubi.comp_f,
      tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.comp_p])
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := Karoubi.hom_ext _ _ (by
    simp only [karoubi_tensorHom_f, Karoubi.comp_f, tensorHom_comp_tensorHom])
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := Karoubi.hom_ext _ _ (by
    simp only [Karoubi.comp_f, karoubi_tensorHom_f, karoubi_associator_hom, Karoubi.eqToHom_f,
      karoubi_tensorObj_p, ← Category.assoc, tensorHom_comp_tensorHom, Karoubi.comp_p]
    erw [tensorHom_assoc', tensorHom_assoc', Category.assoc, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Karoubi.p_comp, Karoubi.p_comp, Karoubi.p_comp])
  leftUnitor_naturality f := Karoubi.hom_ext _ _ (by
    simp only [Karoubi.comp_f, karoubi_whiskerLeft_f, karoubi_leftUnitor_hom, Karoubi.eqToHom_f,
      karoubi_tensorObj_p, ← Category.assoc, tensorHom_comp_tensorHom, Karoubi.comp_p]
    erw [Category.comp_id, tensorHom_unit_left', tensorHom_unit_left', Category.assoc,
      Karoubi.p_comp])
  rightUnitor_naturality {X Y} f := Karoubi.hom_ext _ _ (by
    rw [karoubi_rightUnitor_hom, karoubi_rightUnitor_hom, Karoubi.comp_f, Karoubi.comp_f,
      Karoubi.eqToHom_f, Karoubi.eqToHom_f]
    change (f.f ⊗ₘ 𝟙 _) ≫ ((Y.p ⊗ₘ 𝟙 _) ≫ eqToHom (tensor_unit Y.X)) =
      ((X.p ⊗ₘ 𝟙 _) ≫ eqToHom (tensor_unit X.X)) ≫ f.f
    rw [tensorHom_unit_right', ← Category.assoc, tensorHom_unit_right', Category.assoc,
      Karoubi.comp_p, tensorHom_unit_right', Category.assoc, Karoubi.p_comp])
  pentagon _ _ _ _ := by
    simp only [karoubi_associator_hom, karoubi_whiskerLeft_eqToHom, karoubi_eqToHom_whiskerRight,
      eqToHom_trans]
  triangle _ _ := by
    simp only [karoubi_associator_hom, karoubi_leftUnitor_hom, karoubi_rightUnitor_hom,
      karoubi_whiskerLeft_eqToHom, karoubi_eqToHom_whiskerRight, eqToHom_trans]

section KaroubiBraidingPlumbing

/-- `comp_tensorHom'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem comp_tensorHom' {X Y Z W W' : BlockCategory R} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ W') :
    (f ≫ g) ⊗ₘ h = (f ⊗ₘ h) ≫ (g ▷ W') := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- Helper (plumbing lemma) `tensorHom_comp'`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem tensorHom_comp' {X Y Z W W' : BlockCategory R} (h : W ⟶ W') (f : X ⟶ Y) (g : Y ⟶ Z) :
    h ⊗ₘ (f ≫ g) = (h ⊗ₘ f) ≫ (W' ◁ g) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- Helper (plumbing).
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
@[reassoc]
theorem braiding_tensorHom_id_comp {X Y X' Y' W W' : BlockCategory R} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : W ⟶ W') : ((β_ X Y).hom ▷ W) ≫ ((g ⊗ₘ f) ⊗ₘ h) =
      ((f ⊗ₘ g) ⊗ₘ h) ≫ ((β_ X' Y').hom ▷ W') := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    ← braiding_naturality, Category.id_comp, Category.comp_id]

/-- Helper (plumbing).
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
@[reassoc]
theorem id_tensorHom_braiding_comp {X Y X' Y' W W' : BlockCategory R} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : W ⟶ W') : (W ◁ (β_ X Y).hom) ≫ (h ⊗ₘ (g ⊗ₘ f)) =
      (h ⊗ₘ (f ⊗ₘ g)) ≫ (W' ◁ (β_ X' Y').hom) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    ← braiding_naturality, Category.id_comp, Category.comp_id]

/-- Plumbing lemma `karoubi_associator_hom_f`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_associator_hom_f (P Q S : Karoubi (BlockCategory R)) :
    (α_ P Q S).hom.f = ((P.p ⊗ₘ Q.p) ⊗ₘ S.p) ≫ (α_ P.X Q.X S.X).hom := by
  rw [karoubi_associator_hom, Karoubi.eqToHom_f]; rfl

/-- `karoubi_associator_inv_f`.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
theorem karoubi_associator_inv_f (P Q S : Karoubi (BlockCategory R)) :
    (α_ P Q S).inv.f = (P.p ⊗ₘ (Q.p ⊗ₘ S.p)) ≫ (α_ P.X Q.X S.X).inv := by
  change (eqToHom (karoubi_tensor_assoc P Q S).symm).f = _
  rw [Karoubi.eqToHom_f]; rfl

end KaroubiBraidingPlumbing

/-- Helper tactic: move the idempotents of a Karoubi identity past the structure maps.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
local macro "karoubi_push" : tactic => `(tactic| (
  try simp only [comp_tensorHom', tensorHom_comp', Category.assoc]
  try simp only [← braiding_naturality, ← braiding_naturality_assoc, ← associator_naturality,
    ← associator_naturality_assoc, ← associator_inv_naturality, ← associator_inv_naturality_assoc,
    braiding_tensorHom_id_comp, braiding_tensorHom_id_comp_assoc, id_tensorHom_braiding_comp,
    id_tensorHom_braiding_comp_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
    Karoubi.idem, Karoubi.p_comp, Karoubi.comp_p, Category.id_comp, Category.comp_id]))

/-- Helper tactic: push the idempotents of a Karoubi identity to the front and merge them.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
local macro "karoubi_tac" : tactic => `(tactic| (
  simp only [Karoubi.hom_ext_iff, Karoubi.comp_f, Karoubi.id_f, karoubi_tensorObj_p,
    karoubi_tensorHom_f, karoubi_whiskerLeft_f, karoubi_whiskerRight_f, karoubi_associator_hom_f,
    karoubi_associator_inv_f]
  karoubi_push
  karoubi_push))

/-- Helper (plumbing).
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
instance : SymmetricCategory (Karoubi (BlockCategory R)) where
  braiding P Q :=
    { hom := ⟨(P.p ⊗ₘ Q.p) ≫ (β_ P.X Q.X).hom, by
        simp only [karoubi_tensorObj_p, Category.assoc, ← braiding_naturality,
          tensorHom_comp_tensorHom_assoc, Karoubi.idem]⟩
      inv := ⟨(Q.p ⊗ₘ P.p) ≫ (β_ Q.X P.X).hom, by
        simp only [karoubi_tensorObj_p, Category.assoc, ← braiding_naturality,
          tensorHom_comp_tensorHom_assoc, Karoubi.idem]⟩
      hom_inv_id := by karoubi_tac; simp only [SymmetricCategory.symmetry, Category.comp_id]
      inv_hom_id := by karoubi_tac; simp only [SymmetricCategory.symmetry, Category.comp_id] }
  braiding_naturality_right P _ _ f := by karoubi_tac
  braiding_naturality_left f Q := by karoubi_tac
  hexagon_forward P Q S := by
    karoubi_tac
    rw [hexagon_forward]
  hexagon_reverse P Q S := by
    karoubi_tac
    rw [hexagon_reverse]
  symmetry P Q := by karoubi_tac; simp only [SymmetricCategory.symmetry, Category.comp_id]

/-- Helper (plumbing).
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
instance : PermutativeCategory (Karoubi (BlockCategory R)) where
  tensor_assoc := karoubi_tensor_assoc
  associator_hom _ _ _ := rfl
  unit_tensor := karoubi_unit_tensor
  leftUnitor_hom _ := rfl
  tensor_unit := karoubi_tensor_unit
  rightUnitor_hom _ := rfl

end Matrix.BlockCategory

namespace Matrix

open Idempotents

/-- Isomorphisms of the Karoubi envelope are stable under `⊕`, associators, unitors and
the symmetry, so `P(R)` inherits the permutative structure.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
instance (R : Type u) [Ring R] :
    (MorphismProperty.isomorphisms (Karoubi (BlockCategory R))).IsStableUnderBraiding where
  whiskerLeft X _ _ g hg := have : IsIso g := hg; (inferInstance : IsIso (X ◁ g))
  whiskerRight f hf Y := have : IsIso f := hf; (inferInstance : IsIso (f ▷ Y))
  associator_hom_mem _ _ _ := (inferInstance : IsIso (α_ _ _ _).hom)
  associator_inv_mem _ _ _ := (inferInstance : IsIso (α_ _ _ _).inv)
  leftUnitor_hom_mem _ := (inferInstance : IsIso (λ_ _).hom)
  leftUnitor_inv_mem _ := (inferInstance : IsIso (λ_ _).inv)
  rightUnitor_hom_mem _ := (inferInstance : IsIso (ρ_ _).hom)
  rightUnitor_inv_mem _ := (inferInstance : IsIso (ρ_ _).inv)
  braiding_hom_mem _ _ := (inferInstance : IsIso (β_ _ _).hom)
  braiding_inv_mem _ _ := (inferInstance : IsIso (β_ _ _).inv)

/-- The category `P(R)`: objects `(n, P)` with `P ∈ Mₙ(R)` idempotent (the Karoubi envelope of
`BlockCategory R`), morphisms `(n, P) → (n', P')` the isomorphisms `im P ≅ im P'` of left
`R`-modules, encoded as the `n × n'` matrices `A` with `PAP' = A` (`x ↦ xA`) that are invertible in
the Karoubi envelope: `∃ B` with `AB = P` and `BA = P'` (not invertible matrices). Its sum is
`(n + n', blockSum P P')`, its symmetry the shuffle matrices, associator and unitors identities.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
abbrev IdempotentCategory (R : Type u) [Ring R] : Type u :=
  WideSubcategory (MorphismProperty.isomorphisms (Karoubi (BlockCategory R)))

/-- `P(R)` is permutative: the structure of the Karoubi envelope restricted to isomorphisms.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
instance (R : Type u) [Ring R] : PermutativeCategory (IdempotentCategory R) :=
  PermutativeCategory.wideSubcategory _

/-- `P(R)` is Mathlib's groupoid `Core` of the Karoubi envelope: the wide subcategory of
isomorphisms is kept as the encoding because Mathlib's monoidal and symmetric structures on wide
subcategories (`Mathlib.CategoryTheory.Monoidal.Widesubcategory`) apply to it, while `Core` carries
none.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
noncomputable def IdempotentCategory.coreEquivalence (R : Type u) [Ring R] :
    IdempotentCategory R ≌ Core (Karoubi (BlockCategory R)) where
  functor :=
    { obj X := ⟨X.obj⟩
      map f := ⟨have : IsIso f.hom := f.property; asIso f.hom⟩
      map_id _ := Core.hom_ext rfl
      map_comp _ _ := Core.hom_ext rfl }
  inverse :=
    { obj X := ⟨X.of⟩
      map f := ⟨f.iso.hom, (inferInstance : IsIso f.iso.hom)⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Core.hom_ext (by
    simp only [Lean.Elab.WF.paramLet, Functor.comp_obj, Functor.id_obj, Functor.comp_map,
      Iso.refl_hom, Category.comp_id, asIso_hom, Functor.id_map, Category.id_comp])
  functor_unitIso_comp _ := Core.hom_ext (by
    simp only [Lean.Elab.WF.paramLet, Iso.refl_hom, NatTrans.id_app, Functor.id_obj,
      WideSubcategory.id_def, Functor.comp_obj, NatIso.ofComponents_hom_app, Category.comp_id,
      asIso_hom, coreCategory_id_iso])

/-- The row space `im P = {xP}` of an object `(n, P)` of the Karoubi envelope, a submodule of the
left `R`-module `Rⁿ` of row vectors.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
def BlockCategory.rowSpace {R : Type u} [Ring R] (P : Karoubi (BlockCategory R)) :
    Submodule R (Fin P.X.len → R) :=
  LinearMap.range (vecMulLinear (BlockCategory.toMatrix P.p))

/-- The image functor `(n, P) ↦ im P`, `A ↦ (x ↦ xA)`, from the Karoubi envelope to left
`R`-modules.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
def BlockCategory.rowSpaceFunctor (R : Type u) [Ring R] :
    Karoubi (BlockCategory R) ⥤ ModuleCat.{u} R where
  obj P := ModuleCat.of R (rowSpace P)
  map {P Q} f := ModuleCat.ofHom ((vecMulLinear (toMatrix f.f)).restrict fun x _ =>
    ⟨x ᵥ* toMatrix f.f, by
      change (x ᵥ* toMatrix f.f) ᵥ* toMatrix Q.p = x ᵥ* toMatrix f.f
      rw [vecMul_vecMul, ← toMatrix_comp, Karoubi.comp_p]⟩)
  map_id P := by
    ext ⟨x, y, rfl⟩ i
    change ((y ᵥ* toMatrix P.p) ᵥ* toMatrix P.p) i = (y ᵥ* toMatrix P.p) i
    rw [vecMul_vecMul, ← toMatrix_comp, P.idem]
  map_comp f g := by
    ext x i
    change (x.1 ᵥ* (toMatrix f.f * toMatrix g.f)) i = ((x.1 ᵥ* toMatrix f.f) ᵥ* toMatrix g.f) i
    rw [vecMul_vecMul]

/-- The row-space functor on `P(R)`: `(n, P) ↦ im P`, an isomorphism in `P(R)` going to the
isomorphism of left `R`-modules it encodes.
See more: Schwede, Symmetric spectra, Example 7.35, construction of P(R).
Catalogue: ht-con-permutative-category-p-r-of-idempotent-matrices-over-a-ring. -/
noncomputable def IdempotentCategory.rowSpace (R : Type u) [Ring R] :
    IdempotentCategory R ⥤ Core (ModuleCat R) :=
  (coreEquivalence R).functor ⋙ (BlockCategory.rowSpaceFunctor R).core

end Matrix

/-- The algebraic K-theory spectrum `K(R) = K(P(R))` of a ring, the K-theory (Segal's
construction) of the permutative category `P(R)` of idempotent matrices. Only rings `R : Type`
(universe 0), as `PermutativeCategory.kTheory` needs a small category in `Type`.
See more: Schwede, Symmetric spectra, Example 7.35, definition of K(R).
Catalogue: ht-def-algebraic-k-theory-spectrum-of-a-ring. -/
noncomputable def Ring.kTheory (R : Type) [Ring R] : SSet.SymmetricSpectrum.{0} :=
  PermutativeCategory.kTheory (Matrix.IdempotentCategory R)

/-- The free-module version `K^{free}(R) = K(Gl(R))` of Quillen's algebraic K-theory of a ring,
the K-theory (Segal's construction) of the permutative category `Gl(R)`; its level `0` is the
nerve of `Gl(R) ≃ ∐ₙ GLₙ(R)`. Only rings `R : Type` (universe 0), as
`PermutativeCategory.kTheory` needs a small category in `Type`.
See more: Schwede, Symmetric spectra, Example 7.35, definition of K^free(R).
Catalogue: ht-def-quillen-s-algebraic-k-theory-of-a-ring-free-module-version. -/
noncomputable def Ring.freeKTheory (R : Type) [Ring R] : SSet.SymmetricSpectrum.{0} :=
  PermutativeCategory.kTheory (Matrix.GLCategory R)

namespace CoordinateFree

open Module

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [IsUniverse U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} {L : LSmashStructure 𝕃}

/-- A commutative S-algebra `H` is the discrete ring spectrum of a commutative ring `A`
(`H = HA`): `H` underlies an Eilenberg–Mac Lane S-algebra of `A`
(`LSmashStructure.EilenbergMacLaneSAlgebra`, Spectrum.SModule.CellularChains), over a universe `U`. So `πₙ H = 0` for `n ≠ 0` and `A ≅ π₀ H` additively at every
level `V` with `dim V ≥ 2`; right multiplication by each `a : A` is realised on `π₀` by a map of
`H`-modules out of a cell approximation of `H` (`mulRightHom`, `mulRightHom_π₀`); and `1 : A` goes
into the image of the unit map `𝕃S → S → H` on `π₀` (`π₀Equiv_one_mem`). In any model this pins
`A` up to ring isomorphism. The library has no fundamental class of `π₀(S)` and no product on
homotopy groups, so no ring isomorphism `π₀ H ≅ A` is stated in Lean and no ring structure on
`π₀` of an S-algebra is built here.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 4, prose
(Notation and Terminology).
Catalogue: ht-not-mod-a-overloaded-for-a-discrete-commutative-ring-identified. -/
def LSmashStructure.CommSAlgebra.IsEilenbergMacLane (H : L.CommSAlgebra) (A : Type w)
    [CommRing A] : Prop :=
  ∃ E : L.EilenbergMacLaneSAlgebra A, E.alg = H.toSAlgebra

/-- `Mod_A` for a discrete commutative ring `A`: not the abelian category of `A`-modules but the
category of module spectra over `HA`, presenting the ∞-category of `A`-module spectra (its
localization at weak equivalences is `Mod.DerivedCategory`, the derived category of `A`). It is
determined by `H`: the binders `A` and `H = HA` record which ring `H` realises.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, p. 4, prose
(Notation and Terminology).
Catalogue: ht-not-mod-a-overloaded-for-a-discrete-commutative-ring-identified. -/
abbrev LSmashStructure.CommSAlgebra.ModuleSpectra (H : L.CommSAlgebra) (A : Type w) [CommRing A]
    (_ : H.IsEilenbergMacLane A) : Type _ :=
  H.toSAlgebra.Mod

end CoordinateFree
