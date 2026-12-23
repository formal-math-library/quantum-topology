/-
Tests for the standard R-matrices of the classical series.
-/
import Canon.Hopf.FRT.Classical.RMatrix
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.AllParameters
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.Basic
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.UniversalRMatrix
import Canon.Lemmas.Hopf.FRT.ClassicalDuality
import Canon.Lemmas.Hopf.FRT.DualityClassicalA
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical
import Canon.Lemmas.Hopf.FRT.VectorRep.Roots
import Canon.QuantumGroup.GlRMatrix
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.JimboRMatrix
import Canon.Topology.Knot.QuantumInvariant.ReshetikhinTuraev
import Canon.YangBaxter.QuantumEquation.Sanity
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the standard R-matrices

* For `sl_2` the sixteen entries are displayed. For `sp_2 = sl_2` the matrix is that of `sl_2`
  at the square of the parameter, rescaled.
* The matrices of `so_3` and `so_4` have their entries at the middle index and below the diagonal.
* At the parameter `1` every matrix is the identity, and all solve the quantum Yang–Baxter
  equation; they are triangular and not symmetric.
* In every series and rank the matrix carries the coproduct of the quantum group on the vector
  representation to the opposite coproduct, and the flip after it commutes with the coproduct.
* In type `A` the flip after the matrix is the braiding with its three cases, in every dimension.
* In every series and rank, at a parameter that is no root of unity, the flip after the matrix
  times a scalar is the braiding of the vector representation given by the universal R-matrix.
* The forms are antidiagonal, square to the sign of the form, and at `1` are symmetric for the
  orthogonal series and antisymmetric for every symplectic one.
* The forms are invariant under the generators in the vector representation, in every rank.
-/

namespace ClassicalSeries.RMatrixSanity

open Matrix

open scoped TensorProduct

universe u

variable {k : Type u} [Field k]

/-- The R-matrix of `sl_2`, on the pairs `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
theorem rMatrix_A_two (t : kˣ) (i j a b : ℕ) (hi : i < 2) (hj : j < 2) (ha : a < 2) (hb : b < 2) :
    A.rMatrix 2 t (⟨i, hi⟩, ⟨j, hj⟩) (⟨a, ha⟩, ⟨b, hb⟩) =
      !![(t : k), 0, 0, 0; 0, 1, 0, 0; 0, (t : k) - (t : k)⁻¹, 1, 0; 0, 0, 0, (t : k)]
        ⟨2 * i + j, by omega⟩ ⟨2 * a + b, by omega⟩ := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b <;>
    (simp only [rMatrix, Matrix.of_apply]; simp [scale, Fin.ext_iff, Fin.lt_def])

/-- The R-matrix of `sp_2` is that of `sl_2` at `t ^ 2`, times `t⁻¹`. -/
theorem rMatrix_C_one (t : kˣ) (i j a b : ℕ) (hi : i < 2) (hj : j < 2) (ha : a < 2) (hb : b < 2) :
    C.rMatrix 1 t (⟨i, hi⟩, ⟨j, hj⟩) (⟨a, ha⟩, ⟨b, hb⟩) =
      (t : k)⁻¹ * A.rMatrix 2 (t ^ 2) (⟨i, hi⟩, ⟨j, hj⟩) (⟨a, ha⟩, ⟨b, hb⟩) := by
  have := t.ne_zero
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b <;>
    (simp only [rMatrix, Matrix.of_apply]; simp [scale, rhoExponent, formSign, dim, zpow_neg]) <;>
    first | (field_simp; ring) | field_simp

/-- In `so_3`, with `q = t ^ 2`: the diagonal at equal, middle and opposite indices, and two entries
of the weight zero part below the diagonal. -/
theorem rMatrix_B_one (t : kˣ) :
    let e (i : ℕ) (h : i < 3 := by decide) : Fin (B.dim 1) := ⟨i, h⟩
    B.rMatrix 1 t (e 0, e 0) (e 0, e 0) = (t : k) ^ 2 ∧
    B.rMatrix 1 t (e 1, e 1) (e 1, e 1) = 1 ∧
    B.rMatrix 1 t (e 0, e 2) (e 0, e 2) = ((t : k) ^ 2)⁻¹ ∧
    B.rMatrix 1 t (e 1, e 1) (e 0, e 2) = -(((t : k) ^ 2 - ((t : k) ^ 2)⁻¹) * (t : k)⁻¹) ∧
    B.rMatrix 1 t (e 2, e 0) (e 0, e 2) =
      ((t : k) ^ 2 - ((t : k) ^ 2)⁻¹) * (1 - ((t : k) ^ 2)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [rMatrix, Matrix.of_apply]; simp [scale, rhoExponent,
      formSign, dim, Fin.ext_iff, mul_sub, zpow_neg])

/-- In `so_4` the two middle indices are paired, and `ρ` vanishes on both. -/
theorem rMatrix_D_two (t : kˣ) :
    let e (i : ℕ) (h : i < 4 := by decide) : Fin (D.dim 2) := ⟨i, h⟩
    D.rMatrix 2 t (e 2, e 1) (e 1, e 2) = 0 ∧
    D.rMatrix 2 t (e 1, e 2) (e 1, e 2) = (t : k)⁻¹ ∧
    D.rMatrix 2 t (e 1, e 2) (e 0, e 3) = -(((t : k) - (t : k)⁻¹) * (t : k)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [rMatrix, Matrix.of_apply]; simp [scale, rhoExponent,
      formSign, dim, Fin.ext_iff, zpow_neg])

/-- The classical limit: at the parameter `1` the R-matrix is the identity. -/
theorem rMatrix_one (S : ClassicalSeries) (n : ℕ) : S.rMatrix n (1 : kˣ) = 1 := by
  ext x y
  simp [rMatrix, Matrix.one_apply, Prod.ext_iff, eq_comm]

/-- All entries with the row index above the column index in the first factor vanish. -/
theorem rMatrix_eq_zero_of_lt (S : ClassicalSeries) (n : ℕ) (t : kˣ)
    {x y : Fin (S.dim n) × Fin (S.dim n)} (h : x.1 < y.1) : S.rMatrix n t x y = 0 := by
  simp [rMatrix, h.ne', h.not_gt]

/-- The standard matrices of all four series solve the quantum Yang–Baxter equation, at every
parameter. -/
theorem rMatrix_isQYBE (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    Bialgebra.FRT.IsQYBE (S.rMatrix n t) :=
  FurtherTheory.ClassicalRMatrix.isQYBE_rMatrix S n t

/-- The R-matrix of `sl_2` at `2` is not symmetric, so it is not the identity. -/
theorem rMatrix_A_two_not_symm : ¬ (A.rMatrix 2 (Units.mk0 (2 : ℚ) two_ne_zero)).IsSymm := by
  intro h
  have h1 := h.apply (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩)
  simp [rMatrix, scale, Fin.ext_iff] at h1
  norm_num at h1

/-- The form of `sp_2`. -/
theorem formMatrix_C_one (t : kˣ) (i j : ℕ) (hi : i < 2) (hj : j < 2) :
    C.formMatrix 1 t ⟨i, hi⟩ ⟨j, hj⟩ = !![0, (t : k)⁻¹; -(t : k), 0] ⟨i, hi⟩ ⟨j, hj⟩ := by
  interval_cases i <;> interval_cases j <;>
    (simp only [formMatrix, Matrix.of_apply]; simp [formSign, rhoExponent, dim])

/-- The form of `so_3`, with `t` the square root of `q`. -/
theorem formMatrix_B_one (t : kˣ) (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    B.formMatrix 1 t ⟨i, hi⟩ ⟨j, hj⟩ =
      !![0, 0, (t : k)⁻¹; 0, 1, 0; (t : k), 0, 0] ⟨i, hi⟩ ⟨j, hj⟩ := by
  interval_cases i <;> interval_cases j <;>
    (simp only [formMatrix, Matrix.of_apply]; simp [formSign, rhoExponent, dim, Fin.ext_iff])

/-- The form of `so_4`. -/
theorem formMatrix_D_two (t : kˣ) (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    D.formMatrix 2 t ⟨i, hi⟩ ⟨j, hj⟩ =
      !![0, 0, 0, (t : k)⁻¹; 0, 0, 1, 0; 0, 1, 0, 0; (t : k), 0, 0, 0] ⟨i, hi⟩ ⟨j, hj⟩ := by
  interval_cases i <;> interval_cases j <;>
    (simp only [formMatrix, Matrix.of_apply]; simp [formSign, rhoExponent, dim, Fin.ext_iff])

/-- At the parameter `1` the forms of the orthogonal series are symmetric. -/
theorem formMatrix_orthogonal_one_symm (b : Bool) (n : ℕ) :
    ((orthogonal b).formMatrix n (1 : kˣ)).IsSymm := by
  ext i j
  have h : j = i.rev ↔ i = j.rev := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  simp [formMatrix, formSign, h]

/-- The exponents of `q ^ ρ` for `so_5`, `sp_4` and `so_6`, doubled for `so_5`. -/
theorem rhoExponent_values :
    List.ofFn (B.rhoExponent 2) = [3, 1, 0, -1, -3] ∧
      List.ofFn (C.rhoExponent 2) = [2, 1, -1, -2] ∧
      List.ofFn (D.rhoExponent 3) = [2, 1, 0, 0, -1, -2] := by
  decide

/-- In type `A` the flip after the matrix sends `e i ⊗ e j` to `e j ⊗ e i` for `j < i`, to
`q e i ⊗ e i` for `i = j` and to `e j ⊗ e i + (q - q⁻¹) e i ⊗ e j` for `i < j`. -/
theorem braiding_A (n : ℕ) (t : kˣ) (i j : Fin (A.dim n)) :
    (A.rMatrix n t).submatrix Prod.swap id *ᵥ Pi.single (i, j) 1 =
      if j < i then Pi.single (j, i) 1
      else if i = j then (t : k) • Pi.single (i, i) 1
      else Pi.single (j, i) 1 + ((t : k) - (t : k)⁻¹) • Pi.single (i, j) 1 := by
  rw [Matrix.mulVec_single_one]
  ext ⟨a, b⟩
  simp only [Matrix.col_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, id, rMatrix,
    Matrix.of_apply, scale, pow_one, ne_eq, not_true, false_and, if_false, sub_zero,
    Units.val_inv_eq_inv_val]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.not_gt, if_neg h.ne]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Prod.mk.injEq, smul_eq_mul]
    split_ifs <;> grind
  · subst h
    rw [if_neg (lt_irrefl _), if_pos rfl]
    simp only [Pi.smul_apply, Pi.single_apply, Prod.mk.injEq, smul_eq_mul]
    split_ifs <;> grind
  · rw [if_pos h]
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> grind

open QuantumGroup in
/-- The defining property, in every series and rank over `ℂ(t)`: in the vector representation `π`
the matrix carries the coproduct to the opposite coproduct, as an image of the universal R-matrix
does, and so the flip after the matrix, the braiding, commutes with the coproduct. -/
theorem rMatrix_intertwines (S : ClassicalSeries) (n : ℕ) (hn : S.minParam ≤ n) :
    let t : (RatFunc ℂ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ π : QuantumGroup.Uq (RatFunc ℂ) t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[RatFunc ℂ]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) (RatFunc ℂ),
      S.IsVectorRepresentation n t π ∧
      let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
        LinearMap.mul' (RatFunc ℂ) (RatFunc ℂ) ∘ₗ TensorProduct.map
          (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.1 b.1 ∘ₗ π.toLinearMap)
          (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.2 b.2 ∘ₗ π.toLinearMap)
      let R := S.rMatrix n t
      ∀ x, R * Matrix.of (fun a b => pair a b (Coalgebra.comul x)) =
          Matrix.of (fun a b => pair a b
            (TensorProduct.comm (RatFunc ℂ) _ _ (Coalgebra.comul x))) * R ∧
        R.submatrix Prod.swap id * Matrix.of (fun a b => pair a b (Coalgebra.comul x)) =
          Matrix.of (fun a b => pair a b (Coalgebra.comul x)) * R.submatrix Prod.swap id := by
  intro t
  obtain ⟨π, hπ, hR⟩ : ∃ π : QuantumGroup.Uq (RatFunc ℂ) t
      (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[RatFunc ℂ]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) (RatFunc ℂ),
      S.IsVectorRepresentation n t π ∧
      let pair := fun a b : Fin (S.dim n) × Fin (S.dim n) =>
        LinearMap.mul' (RatFunc ℂ) (RatFunc ℂ) ∘ₗ TensorProduct.map
          (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.1 b.1 ∘ₗ π.toLinearMap)
          (Matrix.entryLinearMap (RatFunc ℂ) (RatFunc ℂ) a.2 b.2 ∘ₗ π.toLinearMap)
      ∀ x, S.rMatrix n t * Matrix.of (fun a b => pair a b (Coalgebra.comul x)) =
          Matrix.of (fun a b => pair a b
            (TensorProduct.comm (RatFunc ℂ) _ _ (Coalgebra.comul x))) * S.rMatrix n t := by
    rcases eq_or_ne S A with rfl | hS
    · obtain ⟨π, hπ, -, hR, -⟩ := existsUnique_hopfPairing_A n (Nat.lt_of_lt_of_le two_pos hn)
      exact ⟨π, hπ, hR⟩
    · have ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1 := fun m hm => by
        rw [← pow_mul]
        exact indeterminate_pow_ne_one _ (Nat.mul_pos
          (by rcases S with _ | (_ | _) | _ <;> simp [scale]) hm)
      obtain ⟨-, O, e, -, π, P, hπ, hR, -⟩ := exists_separating_pairing hS hn two_ne_zero ht
      exact ⟨π, hπ, hR⟩
  refine ⟨π, hπ, fun x => ⟨hR x, ?_⟩⟩
  ext a b
  have h := congrFun (congrFun (hR x) a.swap) b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, id] at h ⊢
  rw [h]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun c => ?_
  congr 1
  generalize Coalgebra.comul (R := RatFunc ℂ) x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- The form of `sp_4`: the sign is negative on the whole second half. -/
theorem formMatrix_C_two (t : kˣ) (i j : ℕ) (hi : i < 4) (hj : j < 4) :
    C.formMatrix 2 t ⟨i, hi⟩ ⟨j, hj⟩ =
      !![0, 0, 0, ((t : k) ^ 2)⁻¹; 0, 0, (t : k)⁻¹, 0; 0, -(t : k), 0, 0;
        -(t : k) ^ 2, 0, 0, 0] ⟨i, hi⟩ ⟨j, hj⟩ := by
  interval_cases i <;> interval_cases j <;>
    (simp only [formMatrix, Matrix.of_apply]; simp [formSign, rhoExponent, dim, Fin.ext_iff])

/-- At the parameter `1` the form of `sp_{2n}` is antisymmetric, with `1` in the upper right. -/
theorem formMatrix_symplectic_one (n : ℕ) :
    (C.formMatrix n (1 : kˣ))ᵀ = -C.formMatrix n (1 : kˣ) ∧
      ∀ a : Fin (C.dim n), (a : ℕ) < n → C.formMatrix n (1 : kˣ) a a.rev = 1 := by
  constructor
  · ext i j
    have h : i = j.rev ↔ j = i.rev := ⟨fun h => by simp [h], fun h => by simp [h]⟩
    simp only [transpose_apply, Matrix.neg_apply, formMatrix, Matrix.of_apply, one_zpow,
      Units.val_one, mul_one, h]
    split_ifs with h' <;> simp only [formSign, true_and, neg_zero]
    subst h'
    have hN : C.dim n = 2 * n := rfl
    have := i.isLt
    simp only [Fin.val_rev]
    split_ifs <;> first | omega | simp
  · intro a ha
    simp [formMatrix, formSign, show ¬ n ≤ (a : ℕ) by omega]

/-- The exponents of opposite indices cancel. -/
theorem rhoExponent_rev {S : ClassicalSeries} (hS : S ≠ A) (n : ℕ) (a : Fin (S.dim n)) :
    S.rhoExponent n a.rev + S.rhoExponent n a = 0 := by
  have := a.isLt
  have hr := Fin.val_rev a
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
    simp only [rhoExponent, dim] at * <;> split_ifs <;> omega

/-- The signs of opposite indices multiply to the sign of the form. -/
theorem formSign_rev {S : ClassicalSeries} (hS : S ≠ A) (n : ℕ) (a : Fin (S.dim n)) :
    (S.formSign n a.rev * S.formSign n a : k) = if S = C then -1 else 1 := by
  have := a.isLt
  have hr := Fin.val_rev a
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
    simp only [formSign, dim, reduceCtorEq, false_and, true_and, if_false, if_true,
      mul_one] at *
  split_ifs <;> first | omega | simp

/-- The form is antidiagonal and squares to `-1` in type `C` and to `1` in types `B` and `D`. -/
theorem formMatrix_sq (S : ClassicalSeries) (hS : S ≠ A) (n : ℕ) (t : kˣ) :
    S.formMatrix n t * S.formMatrix n t = (if S = C then -1 else 1 : k) • 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun a _ h => by simp [formMatrix, h])
    (by simp), Matrix.smul_apply, Matrix.one_apply]
  simp only [formMatrix, Matrix.of_apply, if_true, Fin.rev_rev]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, mul_mul_mul_comm, ← Units.val_mul, ← zpow_add,
      rhoExponent_rev hS, mul_comm (S.formSign n i), formSign_rev hS]
    simp
  · simp [h, Ne.symm h]

variable {N : ℕ}

/-- A matrix unit followed by the form and a diagonal matrix. -/
theorem single_mul_form (c r : Fin N → k) (u v : Fin N) (w : k) :
    single u v w * (Matrix.of fun i j => if j = i.rev then c j else 0) * diagonal r =
      single u v.rev (w * c v.rev * r v.rev) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single v
    (fun z _ h => by simp [Ne.symm h]) (by simp)]
  by_cases hj : j = v.rev
  · subst hj
    simp [single_apply]
  · simp [single_apply, hj, Ne.symm hj]

/-- A diagonal matrix and the form followed by a transposed matrix unit. -/
theorem form_mul_single (c l : Fin N → k) (u v : Fin N) (w : k) :
    diagonal l * (Matrix.of fun i j => if j = i.rev then c j else 0) * (single u v w)ᵀ =
      single v.rev u (l v.rev * c v * w) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single v
    (fun z _ h => by simp [transpose_apply, Ne.symm h]) (by simp),
    Matrix.diagonal_mul]
  by_cases hi : i = v.rev
  · subst hi
    simp [single_apply, transpose_apply]
  · simp [single_apply, transpose_apply, Ne.symm hi,
      show v ≠ i.rev from fun h => hi (by simp [h])]

/-- Matrices supported on a pair of places that the form exchanges, and their invariance. -/
theorem pair_invariant (c l r : Fin N → k) (a b : Fin N) (w w' : k)
    (h₁ : w * c b.rev * r b.rev + l a * c a.rev * w' = 0)
    (h₂ : w' * c a * r a + l b.rev * c b * w = 0) :
    let M : Matrix (Fin N) (Fin N) k := single a b w + single b.rev a.rev w'
    let F : Matrix (Fin N) (Fin N) k := Matrix.of fun i j => if j = i.rev then c j else 0
    M * F * diagonal r + diagonal l * F * Mᵀ = 0 := by
  intro M F
  simp only [M, F, transpose_add, add_mul, mul_add, single_mul_form, form_mul_single,
    Fin.rev_rev]
  rw [add_add_add_comm, add_comm (single b.rev a _) (single a b.rev _), add_add_add_comm,
    ← single_add, ← single_add, h₁, add_comm (l b.rev * c b * w), h₂]
  simp

/-- A matrix supported on one place that the form preserves, and its invariance. -/
theorem single_invariant (c l r : Fin N → k) (a : Fin N) (w : k)
    (h : w * c a * r a + l a * c a.rev * w = 0) :
    let M : Matrix (Fin N) (Fin N) k := single a a.rev w
    let F : Matrix (Fin N) (Fin N) k := Matrix.of fun i j => if j = i.rev then c j else 0
    M * F * diagonal r + diagonal l * F * Mᵀ = 0 := by
  intro M F
  simp only [M, F, single_mul_form, form_mul_single, Fin.rev_rev, ← single_add, h, single_zero]

/-- The matrix unit at two numbers is the standard one. -/
theorem unitAt_eq {a b : ℕ} (ha : a < N) (hb : b < N) :
    (unitAt N a b : Matrix (Fin N) (Fin N) k) = single ⟨a, ha⟩ ⟨b, hb⟩ 1 := by
  ext x y
  simp [unitAt, single_apply, Fin.ext_iff, eq_comm]

/-- The invariance of the form, `∑ π x₍₁₎ C (π x₍₂₎)ᵗ = ε x C`, at the generators of the vector
representation: `K C K = C`, `E C K + C Eᵗ = 0` and `F C + K⁻¹ C Fᵗ = 0`. -/
theorem formMatrix_invariant (S : ClassicalSeries) (hS : S ≠ A) (n : ℕ) (hn : S.minParam ≤ n)
    (t : kˣ) (i : Fin (S.rank n)) :
    let K : ℤ → Matrix (Fin (S.dim n)) (Fin (S.dim n)) k := fun e =>
      diagonal fun a => ((t ^ (e * S.rootWeightPairing n i a) : kˣ) : k)
    let F := S.formMatrix n t
    K 1 * F * K 1 = F ∧ S.vectorE n t i * F * K 1 + F * (S.vectorE n t i)ᵀ = 0 ∧
      S.vectorF n t i * F + K (-1) * F * (S.vectorF n t i)ᵀ = 0 := by
  intro K F
  have hN := two_mul_le_dim (n := n) hS
  have hin := lt_of_rankIndex hS i
  let c : Fin (S.dim n) → k := fun j => S.formSign n j.rev * ((t ^ S.rhoExponent n j : kˣ) : k)
  let p : ℤ → Fin (S.dim n) → k := fun e a => ((t ^ (e * S.rootWeightPairing n i a) : kˣ) : k)
  have hF : F = Matrix.of fun x y => if y = x.rev then c y else 0 := by
    ext x y
    simp only [F, formMatrix, Matrix.of_apply]
    split_ifs with h
    · simp [c, h]
    · rfl
  have hp : ∀ a, S.rootWeightPairing n i a.rev = -S.rootWeightPairing n i a := fun a => by
    have hw : S.vectorWeight n a.rev = -S.vectorWeight n a := by
      funext l
      simp only [vectorWeight, ne_eq, hS, not_false_eq_true, true_and, Fin.rev_rev, Pi.neg_apply]
      ring
    simp [rootWeightPairing, hw]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [K, Matrix.mul_diagonal, Matrix.diagonal_mul, hF, Matrix.of_apply]
    split_ifs with h
    · subst h
      rw [mul_right_comm, ← Units.val_mul, ← zpow_add, hp]
      simp
    · simp
  suffices hgoal : S.vectorE n t i * F * diagonal (p 1) +
        diagonal (fun _ => (1 : k)) * F * (S.vectorE n t i)ᵀ = 0 ∧
      S.vectorF n t i * F * diagonal (fun _ => (1 : k)) +
        diagonal (p (-1)) * F * (S.vectorF n t i)ᵀ = 0 by
    simpa [K, p] using hgoal
  rw [hF]
  by_cases hi : (i : ℕ) + 1 < n
  · have e : S.vectorE n t i = single ⟨i + 1, by omega⟩ ⟨i, by omega⟩ 1 +
        single (Fin.rev (⟨i, by omega⟩ : Fin (S.dim n))) (Fin.rev ⟨i + 1, by omega⟩) (-1) := by
      simp only [vectorE, hi, if_true, hS, if_false]
      rw [unitAt_eq (by omega) (by omega), unitAt_eq (by omega) (by omega), sub_eq_add_neg,
        ← single_neg,
        show (⟨S.dim n - 1 - i, by omega⟩ : Fin (S.dim n)) = Fin.rev ⟨i, by omega⟩ from
          Fin.ext (by simp only [Fin.val_rev]; omega),
        show (⟨S.dim n - 2 - i, by omega⟩ : Fin (S.dim n)) = Fin.rev ⟨i + 1, by omega⟩ from
          Fin.ext (by simp only [Fin.val_rev]; omega)]
    have f : S.vectorF n t i = single ⟨i, by omega⟩ ⟨i + 1, by omega⟩ 1 +
        single (Fin.rev (⟨i + 1, by omega⟩ : Fin (S.dim n))) (Fin.rev ⟨i, by omega⟩) (-1) := by
      rw [vectorF, if_neg (by omega), e]
      simp [transpose_single]
    set a₀ : Fin (S.dim n) := ⟨i, by omega⟩ with ha₀
    set a₁ : Fin (S.dim n) := ⟨i + 1, by omega⟩ with ha₁
    have hs : ∀ a : Fin (S.dim n), (a : ℕ) < n → (S.formSign n a : k) = 1 := fun a ha => by
      simp [formSign, show ¬ n ≤ (a : ℕ) by omega]
    have hε : ∀ a : Fin (S.dim n), (a : ℕ) < n →
        (S.formSign n a.rev : k) = if S = C then -1 else 1 := fun a ha => by
      rw [← formSign_rev hS n a, hs a ha, mul_one]
    have hw : S.rootWeightPairing n i a₁ = S.scale ∧
        S.rootWeightPairing n i a₀ = -S.scale := by
      constructor <;>
        (simp only [rootWeightPairing, simpleRoot_dotProduct_of_lt hi, vectorWeight, ne_eq, hS,
          not_false_eq_true, true_and, Fin.val_rev, ha₀, ha₁]; split_ifs <;> omega)
    have hr : S.rhoExponent n a₀ = S.scale + S.rhoExponent n a₁ := by
      simp only [ha₀, ha₁]
      rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
        simp only [rhoExponent, scale] <;> split_ifs <;> omega
    have hr₀ := rhoExponent_rev hS n a₀
    have hr₁ := rhoExponent_rev hS n a₁
    rw [e, f]
    constructor <;> refine pair_invariant c _ _ _ _ _ _ ?_ ?_
    all_goals
      simp only [c, p, Fin.rev_rev, hp, hw, hr, eq_neg_of_add_eq_zero_left hr₀,
        eq_neg_of_add_eq_zero_left hr₁, hs _ (show (a₀ : ℕ) < n from hin),
        hs _ (show (a₁ : ℕ) < n from hi), hε _ (show (a₀ : ℕ) < n from hin),
        hε _ (show (a₁ : ℕ) < n from hi), neg_mul, one_mul, mul_neg, neg_neg, neg_add_rev,
        zpow_add, zpow_neg, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val]
      field_simp [Units.ne_zero]
      try ring
  have hi' : (i : ℕ) + 1 = n := by omega
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
  · set a : Fin (B.dim n) := ⟨n, by simp only [dim]; omega⟩ with ha
    set b : Fin (B.dim n) := ⟨n - 1, by simp only [dim]; omega⟩ with hb
    have har : a.rev = a := Fin.ext (by simp only [ha, Fin.val_rev, dim]; omega)
    have hbr : ((b.rev : Fin (B.dim n)) : ℕ) = n + 1 := by simp only [hb, Fin.val_rev, dim]; omega
    have e : B.vectorE n t i = single a b 1 + single b.rev a.rev (-(t : k)) := by
      simp only [vectorE, hi, if_false, har]
      rw [unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega),
        unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega), smul_single,
        smul_eq_mul, mul_one, sub_eq_add_neg, ← single_neg,
        show (⟨n + 1, by simp only [dim]; omega⟩ : Fin (B.dim n)) = b.rev from Fin.ext hbr.symm]
    have f : B.vectorF n t i = single b a ((t : k) + ↑t⁻¹) +
        single a.rev b.rev (-(((t : k) + ↑t⁻¹) * ↑t⁻¹)) := by
      simp only [vectorF, hi', and_self, if_true, har]
      rw [unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega),
        unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega), smul_sub, smul_single,
        smul_single, smul_single, sub_eq_add_neg, ← single_neg,
        show (⟨n + 1, by simp only [dim]; omega⟩ : Fin (B.dim n)) = b.rev from Fin.ext hbr.symm]
      simp [smul_eq_mul, ha, hb]
    have hw : B.rootWeightPairing n i b = -2 ∧ B.rootWeightPairing n i a = 0 := by
      constructor <;>
        (simp only [rootWeightPairing, simpleRoot_dotProduct_last (Or.inl rfl) hi', vectorWeight,
          scale, Fin.val_rev, ha, hb, dim, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          if_true]; split_ifs <;> omega)
    have hr : B.rhoExponent n b = 1 ∧ B.rhoExponent n a = 0 := by
      constructor <;> (simp only [rhoExponent, ha, hb]; split_ifs <;> omega)
    have hrb : B.rhoExponent n b.rev = -1 := by linarith [rhoExponent_rev hS n b, hr.1]
    rw [e, f]
    constructor <;> refine pair_invariant c _ _ _ _ _ _ ?_ ?_
    all_goals
      simp only [c, p, har, hp, hw, hr, hrb, formSign, reduceCtorEq, false_and,
        if_false, one_mul, mul_zero, neg_neg, zpow_neg, Units.val_inv_eq_inv_val,
        zpow_ofNat, Units.val_pow_eq_pow_val, neg_mul,
        mul_neg, mul_one]
      field_simp [Units.ne_zero]
      try ring
  · set a : Fin (C.dim n) := ⟨n, by simp only [dim]; omega⟩ with ha
    have har : (a.rev : ℕ) = n - 1 := by simp only [ha, Fin.val_rev, dim]; omega
    have e : C.vectorE n t i = single a a.rev 1 := by
      simp only [vectorE, hi, if_false]
      rw [unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega),
        show (⟨n - 1, by simp only [dim]; omega⟩ : Fin (C.dim n)) = a.rev from Fin.ext har.symm]
    have f : C.vectorF n t i = single a.rev a.rev.rev 1 := by
      rw [vectorF, if_neg (by simp), e, transpose_single, Fin.rev_rev]
    have hw : C.rootWeightPairing n i a = 2 := by
      simp only [rootWeightPairing, simpleRoot_dotProduct_last (Or.inr rfl) hi', vectorWeight,
        scale, Fin.val_rev, ha, dim, ne_eq, reduceCtorEq, not_false_eq_true, true_and, if_false]
      split_ifs <;> omega
    have hr : C.rhoExponent n a = -1 := by
      simp only [rhoExponent, ha]; split_ifs <;> omega
    have hrr : C.rhoExponent n a.rev = 1 := by linarith [rhoExponent_rev hS n a]
    have hs : (C.formSign n a : k) = -1 := by simp [formSign, ha]
    have hsr : (C.formSign n a.rev : k) = 1 := by
      have := formSign_rev (k := k) hS n a
      rw [hs, if_pos rfl, mul_neg, mul_one, neg_inj] at this
      exact this
    rw [e, f]
    constructor <;> refine single_invariant c _ _ _ _ ?_
    all_goals
      simp only [c, p, Fin.rev_rev, hp, hw, hr, hrr, hs, hsr, one_mul, mul_one, neg_mul, mul_neg,
        neg_neg, zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val]
      field_simp [Units.ne_zero]
      try ring
  · simp only [minParam] at hn
    set a : Fin (D.dim n) := ⟨n, by simp only [dim]; omega⟩ with ha
    set b : Fin (D.dim n) := ⟨n - 2, by simp only [dim]; omega⟩ with hb
    have har : (a.rev : ℕ) = n - 1 := by simp only [ha, Fin.val_rev, dim]; omega
    have hbr : (b.rev : ℕ) = n + 1 := by simp only [hb, Fin.val_rev, dim]; omega
    have e : D.vectorE n t i = single a b 1 + single b.rev a.rev (-1) := by
      simp only [vectorE, hi, if_false]
      rw [unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega),
        unitAt_eq (by simp only [dim]; omega) (by simp only [dim]; omega), sub_eq_add_neg,
        ← single_neg,
        show (⟨n - 1, by simp only [dim]; omega⟩ : Fin (D.dim n)) = a.rev from Fin.ext har.symm,
        show (⟨n + 1, by simp only [dim]; omega⟩ : Fin (D.dim n)) = b.rev from Fin.ext hbr.symm]
    have f : D.vectorF n t i = single b a 1 + single a.rev b.rev (-1) := by
      rw [vectorF, if_neg (by simp), e]
      simp [transpose_single]
    have hw : D.rootWeightPairing n i a = 1 ∧ D.rootWeightPairing n i b = -1 := by
      constructor <;>
        (simp only [rootWeightPairing, simpleRoot_dotProduct_fork rfl hi' hn, vectorWeight,
          scale, Fin.val_rev, ha, hb, dim, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
         split_ifs <;> omega)
    have hr : D.rhoExponent n a = 0 ∧ D.rhoExponent n b = 1 := by
      constructor <;> (simp only [rhoExponent, ha, hb]; split_ifs <;> omega)
    have hra : D.rhoExponent n a.rev = 0 := by linarith [rhoExponent_rev hS n a, hr.1]
    have hrb : D.rhoExponent n b.rev = -1 := by linarith [rhoExponent_rev hS n b, hr.2]
    rw [e, f]
    constructor <;> refine pair_invariant c _ _ _ _ _ _ ?_ ?_
    all_goals
      simp only [c, p, hp, hw, hr, hra, hrb, formSign, reduceCtorEq, false_and,
        if_false, one_mul, mul_one, neg_mul, mul_neg, neg_neg, zpow_neg, zpow_one, zpow_zero,
        Units.val_one, Units.val_inv_eq_inv_val]
      field_simp [Units.ne_zero]
      try ring


open QuantumGroup in
/-- The action of the universal R-matrix, in every series and rank: at a parameter `s` that is no
root of unity, with `t = s ^ D` and `D` the determinant of the Cartan matrix, the flip after the
matrix times a scalar `c` is the braiding given by the universal R-matrix on every module that is
the vector representation; `c = 1` outside type `A` and `c ^ n = t⁻¹` in type `A`, so the
scalar left out is `q ^ (-1 / n)`. -/
theorem isRMatrixBraiding_flip_rMatrix (S : ClassicalSeries) (n : ℕ) (hn : S.minParam ≤ n)
    (h2 : (2 : k) ≠ 0) (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1) :
    ∃ (π : Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) k) (c : kˣ),
      S.IsVectorRepresentation n (s ^ (S.cartanDatum n).index) π ∧ (S ≠ A → c = 1) ∧
        (S = A → c ^ n = (s ^ (S.cartanDatum n).index)⁻¹) ∧
        ∀ (V : Type u) [AddCommGroup V] [Module k V]
          [Module (Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) V]
          [IsScalarTower k
            (Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) V]
          (b : Module.Basis (Fin (S.dim n)) k V), (∀ x a, x • b a = ∑ r, π x r a • b r) →
            IsRMatrixBraiding (S.cartanDatum n) s ((c : k) •
              Matrix.toLin (b.tensorProduct b) (b.tensorProduct b)
                ((S.rMatrix n (s ^ (S.cartanDatum n).index)).submatrix Prod.swap id)) := by
  open FurtherTheory.ClassicalRMatrix in
  have hD := index_ne_zero hn
  have ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1 := fun m hm h => by
    rw [← zpow_natCast, ← zpow_mul] at h
    refine hs _ (Int.natAbs_ne_zero.2 (mul_ne_zero hD (Int.natCast_ne_zero.2 hm))) ?_
    rcases Int.natAbs_eq ((S.cartanDatum n).index * m) with e | e
    · rw [← zpow_natCast, ← e, h]
    · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h
      exact h
  obtain ⟨π, hπ, hR⟩ := exists_intertwining hn h2 ht
  have hN : 0 < S.dim n := by
    rcases S with _ | (_ | _) | _ <;> simp only [minParam] at hn <;> simp only [dim] <;> omega
  obtain ⟨top, htop⟩ : ∃ top : Fin (S.dim n), (top : ℕ) + 1 = S.dim n :=
    ⟨⟨S.dim n - 1, by omega⟩, by simp; omega⟩
  refine ⟨π, _, hπ, fun hS => ?_, fun hS => ?_,
    fun V _ _ _ _ b hb => isRMatrixBraiding hb hn hs hπ hR htop⟩
  · have hne : top ≠ top.rev := fun e => by
      have h := congrArg Fin.val e
      have := two_mul_le_dim (n := n) hS
      have : 0 < n := lt_of_lt_of_le
        (by rcases S with _ | (_ | _) | _ <;> simp [minParam]) hn
      rw [Fin.val_rev] at h
      omega
    rw [scaledWeightForm_of_ne_A hS hn, if_pos rfl, if_neg hne, sub_zero, mul_one, sub_self,
      zpow_zero]
  · subst hS
    have h := mul_scaledWeightForm_A (n := n) hn top top
    rw [if_pos rfl] at h
    simp only [scale, Nat.cast_one, mul_one, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
    congr 1
    linear_combination h

/-- The R-matrix is invertible in every series and rank, and so is the flip after it. -/
theorem rMatrix_isUnit (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    IsUnit (S.rMatrix n t) ∧ IsUnit ((S.rMatrix n t).submatrix Prod.swap id) :=
  ⟨FurtherTheory.ClassicalRMatrix.isUnit_rMatrix S n t,
    FurtherTheory.ClassicalRMatrix.isUnit_rMatrix_swap S n t⟩

/-- In type `A` the matrix is that of quantum `gl_n`. -/
theorem rMatrix_A_eq_glRMatrix (n : ℕ) (t : kˣ) :
    A.rMatrix n t = (QuantumGroup.glRMatrix t n : Matrix (Fin n × Fin n) (Fin n × Fin n) k) := by
  ext x y
  simp [rMatrix, QuantumGroup.glRMatrix, scale, Prod.ext_iff]
  rfl

/-- In type `A` the library's flipped operator, Jimbo's R-matrix, is the matrix after the
transposition, `R ∘ τ`. -/
theorem rMatrix_A_swap_eq_jimboRMatrix (n : ℕ) (t : kˣ) :
    let b := (Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))
    Matrix.toLin b b ((A.rMatrix n t).submatrix id Prod.swap :
      Matrix (Fin n × Fin n) (Fin n × Fin n) k) = QuantumGroup.jimboRMatrix t n := by
  intro b
  refine b.ext fun p => ?_
  obtain ⟨i, j⟩ := p
  rw [rMatrix_A_eq_glRMatrix]
  change Matrix.toLin b b (Matrix.submatrix (QuantumGroup.glRMatrix t n :
    Matrix (Fin n × Fin n) (Fin n × Fin n) k) id Prod.swap) (b (i, j)) = _
  rw [Matrix.toLin_self, QuantumGroup.jimboRMatrix, Module.Basis.constr_basis]
  simp only [← Module.Basis.tensorProduct_apply, Matrix.submatrix_apply, id, Prod.swap_prod_mk]
  apply b.repr.injective
  ext ⟨a, c⟩
  have hb : ∀ x : Fin n × Fin n, (Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n)) x =
      b x := fun _ => rfl
  simp only [hb, map_sum, map_smul, b.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (a, c) (fun x _ hx => by simp [hx]) (by simp)]
  simp only [Finsupp.single_eq_same, mul_one, QuantumGroup.glRMatrix, Matrix.of_apply,
    Prod.mk.injEq]
  rcases lt_trichotomy i j with h | h | h <;>
    simp only [apply_ite b.repr, map_add, map_smul, map_zero, b.repr_self] <;>
    split_ifs <;> simp [h, Finsupp.single_apply] <;> grind

/-- The flip after an operator that solves the quantum equation satisfies the braid relation. -/
theorem isYangBaxter_comm_comp {V : Type*} [AddCommGroup V] [Module k V]
    (R : Module.End k (V ⊗[k] V)) :
    IsQuantumYangBaxter R ↔
      Module.End.IsYangBaxter ((TensorProduct.comm k V V).toLinearMap ∘ₗ R) := by
  rw [QuantumYangBaxterSanity.isQuantumYangBaxter_iff_braid]
  have hl : ∀ T : Module.End k (V ⊗[k] V),
      T.lTensor V = (TensorProduct.assoc k V V V).conj (QuantumYangBaxterSanity.onLast T) :=
    fun T => by
      refine LinearMap.ext fun z => ?_
      simp [QuantumYangBaxterSanity.onLast, LinearEquiv.conj_apply]
  have hc : ∀ f g : Module.End k (V ⊗[k] V ⊗[k] V),
      (TensorProduct.assoc k V V V).conj (f * g) =
        (TensorProduct.assoc k V V V).conj f * (TensorProduct.assoc k V V V).conj g :=
    fun f g => LinearEquiv.conj_comp _ _ _
  dsimp only [Module.End.IsYangBaxter]
  rw [hl, show ∀ T : Module.End k (V ⊗[k] V), T.rTensor V = QuantumYangBaxterSanity.onFirst T
    from fun _ => rfl, ← hc, ← hc, ← hc, ← hc,
    (TensorProduct.assoc k V V V).conj.injective.eq_iff]
  rfl

/-- The matrix with the rows transposed is the operator followed by the flip. -/
theorem toLin_submatrix_swap {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    let b := (Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))
    Matrix.toLin b b (M.submatrix Prod.swap id) =
      (TensorProduct.comm k (Fin N → k) (Fin N → k)).toLinearMap ∘ₗ Matrix.toLin b b M := by
  intro b
  refine b.ext fun x => ?_
  rw [LinearMap.comp_apply, Matrix.toLin_self, Matrix.toLin_self, LinearEquiv.coe_coe, map_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun y => ?_
  simp [b, Module.Basis.tensorProduct_apply']

/-- The flip after the matrix is an R-matrix in the sense of knot theory, invertible and a
solution of the braid relation, in every series and rank. -/
theorem isRMatrix_flip_rMatrix (S : ClassicalSeries) (n : ℕ) (t : kˣ) :
    let b := (Pi.basisFun k (Fin (S.dim n))).tensorProduct (Pi.basisFun k (Fin (S.dim n)))
    Module.End.IsRMatrix (Matrix.toLin b b ((S.rMatrix n t).submatrix Prod.swap id)) := by
  intro b
  refine ⟨?_, ?_⟩
  · exact (rMatrix_isUnit S n t).2.map (Matrix.toLinAlgEquiv b)
  · rw [toLin_submatrix_swap, ← isYangBaxter_comm_comp]
    exact (rMatrix_isQYBE S n t).isQuantumYangBaxter _

/-- The matrix itself, without the flip, does not satisfy the braid relation: for `sl_2` at the
parameter `2` it is no R-matrix in that sense, and the flip after it does not solve the quantum
Yang–Baxter equation. -/
theorem not_isRMatrix_rMatrix_A_two :
    let t : ℚˣ := Units.mk0 2 two_ne_zero
    let b := (Pi.basisFun ℚ (Fin (A.dim 2))).tensorProduct (Pi.basisFun ℚ (Fin (A.dim 2)))
    ¬ Module.End.IsRMatrix (Matrix.toLin b b (A.rMatrix 2 t)) ∧
      ¬ Bialgebra.FRT.IsQYBE ((A.rMatrix 2 t).submatrix Prod.swap id) := by
  intro t b
  have key : ¬ Bialgebra.FRT.IsQYBE ((A.rMatrix 2 t).submatrix Prod.swap id) := by
    intro h
    have e := h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩
      ⟨0, by decide⟩
    simp only [rMatrix, Matrix.submatrix_apply, Matrix.of_apply] at e
    have hu : (Finset.univ : Finset (Fin (A.dim 2))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    simp only [hu, Finset.sum_pair (show (⟨0, by decide⟩ : Fin (A.dim 2)) ≠ ⟨1, by decide⟩
      from by decide)] at e
    simp [t, scale, Fin.ext_iff, Fin.lt_def, Prod.swap] at e
    norm_num at e
  refine ⟨fun h => key ?_, key⟩
  have h' := h.2
  have e : (TensorProduct.comm ℚ _ _).toLinearMap ∘ₗ
      ((TensorProduct.comm ℚ (Fin (A.dim 2) → ℚ) (Fin (A.dim 2) → ℚ)).toLinearMap ∘ₗ
        Matrix.toLin b b (A.rMatrix 2 t)) = Matrix.toLin b b (A.rMatrix 2 t) :=
    LinearMap.ext fun z => (TensorProduct.comm ℚ _ _).symm_apply_apply _
  rw [← e, ← isYangBaxter_comm_comp, ← toLin_submatrix_swap] at h'
  simpa [b] using Bialgebra.FRT.IsQYBE.of_isQuantumYangBaxter (Pi.basisFun ℚ _) h'

/-- The Hecke relation of type `A`: the flip after the matrix has the eigenvalues `q`
and `-q⁻¹`. -/
theorem hecke_A (n : ℕ) (t : kˣ) :
    let c := (A.rMatrix n t).submatrix Prod.swap id
    (c - (t : k) • 1) * (c + (t : k)⁻¹ • 1) = 0 := by
  intro c
  refine Matrix.ext_of_mulVec_single fun x => ?_
  obtain ⟨i, j⟩ := x
  have e : ∀ a b, c *ᵥ Pi.single (a, b) 1 = _ := fun a b => braiding_A n t a b
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have := t.ne_zero
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, e, h, h.ne, h.not_gt, if_true, if_false]
    match_scalars <;> field_simp <;> ring
  · simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, e, lt_irrefl, if_true, if_false]
    match_scalars
    field_simp
    ring
  · simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, e, h, h.ne, h.not_gt, if_true, if_false]
    match_scalars <;> field_simp <;> ring

open Kronecker in
/-- The formula in matrix units of type `A`. -/
theorem rMatrix_A_eq_sum (n : ℕ) (t : kˣ) :
    let E (i j : Fin (A.dim n)) : Matrix (Fin (A.dim n)) (Fin (A.dim n)) k := single i j 1
    A.rMatrix n t = (t : k) • (∑ i, E i i ⊗ₖ E i i) + (∑ i, ∑ j with i ≠ j, E i i ⊗ₖ E j j) +
      ((t : k) - (t : k)⁻¹) • ∑ i, ∑ j with j < i, E i j ⊗ₖ E j i := by
  intro E
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [rMatrix, E, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, single_apply, scale, pow_one]
  simp [ite_and]
  rw [Fintype.sum_eq_single a fun x hx => by simp [hx],
    Fintype.sum_eq_single a fun x hx => by simp [hx]]
  grind

open Kronecker in
/-- The formula in matrix units of types `B`, `C` and `D`, with `q = t ^ scale`. -/
theorem rMatrix_eq_sum (S : ClassicalSeries) (hS : S ≠ A) (n : ℕ) (t : kˣ) :
    let q : k := (t : k) ^ S.scale
    let E (i j : Fin (S.dim n)) : Matrix (Fin (S.dim n)) (Fin (S.dim n)) k := single i j 1
    S.rMatrix n t = q • (∑ i with i ≠ i.rev, E i i ⊗ₖ E i i) +
      (∑ i, ∑ j with i ≠ j ∧ j ≠ i.rev, E i i ⊗ₖ E j j) +
      q⁻¹ • (∑ i with i ≠ i.rev, E i i ⊗ₖ E i.rev i.rev) +
      (∑ i with i = i.rev, E i i ⊗ₖ E i i) +
      (q - q⁻¹) • (∑ i, ∑ j with j < i, E i j ⊗ₖ E j i) -
      (q - q⁻¹) • (∑ i, ∑ j with j < i,
        (((t ^ (S.rhoExponent n i - S.rhoExponent n j) : kˣ) : k) *
          (S.formSign n i * S.formSign n j)) • (E i j ⊗ₖ E i.rev j.rev)) := by
  intro q E
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [rMatrix, E, q, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, single_apply]
  simp [Finset.sum_filter, ite_and, hS]
  rw [Fintype.sum_eq_single a fun x hx => by simp [hx],
    Fintype.sum_eq_single a fun x hx => by simp [hx],
    Fintype.sum_eq_single a fun x hx => by simp [hx],
    Fintype.sum_eq_single a fun x hx => by simp [hx],
    Fintype.sum_eq_single c fun x hx => by simp [hx]]
  grind

/-- The form is invertible. -/
theorem isUnit_formMatrix (S : ClassicalSeries) (hS : S ≠ A) (n : ℕ) (t : kˣ) :
    IsUnit (S.formMatrix n t).det :=
  isUnit_det_formMatrix hS n t

end ClassicalSeries.RMatrixSanity
