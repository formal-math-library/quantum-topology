import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Principal triples of upper triangular matrices are conjugate

Let `h, e, f` be an `sl₂`-triple of complex matrices of size `n`, with `h` and `e` upper triangular
and no zero on the first diagonal of `e` above the main one. The first vector of the standard basis
is then a highest weight vector, and its images under the powers of `f` are the columns of an
invertible upper triangular matrix that carries the standard triple to the given one.

## Main definitions

* `ComplementaryLemmas.PrincipalTriple.stdH`, `stdE`, `stdF`: the standard triple of size `n`.

## Main results

* `ComplementaryLemmas.PrincipalTriple.exists_conjugate`: the conjugation.
-/

open Matrix

noncomputable section

namespace ComplementaryLemmas.PrincipalTriple

variable {n : ℕ}

variable (n) in
/-- The neutral element `diag (n - 1, n - 3, …)` of the standard triple. -/
def stdH : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => n - 1 - 2 * (i : ℕ)

variable (n) in
/-- The raising element of the standard triple, with the entries `j (n - j)` above the diagonal. -/
def stdE : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if (i : ℕ) + 1 = j then ((i : ℕ) + 1) * (n - 1 - (i : ℕ)) else 0

variable (n) in
/-- The lowering element of the standard triple, with ones below the diagonal. -/
def stdF : Matrix (Fin n) (Fin n) ℂ := of fun i j => if (j : ℕ) + 1 = i then 1 else 0

/-- The entries of the standard raising element. -/
theorem stdE_apply (i j : Fin n) :
    stdE n i j = if (i : ℕ) + 1 = j then ((i : ℕ) + 1 : ℂ) * (n - 1 - (i : ℕ)) else 0 := rfl

/-- The entries of the standard lowering element. -/
theorem stdF_apply (i j : Fin n) : stdF n i j = if (j : ℕ) + 1 = i then 1 else 0 := rfl

/-- The diagonal of a product of upper triangular matrices. -/
theorem mul_diag {A B : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, j < i → A i j = 0)
    (hB : ∀ i j, j < i → B i j = 0) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [hA i k hk, zero_mul]
  · rw [hB k i hk, mul_zero]

/-- The entries of a product of upper triangular matrices just above the diagonal. -/
theorem mul_superdiag {A B : Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, j < i → A i j = 0)
    (hB : ∀ i j, j < i → B i j = 0) {i j : Fin n} (hij : (i : ℕ) + 1 = j) :
    (A * B) i j = A i i * B i j + A i j * B j j := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  rw [mul_apply]
  refine Fintype.sum_eq_add i j hne fun k hk => ?_
  rcases lt_or_gt_of_ne hk.1 with h | h
  · rw [hA i k h, zero_mul]
  · rw [hB k j (Fin.lt_def.2 ?_), mul_zero]
    have h1 := Fin.lt_def.1 h
    have h2 : (k : ℕ) ≠ j := fun h => hk.2 (Fin.ext h)
    omega

/-- Let the column `v` be an eigenvector of an upper triangular matrix. If from the place `i` on
each diagonal entry differs from the eigenvalue or `v` vanishes there, then `v` vanishes from `i`
on. -/
theorem eigenvector_eq_zero {h : Matrix (Fin n) (Fin n) ℂ} (hh : ∀ i j, j < i → h i j = 0)
    {v : Fin n → ℂ} {μ : ℂ} (hv : h *ᵥ v = μ • v) {i : Fin n}
    (hi : ∀ j, i ≤ j → v j = 0 ∨ h j j ≠ μ) (j : Fin n) (hj : i ≤ j) : v j = 0 := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    refine (hi j hj).elim id fun hne => ?_
    have h1 := congrFun hv j
    rw [mulVec, dotProduct, Finset.sum_eq_single j (fun k _ hk => ?_) (by simp), Pi.smul_apply,
      smul_eq_mul] at h1
    · exact (mul_eq_zero.1 (by linear_combination h1 : (h j j - μ) * v j = 0)).resolve_left
        (sub_ne_zero.2 hne)
    · rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hh j k hk, zero_mul]
      · rw [ih k hk (hj.trans hk.le), mul_zero]

section Weights

variable {h e f : Matrix (Fin n) (Fin n) ℂ} (hef : e * f - f * e = h)
  (hhe : h * e - e * h = (2 : ℂ) • e) (hhf : h * f - f * h = -((2 : ℂ) • f))
  (hh : ∀ i j, j < i → h i j = 0) (he : ∀ i j, j < i → e i j = 0)
  (he' : ∀ i j : Fin n, (i : ℕ) + 1 = j → e i j ≠ 0)

include hhe hh he in
/-- The diagonal of `e` vanishes. -/
theorem diag_eq_zero (i : Fin n) : e i i = 0 := by
  have h1 := congrFun (congrFun hhe i) i
  rw [Matrix.sub_apply, mul_diag hh he, mul_diag he hh, mul_comm, sub_self, Matrix.smul_apply,
    smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left two_ne_zero

include hhe hh he he' in
/-- The diagonal entries of `h` go down in steps of two. -/
theorem diag_sub {i j : Fin n} (hij : (i : ℕ) + 1 = j) : h i i - h j j = 2 := by
  have h1 := congrFun (congrFun hhe i) j
  rw [Matrix.sub_apply, mul_superdiag hh he hij, mul_superdiag he hh hij, diag_eq_zero hhe hh he,
    diag_eq_zero hhe hh he, mul_zero, zero_mul, add_zero, zero_add, Matrix.smul_apply,
    smul_eq_mul] at h1
  exact mul_right_cancel₀ (he' i j hij) (by linear_combination h1)

include hef hhe hh he he' in
/-- The diagonal entries of `h` are `n - 1, n - 3, …`. -/
theorem diag_eq (i : Fin n) : h i i = n - 1 - 2 * (i : ℕ) := by
  have hn : 0 < n := i.pos
  have h1 (k : ℕ) (hk : k < n) : h ⟨k, hk⟩ ⟨k, hk⟩ = h ⟨0, hn⟩ ⟨0, hn⟩ - 2 * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := diag_sub hhe hh he he' (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl
      rw [ih (by omega)] at this
      push_cast
      linear_combination -this
  have h2 : h.trace = 0 := by rw [← hef, trace_sub, trace_mul_comm, sub_self]
  have h3 : ∑ i : Fin n, ((i : ℕ) : ℂ) = n * (n - 1) / 2 := by
    have := congrArg (Nat.cast (R := ℂ)) (Finset.sum_range_id_mul_two n)
    rw [Fin.sum_univ_eq_sum_range fun i => (i : ℂ)]
    push_cast [Nat.cast_pred hn] at this
    linear_combination (1 / 2 : ℂ) * this
  have h4 : (n : ℂ) * (h ⟨0, hn⟩ ⟨0, hn⟩ - (n - 1)) = 0 := by
    rw [Matrix.trace, Finset.sum_congr rfl fun i _ => show h.diag i = _ from h1 i i.2,
      Finset.sum_sub_distrib, ← Finset.mul_sum, h3] at h2
    simp at h2
    linear_combination h2
  rw [h1 i i.2, sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 hn.ne'))]

include hhf in
/-- `h` moves past the powers of `f`. -/
theorem h_mul_f_pow (k : ℕ) : h * f ^ k = f ^ k * (h - (2 * k : ℂ) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : h * f = f * h - (2 : ℂ) • f :=
      (sub_eq_iff_eq_add'.1 hhf).trans (sub_eq_add_neg _ _).symm
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, sub_mul, h1, mul_assoc]
    congr 1
    rw [mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    push_cast
    module

include hef hhf in
/-- `e` moves past the powers of `f`. -/
theorem e_mul_f_pow (k : ℕ) :
    e * f ^ (k + 1) = f ^ (k + 1) * e + (k + 1 : ℂ) • (f ^ k * (h - (k : ℂ) • 1)) := by
  induction k with
  | zero => simp [← hef]
  | succ k ih =>
    have h1 : h * f = f * h - (2 : ℂ) • f :=
      (sub_eq_iff_eq_add'.1 hhf).trans (sub_eq_add_neg _ _).symm
    have h2 : e * f = f * e + h := (sub_eq_iff_eq_add'.1 hef)
    have h3 : (h - (k : ℂ) • 1) * f = f * (h - (k + 2 : ℂ) • 1) := by
      rw [sub_mul, h1, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one]
      module
    have h4 : f ^ k * (h - (k : ℂ) • 1) * f = f ^ (k + 1) * (h - (k + 2 : ℂ) • 1) := by
      rw [mul_assoc, h3, ← mul_assoc, ← pow_succ]
    have h5 : f ^ (k + 1) * e * f = f ^ (k + 1 + 1) * e + f ^ (k + 1) * h := by
      rw [mul_assoc, h2, mul_add, ← mul_assoc, ← pow_succ]
    rw [pow_succ _ (k + 1), ← mul_assoc, ih, add_mul, h5, smul_mul_assoc, h4, ← pow_succ]
    simp only [mul_sub, mul_smul_comm, mul_one]
    push_cast
    module

/-- The image of the first vector of the standard basis under a power of `f`. -/
def column (f : Matrix (Fin n) (Fin n) ℂ) (hn : 0 < n) (k : ℕ) (i : Fin n) : ℂ :=
  (f ^ k) i ⟨0, hn⟩

/-- The first column of a product with an upper triangular matrix. -/
theorem mul_first_column (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j, j < i → B i j = 0) (i : Fin n) :
    (A * B) i ⟨0, hn⟩ = B ⟨0, hn⟩ ⟨0, hn⟩ * A i ⟨0, hn⟩ := by
  rw [mul_apply, Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk => ?_) (by simp), mul_comm]
  rw [hB k ⟨0, hn⟩ (Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hk (Fin.ext h))), mul_zero]

include hef hhe hhf hh he he' in
/-- The images of the first vector are eigenvectors of `h`. -/
theorem h_mulVec_column (hn : 0 < n) (k : ℕ) :
    h *ᵥ column f hn k = ((n : ℂ) - 1 - 2 * k) • column f hn k := by
  funext i
  have h1 : (h * f ^ k) i ⟨0, hn⟩ = _ := congrFun (congrFun (h_mul_f_pow hhf k) i) ⟨0, hn⟩
  refine (h1.trans (mul_first_column hn (fun i j hij => ?_) i)).trans ?_
  · rw [Matrix.sub_apply, hh i j hij, Matrix.smul_apply, one_apply_ne hij.ne', smul_zero, sub_zero]
  · rw [Matrix.sub_apply, diag_eq hef hhe hh he he']
    simp [column]

include hef hhe hhf hh he he' in
/-- `e` moves back along the images of the first vector. -/
theorem e_mulVec_column_succ (hn : 0 < n) (k : ℕ) :
    e *ᵥ column f hn (k + 1) = (((k : ℂ) + 1) * (n - 1 - k)) • column f hn k := by
  funext i
  have h1 : (e * f ^ (k + 1)) i ⟨0, hn⟩ = _ :=
    congrFun (congrFun (e_mul_f_pow hef hhf k) i) ⟨0, hn⟩
  refine h1.trans ?_
  rw [Matrix.add_apply, mul_first_column hn he, diag_eq_zero hhe hh he, zero_mul, zero_add,
    Matrix.smul_apply, mul_first_column hn (fun i j hij => ?_), Matrix.sub_apply,
    diag_eq hef hhe hh he he']
  · simp [column, mul_assoc]
  · rw [Matrix.sub_apply, hh i j hij, Matrix.smul_apply, one_apply_ne hij.ne', smul_zero, sub_zero]

include hef hhe hhf hh he he' in
/-- The images of the first vector under small powers are not zero. -/
theorem column_ne_zero (hn : 0 < n) {k : ℕ} (hk : k < n) : column f hn k ≠ 0 := by
  induction k with
  | zero => exact fun h => one_ne_zero (α := ℂ) (by simpa [column] using congrFun h ⟨0, hn⟩)
  | succ k ih =>
    intro h0
    have h1 := e_mulVec_column_succ hef hhe hhf hh he he' hn k
    rw [h0, mulVec_zero] at h1
    have h2 : ((k : ℂ) + 1) * (n - 1 - k) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_add_one_ne_zero k) ?_
      have : ((n : ℂ) - 1 - k) = ((n - 1 - k : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [this]
      exact Nat.cast_ne_zero.2 (by omega)
    exact ih (by omega) ((smul_eq_zero.1 h1.symm).resolve_left h2)

include hef hhe hhf hh he he' in
/-- The images of the first vector have no entries below the diagonal. -/
theorem column_eq_zero (hn : 0 < n) {k : ℕ} {i : Fin n} (hi : k < i) : column f hn k i = 0 := by
  refine eigenvector_eq_zero hh (h_mulVec_column hef hhe hhf hh he he' hn k) (fun j hj => .inr ?_) i
    le_rfl
  rw [diag_eq hef hhe hh he he']
  intro h1
  have h2 : ((j : ℕ) : ℂ) = k := by linear_combination (-1 / 2 : ℂ) * h1
  have h3 : (j : ℕ) = k := Nat.cast_injective h2
  have := Fin.le_def.1 hj
  omega

include hef hhe hhf hh he he' in
/-- The power `n` of `f` kills the first vector. -/
theorem column_size (hn : 0 < n) : column f hn n = 0 := by
  funext i
  refine eigenvector_eq_zero hh (h_mulVec_column hef hhe hhf hh he he' hn n) (fun j hj => .inr ?_) i
    le_rfl
  rw [diag_eq hef hhe hh he he']
  intro h1
  have h2 : ((j : ℕ) : ℂ) = n := by linear_combination (-1 / 2 : ℂ) * h1
  exact j.2.ne (Nat.cast_injective h2)

include hef hhe hhf hh he he' in
/-- The images of the first vector have no zeros on the diagonal. -/
theorem column_self_ne_zero (hn : 0 < n) (i : Fin n) : column f hn i i ≠ 0 := fun h0 =>
  column_ne_zero hef hhe hhf hh he he' hn i.2 <| funext fun j =>
    eigenvector_eq_zero hh (h_mulVec_column hef hhe hhf hh he he' hn i) (i := ⟨0, hn⟩)
      (fun l _ => or_iff_not_imp_left.2 fun hl => by
        rw [diag_eq hef hhe hh he he']
        intro h1
        have h2 : ((l : ℕ) : ℂ) = (i : ℕ) := by linear_combination (-1 / 2 : ℂ) * h1
        exact hl (Fin.ext (Nat.cast_injective h2) ▸ h0)) j (Fin.le_def.2 (Nat.zero_le _))

include hef hhe hhf hh he he' in
/-- **A principal triple with `h` and `e` upper triangular is conjugate to the standard triple** by
an invertible upper triangular matrix. -/
theorem exists_conjugate : ∃ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, j < i → g i j = 0) ∧
    (∀ i, g i i ≠ 0) ∧ h * g = g * stdH n ∧ e * g = g * stdE n ∧ f * g = g * stdF n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, fun i => i.elim0, fun i => i.elim0, Matrix.ext fun i => i.elim0,
      Matrix.ext fun i => i.elim0, Matrix.ext fun i => i.elim0⟩
  refine ⟨of fun i k => column f hn k i, fun i j hij => column_eq_zero hef hhe hhf hh he he' hn hij,
    column_self_ne_zero hef hhe hhf hh he he' hn, ?_, ?_, ?_⟩
  · ext i k
    refine (congrFun (h_mulVec_column hef hhe hhf hh he he' hn k) i).trans ?_
    rw [stdH, mul_diagonal, of_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  · ext i k
    obtain ⟨k, hk⟩ := k
    rcases k with _ | k
    · have h1 : (e * f ^ 0) i ⟨0, hn⟩ = 0 := by
        rw [pow_zero, mul_one]
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [show i = ⟨0, hn⟩ from Fin.ext h0, diag_eq_zero hhe hh he]
        · exact he i _ (Fin.lt_def.2 h0)
      refine h1.trans ?_
      rw [mul_apply]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [stdE_apply, if_neg (Nat.succ_ne_zero _), mul_zero]
    · refine (congrFun (e_mulVec_column_succ hef hhe hhf hh he he' hn k) i).trans ?_
      rw [mul_apply, Finset.sum_eq_single (⟨k, by omega⟩ : Fin n) (fun l _ hl => ?_) (by simp)]
      · rw [stdE_apply, of_apply, if_pos rfl, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [stdE_apply, if_neg (fun h => hl (Fin.ext (Nat.succ_injective h))), mul_zero]
  · ext i k
    have h1 : (f * f ^ (k : ℕ)) i ⟨0, hn⟩ = column f hn (k + 1) i := by rw [← pow_succ', column]
    refine h1.trans ?_
    rw [mul_apply]
    by_cases hk : (k : ℕ) + 1 < n
    · rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin n) (fun l _ hl => ?_) (by simp)]
      · rw [stdF_apply, of_apply, if_pos rfl, mul_one]
      · rw [stdF_apply, if_neg (fun h => hl (Fin.ext h.symm)), mul_zero]
    · rw [show (k : ℕ) + 1 = n by omega, column_size hef hhe hhf hh he he' hn]
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [stdF_apply, if_neg (fun h => by omega), mul_zero]

end Weights

end ComplementaryLemmas.PrincipalTriple
